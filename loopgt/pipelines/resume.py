"""Resuming an agent run that did not complete: its files and its session.

A long run can stop before it completes: on its account's usage limit, when
the agent exits with an error or the launcher stops it, or when the command
that started it is stopped or killed. What such a run did is kept, so that
the next run goes on from it instead of starting again (``docs/agents.md``,
"Resuming a run"):

*   **Its files.** A run in a throwaway work tree, a Solver's, loses them
    when the tree goes. ``snapshot`` saves what the tree holds beyond its
    branch as a commit on a ref outside the branches,
    ``refs/loopgt/wip/<name>``, which is never pushed, delivered or seen by
    the gate, and ``restore`` checks the branch out again with the files of
    the snapshot, uncommitted, as the run left them. Build output, ``runs/``
    and files above ``LARGEST_FILE`` stay out of it; ``notes/``, where the
    checkpoint is, goes in although git ignores it. A run in the
    repository's own work tree, a Prover's, leaves its files where they are.
*   **Its session.** Where the backend can (``backends``, ``resume``), the
    next run resumes the agent's own session (``session``), and so keeps its
    reasoning, not only what its files say. An agent files its session under
    the path of its work tree, and the session is full of absolute paths
    into it, so a resumed run works at the same path: a Solver's tree has a
    path named after its attempt from the start (``tree_path``). A backend
    without the rule, or a session that cannot be found, leaves the files
    and the checkpoint.
*   **A paragraph** at the head of the next run's task (``paragraph``) says
    which run stopped and how, that its files are in the work tree and where
    its checkpoint is, and that the run goes on from them.

A run is resumed at most ``MOST_RESUMPTIONS`` times. What happens after that
is the caller's: the scheduler of Solvers closes the attempt, a Prover
starts afresh on the files.

The scheduler of Solvers keeps its interrupted attempts in its own record
(``solve``, "Interrupted attempts"). A Prover runs in the repository's work
tree: ``run_in_tree`` runs one so that, if it is interrupted, the record
``runs/<run id>/resumable.json`` says so, and the next Prover of the same
unit, on the same branch at the same commit, with no change in the work
tree but the ones the run left, resumes it. A commit of the pipeline's own
that follows, such as its record of runs, carries the record forward
(``carry_forward``).
"""

from collections.abc import Callable, Mapping, Sequence
import dataclasses
import datetime
import hashlib
import json
import pathlib
import re
import shutil
import tempfile

from loopgt.core import paths
from loopgt.launcher import agent_reports
from loopgt.launcher import run_record
from loopgt.launcher import usage_limits
from loopgt.pipelines import delivery
from loopgt.pipelines import interruption
from loopgt.pipelines import pipeline
from loopgt.records import run_files

REF_PREFIX = 'refs/loopgt/wip/'
MOST_RESUMPTIONS = 2
RECORD_NAME = 'resumable.json'
# What a record of an interrupted run names as the run that resumed it once
# it was resumed ``MOST_RESUMPTIONS`` times, so that no run resumes it.
CLOSED = 'closed'
# Files above this size stay out of a snapshot: the output of a numerical
# search, not work that a later run needs.
LARGEST_FILE = 20 * 1024 * 1024
_NOTES_DIR = 'notes'
_TREE_NAME = 'tree'


def tree_path(root: pathlib.Path, name: str) -> pathlib.Path:
    """Returns the path of the work tree of a run that may be resumed.

    It is the same for every run of one attempt in one repository, so that
    a resumed session finds its tree where it left it, and differs between
    repositories, whose branches may share names. Its folder starts with
    ``run_files.WORK_TREE_PREFIX``, so that a published file shows no path
    of the machine.

    Args:
        root: Repository root.
        name: What names the attempt, such as its branch.
    """
    where = hashlib.sha256(str(root.resolve()).encode()).hexdigest()[:8]
    key = where + '_' + re.sub(r'[^A-Za-z0-9_]', '_', name)
    return (pathlib.Path(tempfile.gettempdir()) /
            f'{run_files.WORK_TREE_PREFIX}{key}' / _TREE_NAME)


def remove_tree(repository: delivery.Repository, tree: pathlib.Path) -> None:
    """Removes a work tree that ``tree_path`` named, and its folder."""
    if tree.exists():
        try:
            repository.git('worktree', 'remove', '--force', str(tree))
        except delivery.DeliveryError:
            pass
    shutil.rmtree(tree.parent, ignore_errors=True)
    try:
        repository.git('worktree', 'prune')
    except delivery.DeliveryError:
        pass


def _link_packages(root: pathlib.Path, tree: pathlib.Path) -> None:
    """Shares the Lean packages of the repository with a work tree, as
    ``seal_solutions.fresh_tree`` does."""
    packages = root / '.lake' / 'packages'
    if packages.is_dir():
        (tree / '.lake').mkdir(parents=True, exist_ok=True)
        link = tree / '.lake' / 'packages'
        if not link.exists():
            link.symlink_to(packages, target_is_directory=True)


def new_tree(root: pathlib.Path, repository: delivery.Repository, base: str,
             branch: str) -> pathlib.Path:
    """Checks a new branch out from base at the path of its attempt
    (``tree_path``), and returns the tree. A tree left there before is
    removed first."""
    tree = tree_path(root, branch)
    remove_tree(repository, tree)
    tree.parent.mkdir(parents=True)
    repository.git('worktree', 'add', '-b', branch, str(tree), base)
    _link_packages(root, tree)
    return tree


@dataclasses.dataclass(frozen=True)
class Snapshot:
    """The files of a run's work tree, kept as a commit.

    Attributes:
        ref: The ref that holds it, ``refs/loopgt/wip/<name>``.
        commit: The commit. Its parent is the branch as the run left it.
        files: The files that it holds beyond that branch.
        left_out: The files above ``LARGEST_FILE``, which it does not hold.
    """
    ref: str
    commit: str
    files: tuple[str, ...]
    left_out: tuple[str, ...] = ()


def _notes(tree: pathlib.Path) -> list[str]:
    """The files under ``notes/`` of a work tree."""
    folder = tree / _NOTES_DIR
    if not folder.is_dir():
        return []
    return sorted(
        path.relative_to(tree).as_posix()
        for path in folder.rglob('*')
        if path.is_file() and not path.is_symlink())


def _too_large(tree: pathlib.Path, name: str) -> bool:
    try:
        return (tree / name).stat().st_size > LARGEST_FILE
    except OSError:
        return False


def _stage(here: delivery.Repository, tree: pathlib.Path) -> tuple[str, ...]:
    """Puts what a snapshot keeps of a work tree in its index: every change
    and new file, and the files of ``notes/``, but those above
    ``LARGEST_FILE``, which it returns."""
    changed = here.changed_paths()
    notes = _notes(tree)
    left_out = tuple(file for file in [*changed, *notes]
                     if (tree / file).exists() and _too_large(tree, file))
    for files, flag in (([file for file in changed if file not in left_out],
                         '-A'),
                        ([file for file in notes if file not in left_out],
                         '-f')):
        for start in range(0, len(files), 200):
            here.git('add', flag, '--', *files[start:start + 200])
    return left_out


def snapshot(repository: delivery.Repository, tree: pathlib.Path, base: str,
             name: str) -> Snapshot | None:
    """Keeps what a work tree holds beyond base (module docstring).

    The tree's index is used and set back to HEAD afterwards; its files are
    left as they are.

    Args:
        repository: The repository.
        tree: The work tree.
        base: The commit its branch left.
        name: What names the snapshot's ref.

    Returns:
        The snapshot, or None if the tree holds nothing beyond base: no
        commit and no file.
    """
    here = repository.in_tree(tree)
    head = here.git('rev-parse', 'HEAD')
    left_out = _stage(here, tree)
    try:
        files = tuple(
            line for line in here.git('diff', '--cached', '--name-only',
                                      '--no-renames', 'HEAD').splitlines()
            if line)
        if not files and head == base:
            return None
        written = here.git('write-tree')
        commit = here.git('commit-tree', written, '-p', head, '-m',
                          f'Snapshot of {name}')
    finally:
        here.git('reset', '-q')
    ref = f'{REF_PREFIX}{name}'
    repository.git('update-ref', ref, commit)
    return Snapshot(ref, commit, files, left_out)


def restore(root: pathlib.Path, repository: delivery.Repository, commit: str,
            branch: str, tree: pathlib.Path) -> None:
    """Checks a snapshot's branch out at a path, with the snapshot's files.

    The branch is set to the snapshot's parent, the branch as the run left
    it, and the files that the snapshot holds beyond it are put in the work
    tree, uncommitted. A tree left at the path before is removed first.

    Args:
        root: Repository root, whose Lean packages the tree shares.
        repository: The repository.
        commit: The snapshot.
        branch: The run's branch.
        tree: The path, which ``tree_path`` named for the run.
    """
    remove_tree(repository, tree)
    tree.parent.mkdir(parents=True)
    repository.git('worktree', 'add', '-B', branch, str(tree), f'{commit}^')
    here = repository.in_tree(tree)
    here.git('read-tree', '-u', '--reset', commit)
    here.git('reset', '-q')
    _link_packages(root, tree)


def delete(repository: delivery.Repository, ref: str | None) -> None:
    """Deletes a snapshot's ref, if it is still there."""
    if not ref or not ref.startswith(REF_PREFIX):
        return
    try:
        repository.git('update-ref', '-d', ref)
    except delivery.DeliveryError:
        pass


def session(root: pathlib.Path, run_id: str,
            report_format: str | None) -> str | None:
    """The agent's id of a run's session, from the events it kept."""
    return agent_reports.session_id(
        report_format,
        root / paths.RUNS_DIR / run_id / agent_reports.EVENTS_NAME)


def close_left(root: pathlib.Path, run_id: str, report_format: str | None,
               environ: Mapping[str, str]) -> run_record.RunRecord | None:
    """Reads the record of a run that a stopped command left behind.

    A record that still says ``running`` is closed in its file as
    ``failed``, stopped because its command stopped, with the model, the
    version and the usage that its events show, so that no pipeline waits
    for it (``pipeline.require_idle``) and the budget counts it.

    Args:
        root: The work tree whose ``runs/`` holds the run.
        run_id: The run.
        report_format: The format of its events, or None.
        environ: The environment, which says where an agent keeps its own
            records.

    Returns:
        The record as the run left it, still ``running`` if it was, so that
        ``how_it_ended`` says how it ended; None if it cannot be read.
    """
    path = root / paths.RUNS_DIR / run_id / run_record.RECORD_NAME
    data = pipeline.read_json(path)
    names = {field.name for field in dataclasses.fields(run_record.RunRecord)}
    try:
        record = run_record.RunRecord(**{
            key: value for key, value in data.items() if key in names
        })
    except TypeError:
        return None
    if record.status != run_record.RUNNING:
        return record
    report = agent_reports.read(
        report_format, path.parent / agent_reports.EVENTS_NAME,
        environ) if report_format else agent_reports.Report()
    closed = dataclasses.replace(
        record,
        status=run_record.FAILED,
        finished=datetime.datetime.now(
            datetime.timezone.utc).isoformat(timespec='seconds'),
        stopped_because='the command that started it stopped while it ran',
        reported_model=report.model or record.reported_model,
        backend_version=report.version or record.backend_version,
        token_usage=dict(report.tokens)
        if report.tokens else record.token_usage)
    path.write_text(json.dumps(dataclasses.asdict(closed), indent=2) + '\n',
                    encoding='utf-8')
    return record


def how_it_ended(root: pathlib.Path, record: run_record.RunRecord) -> str:
    """How a run that did not complete ended, in a few words."""
    if record.status == run_record.RUNNING:
        return 'the command that started it stopped while it ran'
    if usage_limits.find(root, record.run_id) is not None:
        return 'it stopped on its account\'s usage limit'
    if record.stopped_because:
        return f'the launcher stopped it: {record.stopped_because}'
    if record.status == run_record.FAILED:
        return f'the agent exited with code {record.exit_code}'
    return 'it ended before its closing lines'


def interrupted(record: run_record.RunRecord) -> bool:
    """Whether a run stopped before it completed: it failed, or its command
    was stopped while it ran. A voided run never counts: it changed
    protected files, and nothing may build on it."""
    return record.status in (run_record.FAILED, run_record.RUNNING)


def paragraph(runs: Sequence[str], how: str, conversation: bool,
              checkpoint: str | None) -> str:
    """The head of the task of a run that resumes another.

    Args:
        runs: The runs that stopped, oldest first.
        how: How the last one ended (``how_it_ended``).
        conversation: Whether this run resumes the last one's session.
        checkpoint: Where the checkpoint is, if the task asks for one.
    """
    earlier = (f' It resumed {", ".join(runs[:-1])}, which stopped too.'
               if len(runs) > 1 else '')
    where = (f' Read your checkpoint, `{checkpoint}`, first, if it is there.'
             if checkpoint else '')
    session_line = (
        'This run resumes that run\'s session: you have its conversation, '
        'and its files are in your work tree, as it left them.'
        if conversation else
        'Its files are in your work tree, as it left them: work out from them '
        'where it stood.')
    return (f'The run {runs[-1]} of this task stopped before it ended: '
            f'{how}.{earlier} {session_line}{where} Go on from there: do not '
            'start over, and do not redo or undo what is done. The task it was '
            'given follows, unchanged.')


@dataclasses.dataclass(frozen=True)
class InTree:
    """A run in the repository's own work tree that was interrupted.

    Attributes:
        role: Its role.
        unit: The unit it worked on.
        branch: The branch it ran on.
        head: HEAD when it stopped. Only a run from this commit resumes it.
        changes: The uncommitted paths that it left, sorted.
        runs: The runs of the task that stopped this way, oldest first.
        session: The agent's id of the last one's session, or None.
        how: How the last one ended (``how_it_ended``).
        resumed_by: The run that resumed it, once one did.
    """
    role: str
    unit: str
    branch: str
    head: str
    changes: tuple[str, ...]
    runs: tuple[str, ...]
    session: str | None
    how: str
    resumed_by: str | None = None


def _record_path(root: pathlib.Path, run_id: str) -> pathlib.Path:
    return root / paths.RUNS_DIR / run_id / RECORD_NAME


def _save(root: pathlib.Path, found: InTree) -> None:
    _record_path(root, found.runs[-1]).write_text(
        json.dumps(dataclasses.asdict(found), indent=2) + '\n',
        encoding='utf-8')


def _parse(data: object) -> InTree | None:
    if not isinstance(data, dict):
        return None
    try:
        found = InTree(role=data['role'],
                       unit=data['unit'],
                       branch=data['branch'],
                       head=data['head'],
                       changes=tuple(data['changes']),
                       runs=tuple(data['runs']),
                       session=data.get('session'),
                       how=data.get('how') or '',
                       resumed_by=data.get('resumed_by'))
    except (KeyError, TypeError):
        return None
    texts = (found.role, found.unit, found.branch, found.head, found.how,
             *found.changes, *found.runs)
    if not found.runs or not all(isinstance(text, str) for text in texts):
        return None
    if found.session is not None and not isinstance(found.session, str):
        return None
    return found


def find_in_tree(root: pathlib.Path,
                 repository: delivery.Repository,
                 role: str,
                 unit: str | None = None,
                 prefix: str = '') -> InTree | None:
    """Finds the interrupted run that the next run of a role resumes.

    Args:
        root: Repository root.
        repository: The work tree.
        role: The role.
        unit: The unit, or None for any.
        prefix: What the unit's name starts with.

    Returns:
        The latest record of an interrupted run of the role on the unit,
        on the current branch at the current HEAD, that no run resumed, and
        whose changes include every change in the work tree; None if there
        is none, or if git cannot say where the work tree is.
    """
    try:
        branch = repository.branch()
        head = repository.git('rev-parse', 'HEAD') if branch else ''
        changes = set(repository.changed_paths()) if branch else set()
    except delivery.DeliveryError:
        return None
    if not branch:
        return None
    found = []
    for path in (root / paths.RUNS_DIR).glob(f'*/{RECORD_NAME}'):
        try:
            entry = _parse(json.loads(path.read_text(encoding='utf-8')))
        except (OSError, ValueError):
            continue
        if entry is None or entry.resumed_by is not None:
            continue
        here = (entry.role, entry.branch, entry.head) == (role, branch, head)
        if (here and unit in (None, entry.unit) and
                entry.unit.startswith(prefix) and
                changes <= set(entry.changes)):
            found.append(entry)
    return max(found,
               key=lambda entry: (len(entry.runs), entry.runs[-1]),
               default=None)


# Runs a role with a task and, if not None, a session to resume, and
# returns its record: ``pipeline.run_in_place``, ``run_role_on_branch`` or
# ``run_role`` with their other arguments bound.
Run = Callable[[str, str | None], run_record.RunRecord]


def run_in_tree(context: pipeline.Context, repository: delivery.Repository,
                role: str, unit: str, task: str,
                run: Run) -> run_record.RunRecord:
    """Runs a role in the repository's work tree, resuming the interrupted
    run that it can resume, and recording its own interruption (module
    docstring).

    Args:
        context: The pipeline context.
        repository: The work tree.
        role: The role.
        unit: The unit that the run works on.
        task: The task.
        run: Starts the run (``Run``).

    Returns:
        The run's record.
    """
    root = context.root
    found = find_in_tree(root, repository, role, unit)
    if found is not None and len(found.runs) > MOST_RESUMPTIONS:
        context.log(f'{unit}: the {role} run {found.runs[-1]} stopped, after '
                    f'{len(found.runs) - 1} resumption(s); this run starts '
                    'afresh on its files')
        _save(root, dataclasses.replace(found, resumed_by=CLOSED))
        found = None
    conversation = bool(found and found.session and
                        pipeline.resumes_sessions(context, role))
    if found is not None:
        context.log(f'{unit}: resuming the {role} run {found.runs[-1]} '
                    f'({found.how})' +
                    (', in its session' if conversation else ''))
        task = paragraph(found.runs, found.how, conversation,
                         None) + '\n\n' + task
    record = run(task, found.session if conversation else None)
    if found is not None:
        _save(root, dataclasses.replace(found, resumed_by=record.run_id))
        note_resumption(root, record.run_id, found.runs)
    if interrupted(record):
        try:
            where = (repository.branch(), repository.git('rev-parse', 'HEAD'),
                     tuple(repository.changed_paths()))
        except delivery.DeliveryError:
            return record
        left = InTree(role=role,
                      unit=unit,
                      branch=where[0],
                      head=where[1],
                      changes=where[2],
                      runs=(found.runs if found else ()) + (record.run_id,),
                      session=session(root, record.run_id,
                                      pipeline.report_format(context, role)),
                      how=how_it_ended(root, record))
        if left.changes or left.session:
            _save(root, left)
            context.log(f'{unit}: the {role} run {record.run_id} stopped '
                        f'({left.how}); the next {role} of {unit} here resumes '
                        'it')
    return record


def carry_forward(root: pathlib.Path, old: str, new: str) -> None:
    """Moves the records of interrupted runs from one commit to the next,
    after a commit of the pipeline's own that changed nothing they left,
    such as a record of runs."""
    if old == new:
        return
    for path in (root / paths.RUNS_DIR).glob(f'*/{RECORD_NAME}'):
        try:
            found = _parse(json.loads(path.read_text(encoding='utf-8')))
        except (OSError, ValueError):
            continue
        if found is not None and found.head == old and not found.resumed_by:
            _save(root, dataclasses.replace(found, head=new))


def note_resumption(root: pathlib.Path, run_id: str,
                    runs: Sequence[str]) -> None:
    """Records, in the run directory of ``run_id``, the interrupted runs
    that it resumed (``interruption.RESUMED_NAME``)."""
    folder = root / paths.RUNS_DIR / run_id
    if folder.is_dir():
        (folder / interruption.RESUMED_NAME).write_text(
            json.dumps({'runs': list(runs)}, indent=2) + '\n', encoding='utf-8')


def resumed_runs(root: pathlib.Path, run_id: str) -> tuple[str, ...]:
    """The interrupted runs that a run resumed, oldest first: they worked
    for its task, so a record of runs names them with it."""
    return interruption.resumed_runs(root, run_id)


def with_resumed(root: pathlib.Path, run_ids: Sequence[str]) -> list[str]:
    """Runs, each after the interrupted runs that it resumed: what a record
    of runs names for them."""
    found: list[str] = []
    for run_id in run_ids:
        found += [
            run for run in (*resumed_runs(root, run_id), run_id)
            if run not in found
        ]
    return found


def leftovers(root: pathlib.Path, repository: delivery.Repository, role: str,
              prefix: str) -> tuple[str, ...]:
    """The uncommitted paths that an interrupted run of a role, on a unit
    whose name starts with prefix, left in the work tree, which its
    resumption may find there (``find_in_tree``)."""
    found = find_in_tree(root, repository, role, prefix=prefix)
    return found.changes if found else ()
