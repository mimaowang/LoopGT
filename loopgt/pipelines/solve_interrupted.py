"""Interrupted attempts of Solvers: keeping what a run left, resuming it.

A Solver's run that ends without its closing lines interrupted its
attempt if it stopped before it completed, on a usage limit, when the agent
exited with an error or when its command stopped, or if it completed without
a commit. A run that wrote its closing lines finished its attempt, whatever
it found, and a voided run never interrupts. Before the tree of an
interrupted run goes, what it holds beyond the base is kept as a snapshot
(``resume``), and the attempt's entry in the file of the attempts says
``interrupted``, with the snapshot, the agent's session, the brief and how
the run ended (``entry``).

Before anything else starts, the next step of the task is ``resume``
(``solve_steps``): one Solver for each attempt that waits (``resume_jobs``),
at the path of its tree, on its branch with the snapshot's files, resuming
its session where the backend can, and with its brief under a paragraph
that says how the run stopped and that the work goes on from its files and
its checkpoint, ``CHECKPOINT``. It is the same attempt: the same number,
direction, branch and round, checked as any attempt is once its run
completes, and its round counts only then. A run that stopped on a usage
limit ends the invocation first: the next one, after the limit has reset,
resumes it. An attempt that stops more than ``resume.MOST_RESUMPTIONS`` times
is closed as not verified, and so is one that waits on another base
(``close_moved``), whose snapshot stays for the operator to read. A run
that was to resume an attempt and did not start counts as a stop, and the
attempt waits on (``unstarted``); closed that way, its snapshot stays too.
The snapshot of an attempt that ended otherwise is deleted with its branch.

If the command itself stops while Solvers run, their trees and the list of
them in the file of the attempts (``running``) stay, and the next start
settles them first (``recover``): it keeps their runs, closes the records
that still say ``running``, takes the snapshot of what each left, and checks
each run that completed, as the round would have.

The functions here are the scheduler's (``solve``), split out of it for its
length: they take it as their first argument.
"""

# pylint: disable=protected-access
# The scheduler's own helpers (module docstring).

from collections.abc import Sequence
import dataclasses
import datetime
import os
import pathlib
from typing import Any

from loopgt.core import paths
from loopgt.launcher import run_record
from loopgt.launcher import usage_limits
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import resume
from loopgt.pipelines import solve_state
from loopgt.records import unit_runs

SOLVER_ROLE = 'solver'
# Where a Solver keeps its checkpoint in its work tree
# (agents/prompts/solver.md), which a snapshot keeps.
CHECKPOINT = 'notes/checkpoint_solve.md'


@dataclasses.dataclass(frozen=True)
class Job:
    """One Solver's run.

    Attributes:
        number: The attempt's number.
        side: Its direction.
        branch: Its branch.
        task: What the run is told.
        family: The family of its route, if its round has a plan.
        round: Its round.
        brief: The attempt's brief, if the task is another: a resumed run's
            task is the brief under a paragraph.
        session: The session that the run resumes, or None.
        snapshot: The commit of the snapshot that a resumed run starts on,
            or None for the base.
        resumes: The runs of the attempt that stopped, which this one
            resumes; none for a new attempt.
        base: The base that the attempt left, if not the scheduler's: a run
            that a stopped command left on another base.
    """
    number: int
    side: str
    branch: str
    task: str
    family: str = ''
    round: int = 0
    brief: str = ''
    session: str | None = None
    snapshot: str | None = None
    resumes: tuple[str, ...] = ()
    base: str = ''

    @property
    def given(self) -> str:
        """The attempt's brief."""
        return self.brief or self.task


@dataclasses.dataclass(frozen=True)
class Kept:
    """What an interrupted run left.

    Attributes:
        how: How it ended (``resume.how_it_ended``).
        snapshot: Its snapshot, None if its tree held nothing beyond the
            base.
        session: The agent's id of its session, or None.
        closed: Whether the attempt stopped too often to be resumed again.
        limit: Whether it stopped on a usage limit.
    """
    how: str
    snapshot: resume.Snapshot | None = None
    session: str | None = None
    closed: bool = False
    limit: bool = False


def output(root: pathlib.Path, run_id: str) -> str:
    """The final message of a run, '' if it has none."""
    try:
        return (root / paths.RUNS_DIR / run_id /
                run_record.OUTPUT_NAME).read_text(encoding='utf-8',
                                                  errors='replace')
    except OSError:
        return ''


def failed(scheduler: Any, job: Job, run_id: str | None,
           problems: list[str]) -> dict:
    """The entry of a run whose attempt cannot count."""
    return {
        'number': job.number,
        'base': scheduler.base,
        'side': job.side,
        'branch': job.branch,
        'run_id': run_id,
        'outcome': solve_state.NOT_VERIFIED,
        'claim': None,
        'value': None,
        'commit': None,
        'problems': problems,
        'method': '',
        'obstacle': '',
        'said': '',
        'searched': '',
    }


def checked(scheduler: Any, job: Job, record: run_record.RunRecord | Exception,
            tampered: Sequence[str]) -> dict:
    """The entry of a run that is checked (``solve``, "Checking"); a check
    that fails is the attempt's."""
    if isinstance(record, Exception):
        return failed(scheduler, job, None,
                      [f'the Solver did not start: {record}'])
    if tampered:
        return failed(scheduler, job, record.run_id, list(tampered))
    try:
        return scheduler.check(job, record, scheduler.best())
    except Exception as error:  # pylint: disable=broad-exception-caught
        return failed(scheduler, job, record.run_id,
                      [f'the check did not end: {error}'])


def running_entry(scheduler: Any, job: Job) -> dict:
    """What the file of the attempts keeps of a Solver while it runs."""
    return {
        'number':
            job.number,
        'base':
            scheduler.base,
        'side':
            job.side,
        'branch':
            job.branch,
        'family':
            job.family,
        'round':
            job.round,
        'task':
            job.given,
        'resumes':
            list(job.resumes),
        'started':
            datetime.datetime.now(datetime.timezone.utc
                                 ).isoformat(timespec='seconds'),
    }


def prepare(scheduler: Any, job: Job) -> pathlib.Path | Exception:
    """Makes a job's work tree: a new branch from the base, or, for a
    resumed run, its branch with the files of its snapshot, at the path of
    the run it resumes. A failure is the job's."""
    tree = resume.tree_path(scheduler.root, job.branch)
    try:
        if job.resumes and job.snapshot:
            resume.restore(scheduler.root, scheduler.repository, job.snapshot,
                           job.branch, tree)
            return tree
        if job.resumes:
            scheduler._drop([job])
        return resume.new_tree(scheduler.root, scheduler.repository,
                               scheduler.base, job.branch)
    except (delivery.DeliveryError, OSError) as error:
        resume.remove_tree(scheduler.repository, tree)
        return error


def stopped(scheduler: Any, job: Job, record: run_record.RunRecord) -> bool:
    """Whether a run interrupted its attempt (module docstring)."""
    if record.status == run_record.VOIDED:
        return False
    lines = solve_state.closing_lines(output(scheduler.root, record.run_id))
    if 'ATTEMPT' in lines:
        return False
    if resume.interrupted(record):
        return True
    try:
        committed = scheduler.repository.git('rev-parse',
                                             job.branch) != (job.base or
                                                             scheduler.base)
    except delivery.DeliveryError:
        committed = False
    return not committed


def keep(scheduler: Any, job: Job, tree: pathlib.Path,
         record: run_record.RunRecord | Exception) -> Kept | None:
    """Keeps what an interrupted run left in its tree, before the tree
    goes; None for a run that did not interrupt its attempt, or that left
    nothing to go on from."""
    if not isinstance(record, run_record.RunRecord) or not stopped(
            scheduler, job, record):
        return None
    root = scheduler.root
    how = resume.how_it_ended(root, record)
    limit = usage_limits.find(root, record.run_id) is not None
    times = solve_state.interruptions(scheduler.state['attempts'],
                                      job.number) + 1
    if times > resume.MOST_RESUMPTIONS:
        return Kept(how, closed=True, limit=limit)
    session = resume.session(
        root, record.run_id,
        pipeline.report_format(scheduler._context(), SOLVER_ROLE))
    try:
        snapshot = resume.snapshot(scheduler.repository, tree, job.base or
                                   scheduler.base, record.run_id)
    except (delivery.DeliveryError, OSError) as error:
        scheduler.log(f'{scheduler.unit}: what run {record.run_id} left could '
                      f'not be kept: {error}')
        return None
    if snapshot is None and session is None:
        return None
    return Kept(how, snapshot, session, limit=limit)


def entry(scheduler: Any, job: Job, record: run_record.RunRecord,
          kept: Kept) -> dict:
    """The entry of a run that interrupted its attempt: ``interrupted``,
    or not verified once the attempt is closed."""
    attempt = failed(scheduler, job, record.run_id,
                     [f'the run stopped before it ended: {kept.how}'])
    lines = solve_state.closing_lines(output(scheduler.root, record.run_id))
    attempt.update(method=lines.get('METHOD', ''),
                   obstacle=lines.get('OBSTACLE', ''),
                   said=lines.get('ATTEMPT', ''),
                   searched=lines.get('SEARCHED', ''))
    if kept.closed:
        attempt['problems'].append(
            f'it stopped {resume.MOST_RESUMPTIONS + 1} times, so it is closed')
        return attempt
    snapshot = kept.snapshot
    attempt.update(outcome=solve_state.INTERRUPTED,
                   task=job.given,
                   ended=kept.how,
                   session=kept.session,
                   snapshot=snapshot.ref if snapshot else None,
                   snapshot_commit=snapshot.commit if snapshot else None,
                   files=list(snapshot.files) if snapshot else [],
                   left_out=list(snapshot.left_out) if snapshot else [])
    return attempt


def unstarted(scheduler: Any, job: Job, error: Exception) -> dict:
    """The entry of a run that was to resume an attempt and did not start,
    or left no record: the attempt waits on as it was, and counts it as a
    stop; past ``MOST_RESUMPTIONS`` resumptions it is closed, and its
    snapshot kept."""
    attempts = scheduler.state['attempts']
    last = dict(solve_state.last_entries(attempts).get(job.number) or {})
    problem = f'the run that was to resume it did not start: {error}'
    if (last.get('outcome') != solve_state.INTERRUPTED or
            solve_state.interruptions(attempts,
                                      job.number) > resume.MOST_RESUMPTIONS):
        attempt = failed(scheduler, job, None, [
            problem, 'so it is closed; its files stay in '
            f'{last.get("snapshot") or "no snapshot"}'
        ])
        attempt.update(snapshot=last.get('snapshot'),
                       snapshot_commit=last.get('snapshot_commit'))
        return attempt
    last.update(run_id=None, problems=[*(last.get('problems') or []), problem])
    return last


def resume_jobs(scheduler: Any) -> list[Job]:
    """The runs that resume the attempts that wait (module docstring)."""
    attempts = scheduler.state['attempts']
    conversation = pipeline.resumes_sessions(scheduler._context(), SOLVER_ROLE)
    jobs = []
    for waiting in solve_state.pending(attempts, scheduler.base):
        number = int(waiting['number'])
        runs = tuple(
            attempt['run_id']
            for attempt in attempts
            if int(attempt.get('number') or 0) == number and attempt.get(
                'outcome') == solve_state.INTERRUPTED and attempt.get('run_id'))
        talk = conversation and bool(waiting.get('session'))
        jobs.append(
            Job(number,
                waiting['side'],
                waiting['branch'],
                resume.paragraph(runs,
                                 waiting.get('ended') or 'it stopped', talk,
                                 CHECKPOINT) + '\n\n' + waiting['task'],
                waiting.get('family') or '',
                round=int(waiting.get('round') or 0),
                brief=waiting['task'],
                session=waiting.get('session') if talk else None,
                snapshot=waiting.get('snapshot_commit'),
                resumes=runs))
    return jobs


def settle(scheduler: Any, job: Job, record: run_record.RunRecord | Exception,
           kept: Kept | None, tampered: Sequence[str]) -> str:
    """Records the entry of one job's run, and says in a few words what came
    of it: the attempt checked, interrupted, or closed. Once the attempt has
    ended, its branch goes unless it holds, and so do its snapshots; a run
    that stopped on a usage limit ends the invocation (module docstring)."""
    attempts = scheduler.state['attempts']
    moved = bool(job.base) and job.base != scheduler.base
    if moved:
        attempt = failed(
            scheduler, job, getattr(record, 'run_id', None),
            ['the command stopped while it ran, and the base moved since'])
        attempt['base'] = job.base
        if kept is not None and kept.snapshot is not None:
            attempt.update(snapshot=kept.snapshot.ref,
                           snapshot_commit=kept.snapshot.commit)
    elif job.resumes and not isinstance(record, run_record.RunRecord):
        attempt = unstarted(scheduler, job, record)
    elif kept is not None and not tampered:
        attempt = entry(scheduler, job, record, kept)
    else:
        attempt = checked(scheduler, job, record, tampered)
    attempt.update(round=job.round, family=job.family)
    if job.resumes:
        attempt['resumes'] = list(job.resumes)
    attempts.append(attempt)
    solve_state.save(scheduler.root, scheduler.state)
    outcome = attempt['outcome'] + (f', {attempt["value"]}'
                                    if attempt['value'] else '')
    scheduler.log(
        f'{scheduler.unit}: {job.side}: run '
        f'{attempt["run_id"] or "-"}: {outcome}' +
        (f' ({"; ".join(attempt["problems"])})' if attempt['problems'] else ''))
    if (attempt['outcome'] != solve_state.VERIFIED and
            scheduler._exists(job.branch)):
        scheduler.repository.git('branch', '-q', '-D', job.branch)
    if (attempt['outcome'] != solve_state.INTERRUPTED and attempt['run_id'] and
            not moved):
        for earlier in attempts:
            if int(earlier.get('number') or 0) == job.number:
                resume.delete(scheduler.repository, earlier.get('snapshot'))
    if attempt['outcome'] == solve_state.INTERRUPTED and kept and kept.limit:
        scheduler.halted = (
            f'the Solver run {attempt["run_id"]} stopped on its account\'s '
            'usage limit: run the command again once the limit has reset, and '
            'it resumes the attempt')
    return f'{job.side}: {outcome}'


def count_round(scheduler: Any) -> None:
    """Counts the round once none of its attempts waits to be resumed, and
    keeps the best branches alone."""
    if not solve_state.pending(scheduler.state['attempts'], scheduler.base):
        scheduler.state['rounds'] += 1
        solve_state.save(scheduler.root, scheduler.state)
    scheduler.prune()


def recover(scheduler: Any) -> None:
    """Settles what a command that stopped while Solvers ran left, and
    closes the attempts that wait on another base (module docstring)."""
    running = scheduler.state.get('running') or []
    if running:
        scheduler.log(f'{scheduler.unit}: the last command stopped while '
                      f'{len(running)} Solver(s) ran; settling what they left')
    here = False
    for found in running:
        try:
            job = Job(int(found['number']),
                      found['side'],
                      found['branch'],
                      found['task'],
                      found.get('family') or '',
                      round=int(found.get('round') or 0),
                      resumes=tuple(found.get('resumes') or ()),
                      base=found.get('base') or scheduler.base)
        except (KeyError, TypeError, ValueError):
            continue
        here = here or job.base == scheduler.base
        tree = resume.tree_path(scheduler.root, job.branch)
        record = left_run(scheduler, tree) if tree.is_dir() else None
        kept = keep(scheduler, job, tree, record) if record else None
        resume.remove_tree(scheduler.repository, tree)
        settle(
            scheduler, job,
            record if record is not None else pipeline.PipelineError(
                'the command stopped while it ran, and its work tree is gone'),
            kept, ())
    scheduler.state['running'] = []
    solve_state.save(scheduler.root, scheduler.state)
    if here:
        count_round(scheduler)
    close_moved(scheduler)


def left_run(scheduler: Any, tree: pathlib.Path) -> run_record.RunRecord | None:
    """Keeps the Solver's run that a stopped command left in a tree, with
    the runs it started, and returns its record as it was left
    (``resume.close_left``)."""
    found = []
    for file in (tree / paths.RUNS_DIR).glob(f'*/{run_record.RECORD_NAME}'):
        data = pipeline.read_json(file)
        if data.get('role') == SOLVER_ROLE and not data.get('parent_run'):
            found.append(file.parent.name)
    if not found:
        return None
    root, run_id = scheduler.root, max(found)
    pipeline.keep_runs(tree, root, run_id)
    scheduler.run_ids.append(run_id)
    report_format = pipeline.report_format(scheduler._context(), SOLVER_ROLE)
    environ = os.environ if scheduler.environ is None else scheduler.environ
    for child in unit_runs.descendants(root, [run_id]):
        resume.close_left(root, child, report_format, environ)
    return resume.close_left(root, run_id, report_format, environ)


def close_moved(scheduler: Any) -> None:
    """Closes the attempts that wait on another base; their snapshots stay
    for the operator to read."""
    changed = False
    for waiting in solve_state.last_entries(
            scheduler.state['attempts']).values():
        if (waiting.get('outcome') == solve_state.INTERRUPTED and
                waiting.get('base') != scheduler.base):
            waiting['outcome'] = solve_state.NOT_VERIFIED
            waiting['problems'] = [
                *(waiting.get('problems') or []),
                'the base moved, so it is closed; its files stay in '
                f'{waiting.get("snapshot") or "no snapshot"}'
            ]
            changed = True
            if scheduler._exists(waiting['branch']):
                scheduler.repository.git('branch', '-q', '-D',
                                         waiting['branch'])
    if changed:
        solve_state.save(scheduler.root, scheduler.state)
