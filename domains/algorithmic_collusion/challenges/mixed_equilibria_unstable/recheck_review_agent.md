# Recheck of `algorithmic_collusion@mixed_equilibria_unstable` against two texts

Run `20261212T134913Z-setup_reviewer-claude-code-a9d1`, Setup Reviewer, unattended.

Scope: the statements of the unit that rest on [1] Hofbauer and Hopkins (2005) and
[2] Pemantle (1990). These are the challenge's JSON file, its Lean file
`lean/LoopGT/Domains/AlgorithmicCollusion/Challenges/MixedEquilibriaUnstable.lean`, its
calibration (`calibration.json` and `Calibration.lean` with `Calibration/*.lean`), and its records
`mixed_equilibria_unstable/sources.json` and `unverified.json`. A search of these files for
"Hofbauer", "Hopkins", "Pemantle", "Brandière", "SFP" and "smooth fictitious" finds the two
sources in three places:

*   the module docstring of `MixedEquilibriaUnstable.lean`, section "Source", which quotes two
    passages of [CCPW26], Section 4.3;
*   the records of the two sources in `mixed_equilibria_unstable/sources.json`;
*   their entries in `mixed_equilibria_unstable/unverified.json`.

No calibration target, no `source` or `note` of `calibration.json` and no Lean definition cites
either text. The challenge is a conjecture with no baseline, so neither text supplies a value or
a bound.

Texts read:

*   [1] `notes/sources/algorithmic_collusion/hofbauer-hopkins-2005.pdf`, the published article,
    GEB 52 (2005) 133–152, doi:10.1016/j.geb.2004.06.006. I read all 20 pages, Sections 1 to 7 and
    the references.
*   [2] `notes/sources/algorithmic_collusion/pemantle-1990.pdf`, the JSTOR scan of
    Ann. Probab. 18(2) (1990) 698–712. I read all 15 pages from the page images: the abstract,
    Sections 1 to 4 and the references.

## [1] J. Hofbauer and E. Hopkins, *Learning in perturbed asymmetric games*, GEB 52(1) (2005) 133–152

### What the unit says of it

*   In the Lean docstring, the quote of [CCPW26], Section 4.3: "We conjecture that mixed equilibria
    cannot be learned in a regular repeated potential game because mixed equilibria cannot be
    learned in a potential game with classical smooth fictitious play (see Hofbauer and Hopkins,
    2005)."
*   In `sources.json`: the authors "J. Hofbauer", "E. Hopkins" (full names Josef Hofbauer and
    Ed Hopkins), the title, GEB 52(1), pages 133–152, 2005, doi:10.1016/j.geb.2004.06.006,
    `read: quoted`. The note says the record is known from [CCPW26], which cites the paper for
    the sentence above, "the case m = 0 of the question".
*   In `unverified.json`: "Only a 2000 discussion-paper version was seen, in part. It supports the
    question only as background; no value or definition of the challenge rests on it."

### What the text says

*   **Bibliographic data.** The header of p. 133 reads: Games and Economic Behavior 52 (2005)
    133–152, "Learning in perturbed asymmetric games", Josef Hofbauer and Ed Hopkins,
    doi:10.1016/j.geb.2004.06.006. The issue number is not printed on the pages. The record
    agrees with everything printed.
*   **What it proves.** The paper treats two-player bimatrix games under the perturbed best
    response dynamics (8), `ẋ = p(y) − x`, `ẏ = q(x) − y`. These are the mean ODE of stochastic or
    smooth fictitious play (Section 6). The abstract says that "mixed equilibria of partnership
    games are shown to be always unstable under all dynamics of this class". On p. 133 the paper
    equates rescaled partnership games with potential games ("(rescaled) partnership games, also
    known as potential games").
    *   Theorem 3.3: every orbit converges to the set of perturbed equilibria.
    *   Theorem 4.6: for an isolated interior equilibrium of a rescaled partnership game, the
        corresponding perturbed equilibrium is unstable for all admissible perturbations and all
        small `ε > 0`. The Jacobian `QH/ε − I` has a positive eigenvalue.
    *   Theorem 4.9: the same conclusion for a regular mixed equilibrium that is not interior,
        under the logit choice rule (7).

    Instability is a property of the linearisation on the tangent space `R^n_0 × R^m_0`
    (p. 142). A two-player exact potential game is a rescaled partnership game, because (9) with
    `α = β = 1` removes the column and row constants. So the paper proves, for two players, what
    [CCPW26] cites it for. The dynamics are the classical (`m = 0`) smoothed best response
    dynamics, and the instability is "for all small `ε`", in the sense the challenge uses.
    Footnote 7 adds that a perturbed strict equilibrium is stable.
*   **What it leaves open.** Games with more than two players are left aside (p. 141 f.; it
    refers to Hofbauer and Sandholm 2002 for convergence in multiplayer potential games). Partly
    mixed equilibria are covered only under Assumption A, which is shown for the logit rule.

### Comparison

*   The quoted sentence of [CCPW26] is a correct description of what [1] proves, within its
    two-player scope. [1] contradicts nothing in the docstring.
*   The `sources.json` record is right in every bibliographic field. Its note's phrase "the case
    m = 0 of the question" describes what [CCPW26] cites [1] for. [1] proves that case for two
    players: instances with `m = 0` and `I = 2`, for interior regular equilibria and, with the
    logit rule that the Setup uses, for regular partly mixed ones. It does not cover `I ≥ 3`. The
    note states nothing about `I`, so this is a matter of precision, not a contradiction.
*   The `unverified.json` entry is right that no value or definition rests on [1]. Its words "only
    a 2000 discussion-paper version was seen" and the record's `read: quoted` / "Not read"
    describe the earlier review, and are now out of date (Suggestions, below).
*   The earlier review's Suggestion 2 summarises Theorem 4.6 of the discussion paper. Theorem 4.6
    of the published text says the same.
*   [1] supports some of the challenge's choices: instability by an eigenvalue of the
    linearisation on the tangent space, "for all small `ε`", and stable perturbed strict
    equilibria, which target `nearFixedRadius` uses at `DD`. No targets rest on [1].

## [2] R. Pemantle, *Nonconvergence to unstable points in urn models and stochastic approximations*, Ann. Probab. 18(2) (1990) 698–712

### What the unit says of it

*   In the Lean docstring, the quote of [CCPW26], Section 4.3, before (25): "(SFP) cannot converge
    to an unstable rest point of (SBRD), see for example Pemantle (1990) or Brandière (1998)".
    The docstring adds: "That is what makes linear instability of the rest points near `θ` the
    sense in which `θ` 'cannot be learned'; the two texts were not read."
*   In `sources.json`: the author "R. Pemantle" (Robin Pemantle), the title, The Annals of
    Probability 18(2), pages 698–712, 1990, doi:10.1214/aop/1176990853, `read: quoted`, "Not
    read". The record says [CCPW26] cites the paper for the nonconvergence of (SFP) to an
    unstable rest point of (SBRD), the reason the question asks for linear instability.
*   In `unverified.json`: "Not read."

### What the text says

*   **Bibliographic data.** The header of p. 698 reads: The Annals of Probability, 1990, Vol. 18,
    No. 2, 698–712, "Nonconvergence to unstable points in urn models and stochastic
    approximations", by Robin Pemantle, Cornell University. The DOI is not printed on the scan.
    The record agrees with everything printed.
*   **Definition.** On p. 699, `T` is the linear approximation of `F` at a critical point `p`
    (`F(p + v) = T(v) + O(|v|²)`). "If some eigenvalue of `T` has positive real part then `p` is
    an unstable critical point … call `p` *linearly unstable* in this case."
    *   On p. 700, `F` is a vector field on an open subset `Δ` of an affine subspace, with values
        in the tangent space `TΔ`, so `T` acts on `TΔ`.
    *   A complex eigenvalue counts, and the inequality is strict. A point all of whose
        eigenvalues have nonpositive real part is not linearly unstable.
*   **Theorem 1 (p. 700).** Take a process `v(n+1) = v(n) + a_n F(v(n)) + ξ_n` in `Δ` with
    `E(ξ_n | F_n) = 0` and `F` at least `C²`. Assume that near `p`, for large `n`:
    *   (i) `p` is a linearly unstable critical point;
    *   (ii) `c_1/n^γ ≤ a_n ≤ c_2/n^γ`, with `γ ∈ (1/2, 1]`;
    *   (iii) the noise is omnidirectional, `E((ξ_n·θ)^+ | F_n) ≥ c_3/n^γ` for every unit
        `θ ∈ TΔ`;
    *   (iv) the noise is bounded, `|ξ_n| ≤ c_4/n^γ`.

    Then `P(v(n) → p) = 0`.

### Comparison

*   The quoted sentence of [CCPW26] says that (SFP) cannot converge to an unstable rest point,
    with Pemantle as an example of a source. This is what Theorem 1 proves, for processes that
    meet its conditions. Whether (SFP) of [CCPW26] meets them, (iii) in particular, is a claim of
    [CCPW26]. The unit only quotes it, and nothing in the unit rests on it.
*   The unit's reading, that this is why the question asks for linear instability, agrees with
    the text. Pemantle's hypothesis (i) is exactly that the critical point is linearly unstable.
    His definition, some eigenvalue of the linearisation on the tangent space of `Δ` with real
    part `> 0`, complex eigenvalues included, is the one the challenge states:
    *   `HasUnstableEigenvalueOn` with `x > 0`, a complex eigenpair allowed;
    *   restricted to `tangentSpace`, the directions of the affine hull of `G`;
    *   at a rest point for `τ > 0`, which lies in the relative interior of `G`, as Pemantle's
        `p` lies in the relatively open `Δ`.

    The calibration targets `complexEigenvalue` (complex eigenvalues count) and `positiveRealPart`
    (real part `0` does not count) separate the same two cases that Pemantle's definition does.
    Neither target cites [2].
*   The `sources.json` record is right in every bibliographic field. Its description of what
    [CCPW26] cites [2] for matches the text.
*   The docstring's "the two texts were not read", the record's `read: quoted` / "Not read" and
    the `unverified.json` entry describe the earlier review, and are now out of date for [2]
    (Suggestions, below). The text of [2] contradicts none of them.

## Contradictions

none. Neither text contradicts what the unit says of it, proves, assumes, defines or leaves open.
No bound or baseline and no Lean statement or definition rests on either text.

## Suggestions

These are bookkeeping, not contradictions by the texts. The pipeline that records this recheck
makes the changes; this run changes no file of the unit.

1.  The records of [1] and [2] in `mixed_equilibria_unstable/sources.json` could now say
    `read: full`, naming the files in `notes/sources/algorithmic_collusion/`. They could drop
    both sources from `unverified.json`.
2.  The note of [1] could say that [1] proves the classical case for two players only: Theorems
    4.6 and 4.9, `m = 0`, `I = 2`. The question's case `m = 0` with `I ≥ 3` is not in [1].
3.  The docstring's "the two texts were not read" could say that Pemantle (1990) was read, and
    that his "linearly unstable" (p. 699) is the definition `IsLinearlyUnstable` states.
    Brandière (1998) is still not read.

READ: 1, 2
FINDING: NONE
RECHECK: CONSISTENT
