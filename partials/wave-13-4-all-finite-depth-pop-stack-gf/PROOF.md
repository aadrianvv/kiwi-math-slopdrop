> **ID:** `Wave 13.4` · **Category:** Partial Theorem
> **Field:** Permutations, words and enumeration · **Source Year:** 2024
> **Target / Source:** [Mansour–Skogman–Smith, §5](https://arxiv.org/html/2401.06662v6#S5)
> **Verification Status:** ✅ Lean 4 checks the sortable-inversion-series algebraicity, the exact finite transfer formula, and uniqueness of the excursion matrix. [Lean statements](../../formalization/KiwiLean/Wave13_4.lean) · [replay](../../formalization/replays/check-wave13-4-pop-stack.sh).
> **Scope & Prior-Work Credit:** Credits Mansour–Skogman–Smith v6 for depth 2; retained scope is uniform algebraic/automaton characterization for every fixed finite ordinary depth (unlimited depth unclaimed).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed; the ranked theorem is Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-13-4.md)

---

# A uniform algebraic generating function at every finite pop-stack depth

## Statement

An *inversion sequence* of length $`n`$ is $`e=e_1\cdots e_n`$ with $`0\le e_i\le i-1`$.
Following [Mansour–Skogman–Smith, arXiv:2401.06662v6](https://arxiv.org/abs/2401.06662v6)
(MSS), a *pop stack* receives the entries of $`e`$ in order; at any time one may push the
next entry or pop the whole stack (top entry first) to the output, and $`e`$ is
*sortable* if some sequence of moves outputs $`e`$ in weakly increasing order. A pop stack
has *depth* $`k`$ if it may never contain more than $`k`$ distinct values (MSS,
Definition 3.9). By MSS Corollary 3.11, the inversion sequences sortable by a pop stack of
depth $`k`$ are exactly those avoiding $`120,\ 201,\ 1010`$ and $`k(k-1)\cdots10`$; by
MSS Proposition 3.4 these are the *layered* sequences whose maximal weakly decreasing runs
(layers) $`\tau_1\tau_2\cdots`$ satisfy $`\min\tau_{i+1}\ge\max\tau_i`$ and, by the depth
bound, have at most $`k`$ distinct values each. Let $`s_k(n)`$ be their number
($`s_k(0)=1`$ for the empty sequence) and $`S_k(x)=\sum_{n\ge0}s_k(n)x^n`$.

**Theorem.** For every fixed integer $`k\ge1`$, $`S_k(x)`$ is algebraic over
$`\mathbb Q(x)`$. Explicitly, with the $`(2k+3)`$-state automaton and the transfer matrices
$`U,D`$ defined below, $`S_k(x)=e_I^{\top}(I-xEU)^{-1}E\,\mathbf 1_{\mathrm{acc}}`$, where
$`E`$ is the unique matrix of formal power series with $`E=I+xUEDE`$.

Scope: fixed finite ordinary depth only. The unlimited-depth enumeration (MSS Open
Question 5.2) and the generalized $`(r,1)`$ pop stacks with $`r\ge2`$ are not treated.

## Original formulation

**Theorem.** For every fixed $`k\ge1`$, the ordinary generating function
for inversion sequences sortable by an ordinary one-pass pop stack of
depth $`k`$ is algebraic. A deterministic automaton with at most $`2k+3`$
states and the matrix equations below specify it exactly, uniformly
in $`k`$. The source is the bounded-depth direction after §5.2 of
[Mansour–Skogman–Smith (2024/25)](https://arxiv.org/html/2401.06662v6#S5).
Their characterization by $`\{120,201,1010,k(k-1)\cdots10\}`$ and
layer decomposition are prior. They compute depth one and describe
the depth-two generating tree. Their already solved generalized
$`(2,1)`$-stack is a different machine. Our earlier single depth-two
kernel is an independent specialized expression. This proves general
enumeration/algebraicity for fixed **finite ordinary depth**, not
the unlimited-depth or generalized $`(r,1)`$ cases.

## Colored walk bijection

Layer maxima weakly increase by Definition 3.3 of the source; a repeated maximum forces a constant second layer immediately after a strictly dropping layer (by the strict ascent at the boundary and the next layer's minimum being at least the preceding maximum), so no further equal-maximum layer is possible. Decompose into canonical blocks accordingly. Start with
a (possibly empty) run of zeros; all nonempty sequences have at least
one initial zero. A following block increases the latest maximum by
$`d\ge1`$ and its nonincreasing layer has length $`m\ge1`$ and
$`r\le k-1`$ strict drops. Choose the $`r`$ distinct values below the
new maximum from the $`d`$ possibilities not below the old maximum;
also choose the $`r`$ drop positions among $`m-1`$ noninitial entries.
If $`r>0`$, the block can be followed by a run of repeats of its maximum
in a separate, optional, folded layer, uniquely recovered by the
strict ascent. For $`r=0`$ that repeat run would not constitute a new
layer and is not allowed in the encoding.

The walk alphabet has down steps $`D_0,D_1`$ and up steps
$`U_0,U_1,F,R`$. All D steps lower height by one; all four up steps
raise it by one. Encode the initial zero string by $`U_0^p`$. A block
consists, in order, of $`d`$ D steps with the selected values marked
by $`D_1`$, an $`F`$ (the maximum itself), $`m-1`$ ordinary up steps
with the selected drop positions marked by $`U_1`$, and the optional
$`R`$'s for the folded repeat layer. The D and ordinary-up marks
have equal counts. Nonnegativity is exactly the slack condition:
the smallest height of the block is attained after its D run,
so the inversion-sequence upper bound at its first entry is precisely
the constraint checked at that point. All later entries satisfy
their upper bounds automatically. Positive height at the end is
allowed. Conversely the selected values in increasing order and
the drop positions recover the descending layer uniquely.
The accepted weight is $`x^{\#\text{up steps}}`$, exactly its length.

## Explicit automaton and algebraic system

Use an initial accepting state $`I`$ that loops on $`U_0`$ and
can begin a down run. The empty walk is accepted; a down transition
from height zero is rejected by the walk constraint. The remaining
states are:
- $`D_j`$, $`0\le j<k`$, for the down run with $`j`$ marks so far.
  $`D_0,D_1`$ here denote *states* with subscripts; the adjacent
  text describes input symbols of the same spelling.
- $`T_j`$, $`1\le j<k`$, for an up run with $`j`$ unpaid marks,
  known to come from a positive-mark block.
- $`H_0,H_1,F_R`$, all accepting. $`H_0`$ has paid zero marks;
  $`H_1`$ has finished paying a positive number of marks;
  $`F_R`$ is a nonempty folded repeat run.

From $`I,H_0,H_1,F_R`$, a down symbol begins a down run at mark
count zero or one as specified by the symbol. In a down state,
a down symbol adds its 0/1 mark provided the cap is respected.
$`F`$ leaves a down state for $`H_0`$ if its mark count is zero
and otherwise for $`T_j`$ with the same count. $`U_0`$ loops
on any $`T_j,H_0,H_1`$. $`U_1`$ reduces a $`T_j`$ count by one,
moving to $`H_1`$ when the count reaches zero. $`R`$ moves
$`H_1`$ to $`F_R`$ and loops at $`F_R`$. No other transitions
are allowed. This has $`2k+3`$ states;
for $`k=1`$ discard the unreachable $`H_1,F_R,T`$ states,
leaving three. The same transition scheme can keep the
unreachable states if desired.

Let $`U`$ and $`D`$ be the transition-count matrices for the
up and down families; transitions with distinct labels count
separately. Let $`E`$ count nonnegative excursions between
states, and $`P`$ count nonnegative prefixes between states,
both with up-step weight x and down-step weight 1. Then

```math
E=I_{\mathrm{mat}}+x U E D E,\qquad
P=E+x E U P.
```

The first formula decomposes a nonempty excursion by its first
up step and matching down step. For the second, a prefix is
either an excursion or an excursion followed by its last
departure from height zero, and then an arbitrary shifted
nonnegative prefix. Both decompositions are unique and
respect intermediate states. The desired GF is

```math
\boxed{e_I^\top (I_{\mathrm{mat}}-x E U)^{-1} E\,\mathbf{1}_\mathrm{acc}.}
```

$`E`$ is the unique formal solution with constant matrix
$`I_{\mathrm{mat}}`$: every nonconstant term in its equation
has a factor x. Its entries are algebraic by the formal
implicit-function theorem in its algebraic power-series form
(the Jacobian of the polynomial system in the entries of E
is the identity at $`x=0`$). The displayed inverse exists
because its constant matrix is the identity. Thus this finite
system is a uniform, exact generating function rather than a
new coefficient-guessing exercise or an enumeration limited
to any finite set of depths. The unbounded-depth case still
does not follow by taking a coefficientwise limit: the
number of mark-debt states then becomes unbounded.

**Replay.** The exact matrix equations reproduce 310 coefficients,
through size 30 at every depth from 1 to 10, against a separate
weighted-block coefficient computation. Depth one is also checked
against the Catalan formula. See checks/replay_all_depth_pop_stack.py.

## Prior work and what is new

From [MSS v6](https://arxiv.org/abs/2401.06662v6): Definition 3.3 and Proposition 3.4
(layered words = pop-stack sortable words = avoiders of $`120,201,1010`$), Definition 3.9
(depth counts distinct values), Proposition 3.10 and Corollary 3.11 (depth-$`k`$
characterization), Theorem 3.12 (depth one: Catalan numbers, after Martinez–Savage 2018),
Propositions 3.15–3.16 (recursive summation formulas for every depth, described there as
"rather difficult to use for computation"), §4.3 (generating tree for depth two, with the
remark that turning it into equations is hard "and even more difficult for larger values
of $`k`$"), and Open Questions 5.2–5.3. The transfer-matrix/first-return equations
$`E=I+xUED E`$, $`P=E+xEUP`$ for nonnegative walks with a finite-state control, and
algebraicity of their solutions, are standard (kernel/implicit-function arguments).

What this writeup adds: the block decomposition of layered inversion sequences into
coloured nonnegative walks with a $`(2k+3)`$-state control, giving an explicit algebraic
system for $`S_k(x)`$ uniformly in $`k`$. This answers the enumeration part of MSS Open
Question 5.3 in the case $`r=1`$ (ordinary pop stacks), $`k\ge2`$, at the level of an
algebraic generating function; it does not give closed forms. No earlier algebraic
generating function for $`k\ge2`$ was found (December 2026: arXiv listing queries on
pop-stack sorting of inversion sequences, MSS's citing works, OEIS searches of the
depth-2, depth-3 and depth-$`\ge5`$ initial terms — no OEIS entry).

Zenodo record (added in the verification campaign, 11 December 2026): Z. He, *Pop-stack sorting of inversion sequences*, Zenodo [10.5281/zenodo.24668448](https://doi.org/10.5281/zenodo.24668448) (record created 30 November 2026), also treats MSS Open Questions 5.2 and 5.3. For the generalized $`(r,1)`$ pop stack of depth $`k`$, which includes the ordinary stack ($`r=1`$) treated here, it gives a sortability criterion by inversion-graph components, a finite forbidden-pattern list and an exact count for each length by a transfer recursion; it gives no generating function, and the algebraic generating function and the $`(2k+3)`$-state automaton here are not in the record. For the unrestricted pop stack (Open Question 5.2, not treated here) the record gives an explicit ordinary generating function in terms of two kernel roots and orbit sums of a fractional-linear substitution; its series $`1+z+2z^2+6z^3+23z^4+101z^5+485z^6+\cdots`$ agrees with a brute-force count of layered inversion sequences.

## Reproducibility

The proof is computer-free; the bundled computations are **SANITY-ONLY**.
- `checks/replay_all_depth_pop_stack.py` (about 5 s): expands the matrix equations to
  order 30 for depths 1–10 and compares with a coefficient recursion built from the same
  block decomposition (so it tests the automaton against the decomposition, not the
  decomposition against the machine), and depth one with Catalan numbers.
- `checks/brute_force_machine.py` (added in the verification campaign, about 20 s):
  exhaustive search over all push/pop-all choices of a depth-$`k`$ pop stack on every
  inversion sequence of length $`\le8`$, depths 1–6, compared with the matrix GF. This
  is independent of the encoding.

Commands and expected output: [`checks/REPLAY.md`](checks/REPLAY.md).

## Lean ranked closure

[`wave13_4_ranked_closure`](../../formalization/KiwiLean/Wave13_4Closure.lean)
proves, for every positive ordinary depth, the actual sortable/walk count equality,
an algebraic generating function, the explicit finite transfer formula, and
uniqueness of the graded excursion solution. The bijection starts from actual
length-`n` lists satisfying the inversion predicate and executable pop-stack
sorting, not merely an abstract encoding.

From `formalization/`, run `./replays/check-wave13-4-cold.sh`. The strict
eight-module cold replay passed with source hashes, warnings as errors,
`--error=hasSorry`, and five axiom reports using only `propext`,
`Classical.choice`, and `Quot.sound`. Unlimited depth and generalized stacks are
outside scope. See [the verification record](../../formalization/WAVE13-4-SCOPE.md).
