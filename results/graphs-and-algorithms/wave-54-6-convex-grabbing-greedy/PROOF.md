> **ID:** `Wave 54.6` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2021
> **Target / Source:** [arXiv:2106.11247](https://arxiv.org/abs/2106.11247)
> **Verification Status:** ✅ Full ranked Lean closure. The weighted minimax/loss bounds and both exposed-red greedy statements are checked in score-difference and own-reward forms. [Exact Lean scope and strict replay](../../../formalization/WAVE54-6-SCOPE.md).
> **Scope & Prior-Work Credit:** Authors §5 already prove Greedy/Strong Greedy equivalence and refute no-reveal; retained scope is the proof for the equivalent Greedy pair.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-54-6.md)

---

# 54.06 | Every exposed red cherry is optimal

**Statement (setting of the source).** A *cake* is a finite set $`C`$ of
points (*cherries*) in general position in the plane, each with a weight
$`w(c)\in\{0,1\}`$ (red $`=1`$, green $`=0`$). Two players alternately remove
a point of $`\mathrm{Ex}(C)=\{c\in C: c\notin\mathrm{conv}(C\setminus\{c\})\}`$
from the current cake until it is empty; each player's score is the total
weight he removed, Alice (moving first) maximises hers and Bob maximises his.
A move is *optimal* if it attains the minimax value of the position.
Dvořák–Nicholson ([arXiv:2106.11247](https://arxiv.org/abs/2106.11247), §5)
conjecture: if $`\mathrm{Ex}(C)\cap R(C)\neq\varnothing`$ then some move taking
a red point of $`\mathrm{Ex}(C)`$ is optimal (Conjecture 22, Greedy-move) and
indeed every such move is optimal (Conjecture 23, Strong greedy-move).

**Theorem.** In the convex grabbing game, if a red point is a
vertex of the convex hull of the points still present, taking
that point is optimal. This proves both the Greedy-move and
Strong greedy-move conjectures, Conjectures 22 and 23 of
[Dvořák–Nicholson, *Massively Winning Configurations in the Convex
Grabbing Game on the Plane* (2021)](https://arxiv.org/html/2106.11247#S5).
They previously showed that their two conjectures are equivalent
(their Proposition 25); count this answer just once. More generally
(below), for arbitrary real weights, taking an exposed point whose weight
is the maximum weight among *all* remaining points is optimal.

## A value inequality for persistent legal removals

Allow an arbitrary fixed real reward $`w(v)`$ at each item;
write $`M`$ for an upper bound on all these rewards. Suppose any
nonempty reachable position $`S`$ has at least one legal removal,
and for any two distinct legal removals $`u,v`$ from $`S`$, each
remains legal after removing the other. The value $`F(S)`$ is the
maximum guaranteed difference between the next player's final
reward and the other player's, using only rewards in $`S`$.
With $`F(\varnothing)=0`$, minimax gives

```math
F(S)=\max_{v\text{ legal at }S}\bigl(w(v)-F(S-v)\bigr).
```

For each legal $`u`$ we claim

```math
w(u)\le F(S)+F(S-u)\le 2M-w(u).
```

The lower bound follows from the term for $`u`$ in the maximum.
For the upper bound induct on $`|S|`$ and choose an optimal move
$`v`$. If $`v=u`$, the sum is $`w(u)\le 2M-w(u)`$. Otherwise $`u`$
is legal at $`S-v`$ and $`v`$ is legal at $`S-u`$. The first fact
gives $`F(S-v)\ge w(u)-F(S-u-v)`$, and the second lets us apply
the induction bound to the position $`S-u`$ with move $`v`$.
Consequently

```math
\begin{aligned}
F(S)+F(S-u)
&=w(v)-F(S-v)+F(S-u)\\
&\le w(v)-w(u)+F(S-u-v)+F(S-u)\\
&\le w(v)-w(u)+2M-w(v)=2M-w(u).
\end{aligned}
```

This covers all cases, including singleton positions.

Whenever $`w(u)=M`$, the two bounds coincide; hence
$`F(S)=w(u)-F(S-u)`$. So every *maximum possible reward*
that is currently legal is optimal. More generally the
loss in score difference from a legal move $`u`$ is at most
$`2(M-w(u))`$. This need not make a green move optimal when
all red points are hidden.

## Applying it to convex hulls

An exposed point is outside the convex hull of the other points.
After deleting any other point, the hull of those other points
only shrinks. Therefore exposure persists, even for collinear
subpositions. Take $`M=1`$, rewards 1 for red and 0 for green.
Then every exposed red is a maximum-reward move and is optimal.
Maximizing reward difference is the same as maximizing own
reward because the total reward of the remaining points is fixed.

The proof works in any dimension, and in every finite
weighted persistent-removal game with the reward bound stated
above. Neither the separate no-reveal conjecture (already
refuted by the source) nor the asymptotic extremal score question
is addressed here.

**Novelty boundary.** Exact conjecture name, source ID,
published terminology, and public proof-repository checks
found no prior proof of the two equivalent statements.
The source's short equivalence argument is prior and distinct.

## Prior work and what is new

- The game is the convex grabbing game of Matsumoto, Nakamigawa and Sakuma
  (Graphs and Combinatorics 36 (2020)); the binary-weight setting, the
  conjectures and the implication Greedy-move $`\Rightarrow`$ Strong greedy-move
  (Proposition 25, by an exchange argument on two exposed reds) are from
  Dvořák–Nicholson, arXiv:2106.11247 v3, §5, which also refutes the separate
  No-reveal-move conjecture (Proposition 26).
- New here: the value inequality $`w(u)\le F(S)+F(S-u)\le 2M-w(u)`$ for games in
  which legal moves stay legal, and its consequence that a legal move of
  globally maximal weight is optimal. The verification campaign (2026-12)
  found no earlier statement of this lemma for the convex grabbing game or a
  proof of Conjectures 22–23 (searches recorded in the review report); this is
  a negative search result, not a priority certificate. The lemma concerns a
  legal item of *globally* maximal weight; taking merely the heaviest legal
  item is not optimal in general, even in persistent-removal games such as the
  two-ended stacks of D. E. Brown–L. G. Brown, *Graph games and the pizza
  problem*, arXiv:1509.07533 (introduction), and the bundled check below
  exhibits such failures in the convex grabbing game with integer weights.

## Reproducibility

The proof is pure; no computation is used. A **SANITY-ONLY** brute force,
[`checks/sanity_exposed_max_optimal.py`](checks/sanity_exposed_max_optimal.py)
(standard library, exact integer orientation tests, about 3 s), solves the
game exactly on 150 random point sets of 3–9 points in general position and
checks from every reachable position that every exposed red move (binary
weights) and every exposed globally-maximal move (integer weights) is
optimal; as a control it reports that an exposed point which is only the
heaviest *exposed* point is often not optimal. Command and expected output:
[`checks/REPLAY.md`](checks/REPLAY.md).

## Lean ranked closure

`KiwiLean.Wave54_6.wave54_6_general_ranked_closure` proves the arbitrary-type persistent-game value bounds, the two-sided loss bound, and optimality of every legal globally maximal-reward move. `KiwiLean.Wave54_6.wave54_6_ranked_closure` proves existence and universality for exposed red moves in the actual finite extreme-point convex-hull game, in both score-difference and own-reward forms. No general-position hypothesis or external computation is used.

From `formalization/`, run `./replays/check-wave54-6.sh`. The strict two-module cold replay passes with source hashes, warnings as errors, `--error=hasSorry`, and all 10 required reports using only `propext`, `Classical.choice`, and `Quot.sound`. See [WAVE54-6-SCOPE.md](../../../formalization/WAVE54-6-SCOPE.md).
