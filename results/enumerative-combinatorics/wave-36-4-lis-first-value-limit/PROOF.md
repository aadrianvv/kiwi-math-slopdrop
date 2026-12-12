> **ID:** `Wave 36.4` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2026
> **Target / Source:** [MathOverflow 510614 (smallest possible first value of an LIS)](https://mathoverflow.net/questions/510614/smallest-possible-first-value-of-a-longest-increasing-subsequence-of-a-random-pe)
> **Verification Status:** 🟡 Partial or premise-relative Lean 4 verification · [exact scope and replay](../../../formalization/SCOPES.md)
> **Supporting Proofs:** [`supporting/LIS-FIRST-VALUE-SQUARE-ROOT.md`](supporting/LIS-FIRST-VALUE-SQUARE-ROOT.md)
> **Scope & Prior-Work Credit:** [Hold resolved: Cleared with reviewed proof] Minimum possible first value M_n over all LIS of a uniform permutation: (R_n, M_n)/sqrt(n) -> (R, Y), P(Y>y) = e^(-y)/(1+y), E[M_n]/sqrt(n) -> e*E_1(1). Credits Cator–Pimentel (2009) and Seppäläinen (1999).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED-AFTER-REPAIR — [report](../../../review/reports/wave-36-4.md)

---

# The smallest possible first value of a random longest increasing subsequence

## Statement

Let $`\pi`$ be uniform on $`S_n`$ (positions and values both in $`[n]=\{1,\dots,n\}`$),
and let $`L(\pi)`$ be the length of a longest increasing subsequence (LIS). Call a
position $`i`$ a *first point* if some LIS $`\pi_{i_1}<\dots<\pi_{i_{L}}`$, $`i_1<\dots<i_L`$,
has $`i_1=i`$. Following
[MathOverflow 510614](https://mathoverflow.net/questions/510614/smallest-possible-first-value-of-a-longest-increasing-subsequence-of-a-random-pe)
(asked 2026, no answer when checked in December 2026), put

```math
M_n=\min\{\pi_i : i \text{ a first point}\},\qquad
R_n=\max\{i : i \text{ a first point}\}.
```

The question asks for the order of $`\mathbb E M_n`$, whether $`\mathbb E M_n\sim c\sqrt n`$
with which $`c`$, and for any limit law. Let $`(R,Y)`$ be a random pair with
$`R\sim\mathrm{Exp}(1)`$ and, conditional on $`R=r`$, $`Y\sim\mathrm{Exp}(1+r)`$; that is,
$`P(R\in dr,\,Y>y)=e^{-r}e^{-(1+r)y}\,dr`$ for $`r>0,\ y\ge0`$.

**Theorem.** As $`n\to\infty`$, $`(R_n/\sqrt n,\,M_n/\sqrt n)\to(R,Y)`$ in distribution,
the family $`\{M_n/\sqrt n\}`$ is uniformly integrable, and

```math
P(Y>y)=\frac{e^{-y}}{1+y}\ (y\ge 0),\qquad
\lim_{n\to\infty}\frac{\mathbb E M_n}{\sqrt n}=\mathbb E Y=e\,E_1(1)=0.5963473623\ldots,
```

where $`E_1(1)=\int_1^\infty e^{-u}u^{-1}\,du`$. Moreover $`\mathbb E R_n/\sqrt n\to1`$.
The first points form an antichain (§1), so the first point at position $`R_n`$ has
value $`M_n`$: the two statistics are the coordinates of the same point.

**Setup and notation.** All planar Poisson processes have intensity one. For points
$`p<q`$ (coordinatewise), $`L(p,q)`$ is the maximal number of Poisson points on a
strictly increasing chain in the open-closed box $`(p,q]`$, i.e. a point at $`p`$ is
excluded and a point at $`q`$ included (the convention of Cator–Pimentel, before
reflection; all endpoints used below are almost surely not Poisson points, so the
convention plays no role). "Busemann increments" are the limits
$`\lim_n [L(p,q_n)-L(p',q_n)]`$ along endpoints $`q_n\to\infty`$ in direction $`(1,1)`$,
which exist by [Cator–Pimentel (2012)](https://arxiv.org/abs/0901.2450), Theorem 2.2
and (3.2), after reflecting the plane through the origin. A *mark* is a Poisson point.

## Original formulation

Let M_n be the smallest possible first value of a longest increasing
subsequence (LIS) of a uniform permutation of [n], and let R_n be
the largest possible first position.

**Theorem.** The pair $`(R_n,M_n)/\sqrt n`$ converges in law to $`(R,Y)`$, where
R is exponential of rate 1 and, conditional on R=r, Y is exponential
of rate 1+r. In particular, for y≥0,

```math
P(Y>y)=\frac{e^{-y}}{1+y},\qquad
\frac{E M_n}{\sqrt n}\longrightarrow
\int_0^\infty\frac{e^{-y}}{1+y}\,dy
=e\int_1^\infty\frac{e^{-u}}u\,du
=0.5963473623\ldots .
```

Thus both the expectation question, including its constant, and the
limit-law question are answered. This strengthens the separate short
square-root-order argument bundled in `supporting/LIS-FIRST-VALUE-SQUARE-ROOT.md`.

## 1. In a suitable Poisson coupling the first point stabilizes

Use intensity-one planar Poisson points in the whole plane. Put
$`t_n=\sqrt n`$. In the strip $`0<x<t_n,\ y>0`$, let $`V_n`$ and
$`V_n^+`$ be the heights of the $`n`$th and $`(n+1)`$st arrivals,
respectively. Set $`T_n=(V_n+V_n^+)/2`$ and $`q_n=(t_n,T_n)`$.
Exactly the first $`n`$ marks lie in the interior of this rectangle.
Their horizontal coordinates are independent uniform marks on $`(0,t_n)`$,
independent of their ordered heights, so ranking the heights and reading
in increasing horizontal coordinate gives a uniform permutation in
$`S_n`$. Both $`V_n/t_n`$ and $`V_n^+/t_n`$ tend almost surely to 1:
the arrival-height gamma (equivalently Poisson-count) tail at any fixed
relative deviation is exponentially summable in $`n`$. Borel–Cantelli
does not require independence between rectangles. Hence $`T_n/t_n\to1`$.
The midpoint ensures that reflection changes no boundary-point convention.

Write $`L(p,q)`$ for Poisson increasing-path length, excluding a
point at p if any and including q. For a fixed rational x>0 and n
large, $`L(0,q_n)-L((x,0),q_n)>0`$ holds exactly when every longest
path starts at horizontal coordinate less than x; equality holds
exactly when at least one such path starts to the right of that threshold.
There is almost surely no Poisson point on a fixed rational vertical
line, so this test locates the largest possible first x-coordinate
$`R_n^{\mathrm{coord}}`$. The analogous vertical test locates the
largest possible first y-coordinate $`H_n^{\mathrm{coord}}`$.

Apply [Cator–Pimentel, Theorem 2.2, equation (3.2), and Corollary 5.5](https://arxiv.org/abs/0901.2450)
after the reflection through the origin, at direction southwest along
the diagonal. Their geodesic stabilization holds for every endpoint
sequence with that limiting direction on a probability-one event.
Equivalently, for the countable set of rational tests here the
finite differences stabilize to the northeast Busemann increments.
One can see the difference statement directly: the two limiting
rays coalesce; take a common Poisson point on them, which belongs
to both finite geodesics for all sufficiently large n by local
stabilization, and cancel the two lengths beyond that point.
On each axis, these increments are the counting process of a
rate-one Poisson process (vertical also by reflection across the
diagonal). Thus $`R_n^{\mathrm{coord}}\to R`$ and
$`H_n^{\mathrm{coord}}\to H`$ almost surely, where R and H are the first
positive atoms on their respective axes. Independence of R and H
is not needed.

The eligible first Poisson points form an antichain: if two were
strictly ordered in both coordinates, the earlier one could prefix
a longest path starting with the later one. In particular the
rightmost first point also has the smallest possible first height.
All first-point candidates lie in
$`[0,R_n^{\mathrm{coord}}]\times[0,H_n^{\mathrm{coord}}]`$, eventually a bounded
random box. There are finitely many Poisson points there and all
x-coordinates are distinct. Hence convergence of $`R_n^{\mathrm{coord}}`$
implies eventual equality to an actual x-coordinate R, and the
rightmost first point itself eventually equals a single Poisson
point $`(R,Y)`$.

For fixed positive rational x and y, the counts in
$`[0,x]\times[0,T_n]`$ and $`[0,t_n]\times[0,y]`$, divided by t_n,
tend almost surely to x and y respectively by the Poisson strong
law and $`T_n/t_n\to 1`$. Monotone rational bracketing makes this
valid at the bounded random coordinates R and Y as well. This
converts actual coordinates to permutation ranks and proves the
claimed joint convergence once the law of (R,Y) is determined.

## 2. Computing the first point using the stationary stick process

At height v let $`\nu_v`$ be the point measure of horizontal
northeast Busemann increments. Every deterministic horizontal
slice has stationary rate-one Poisson particle law. As height
**decreases**, this is the standard right-jump Hammersley process:
at a Poisson mark (u,v) the nearest particle on the left jumps
right to u. Its initial configuration at the top of any interval is
measurable using only Poisson points above it, so the marks below
are independent drivers. This follows by applying the
[Cator–Pimentel Busemann dynamics, §3–4](https://arxiv.org/abs/0901.2450)
to the coordinates reflected through the origin. Alternatively,
the single-mark rule follows directly from last passage: writing
future height as minus remaining longest-path length, just above the
mark take the last horizontal jump s to the left of u. Incorporating
the mark lowers the relative height by one precisely on [s,u), which
removes the jump at s and introduces one at u.

In increasing height, follow the particle that is at $`R`$ at height
zero. Let $`\tau`$ be its first left jump, or infinity if none occurs.
The downward process jumps right, so the upward jump departs from its
initial coordinate $`R`$ at the location of the original Poisson mark
that precipitated the downward arrival there. We first compute the law
of $`\tau`$, without assuming it is finite.

We use a small boundary-output fact for the stationary right-jump
process. Start at a tagged particle with the gaps to its right i.i.d.
unit exponentials. Its jump times are a Poisson process of rate one.
Here are details. In gap coordinates $`g_i`$, $`i\ge 0`$, a jump of size
s in gap i occurs with rate ds for $`0<s<g_i`$, moves s from gap i to
gap i−1 when $`i\ge 1`$, and removes s from the half-line when i=0.
The latter transitions are the tagged particle's jumps. This subsystem
is autonomous. The independent exponential law is stationary for the
full stick process, hence for this half-line restriction; see
[Seppäläinen's stick-process construction and invariant measures, §2](https://arxiv.org/abs/math/9909011)
and reflect the index orientation as needed. In the stationary
time reversal, the boundary removals are births of size s at the
state-independent rate $`e^{-s}\,ds`$: changing variables from old
gap $`g_0=h_0+s`$ to $`h_0`$ in the measure $`e^{-g_0}\,dg_0\,ds`$
gives $`e^{-h_0}\,dh_0\,e^{-s}\,ds`$. The other reversed moves
transfer mass internally. The boundary-birth counting process is
Poisson with rate $`\int_0^\infty e^{-s}ds=1`$, since its conditional
jump intensity is this constant in every state. Reverse time again
to obtain exactly the boundary-output fact. This argument uses the
standard Markov time reversal of the stationary half-line process,
not an independence assumption about successive forward waiting
times.

> **Verification-campaign repair (justification of the boundary-output fact).** The
> reversal argument above computes the reversed generator of an infinite-dimensional
> Markov process formally; the identification of the reversed process is asserted, not
> proved. The fact is used only in the following form, which we derive directly from the
> cited Busemann results. *Let the configuration at height $`y`$ be a rate-one Poisson
> process $`\nu`$, let the marks in $`\mathbb R\times(0,y)`$ be an independent rate-one
> Poisson process, and run the right-jump process downward from height $`y`$ to $`0`$.
> Conditional on the first positive particle $`S`$ of $`\nu`$ being at $`r`$ (and on
> $`\nu`$ restricted to $`(0,r]`$), the probability that this particle never moves is
> $`e^{-y}`$, and this event is a function of $`\nu`$ restricted to $`(r,\infty)`$ and of
> the marks in $`(r,\infty)\times(0,y)`$ only.*
>
> *Proof.* Fix $`c\in\mathbb R`$. Say a mark $`(u,v)`$ with $`u>c`$ produces a *crossing
> of $`c`$* if the particle that jumps to $`u`$ was at some $`s\le c`$. There is always a
> particle $`\le c`$ (infinitely many particles lie to the left and particles only move
> right), so a mark $`u>c`$ produces a crossing exactly when no particle lies in
> $`(c,u)`$; otherwise it moves a particle of $`(c,\infty)`$ inside $`(c,\infty)`$.
> Hence the configuration on $`(c,\infty)`$ evolves autonomously, and the crossing
> times are $`\Phi(\nu|_{(c,\infty)}-c,\ \text{marks in }(c,\infty)\times(0,y)\text{ shifted by }-c)`$
> for one fixed measurable map $`\Phi`$, the same for every $`c`$. By the single-mark rule
> proved above, passing downward through a mark raises $`L((c,\cdot),q)`$ by one exactly
> at a crossing of $`c`$; so the crossing times of $`c`$ in $`(0,y)`$ are the vertical
> Busemann increments along the segment $`\{c\}\times(0,y)`$. In the stationary picture
> these form a rate-one Poisson process (Cator–Pimentel, Proposition 3.1(3) and
> Corollaries 5.4–5.5, $`\alpha=5\pi/4`$, $`\lambda(\alpha)=1`$, reflected), and at fixed
> $`c`$ the input of $`\Phi`$ is a rate-one Poisson configuration on $`(0,\infty)`$ with
> independent rate-one marks. Thus $`\Phi`$ applied to such an input has no crossing in a
> time interval of length $`y`$ with probability $`e^{-y}`$. Now condition on $`S=r`$:
> by the independence properties of the Poisson process, $`\nu|_{(r,\infty)}-r`$ is again a
> rate-one Poisson process on $`(0,\infty)`$, independent of $`\nu|_{(0,r]}`$ and of all
> marks. While the tagged particle sits at $`r`$ it is the nearest particle $`\le r`$ to any
> $`u>r`$ with $`(r,u)`$ empty of particles, so the first crossing of $`r`$ is exactly the
> first jump of the tagged particle. Therefore the tagged particle never moves iff
> $`\Phi(\nu|_{(r,\infty)}-r,\dots)`$ has no crossing, which has conditional probability
> $`e^{-y}`$ and depends only on the data to the right of $`r`$. $`\square`$
>
> This is the Hammersley-process analogue of Burke's theorem; compare
> [Cator–Groeneboom (2005), Theorem 3.1](https://arxiv.org/abs/math/0506590).

Fix y≥0 and at height y let S denote the first positive particle.
Run the right-jump process downward from height y to zero.
The event that the particle at R at height zero has never moved
during this interval is equivalent to both of the following:
- S does not move during the downward interval;
- there are no Poisson marks in (0,S) during that interval.

Indeed, particles move only to the right downward and do not overtake.
If the final first positive particle has not moved, it must already
have been the first positive initially, hence S=R. A mark in
(0,S) introduces a particle there if none is already there.
Such a particle cannot leave to the left or cross stationary S,
a contradiction. Conversely, without a mark in (0,S), no
negative particle can enter (0,S) and, if S does not move, it
remains the first positive particle at height zero.

Conditional on S=r, the gaps to its right are independent unit
exponentials. Whether S moves is determined by these gaps and marks
to the right of r. The boundary-output fact gives probability e^{-y}
that it does not move. The forbidden marks to its left are
conditionally independent and have probability e^{-ry} of being
absent. Since S has exponential density e^{-r}, this proves the joint
survival identity

```math
P(R\in dr,\tau>y)= e^{-r}e^{-(1+r)y}\,dr
```

for r>0 and y≥0. Integrating over $`r`$ makes the survivor tend to zero as $`y\to\infty`$,
so $`\tau`$ is almost surely finite. The original process almost surely
has no two marks with the same horizontal coordinate. Since the stabilized
first point is $`(R,Y)`$ and the jump mark is $`(R,\tau)`$, this implies
$`\tau=Y`$. The conditional law and marginal survivor follow.

## 3. Convergence of the expectation without a tail assumption

Put $`f_n=\mathbb{E} L_n`$. The exact insertion argument in the square-root
order proof gives $`\mathbb{E} R_n=(n+1)(f_{n+1}-f_n)`$. The sequence $`f_n`$
is concave. For a fixed list of n+1 distinct values, denote the
LIS length on an interval [a,b] of positions by $`l[a,b]`$.
The planar path inequality

```math
l[1,n+1]+l[2,n]\le l[1,n]+l[2,n+1]
```

follows by exchanging tails at an intersection of optimal up-right
paths for the first two intervals. For example, draw the paths
piecewise linearly between bottom endpoints at horizontal coordinates
1/2 and 3/2 and top endpoints at n+3/2 and n+1/2. Their horizontal
order reverses, so an intersection exists. The exchanged paths
cover the other two intervals and retain all counted points with
multiplicity. Values can be drawn rescaled to (0,1).
This is the standard range-LIS Monge inequality (see
[the semilocal comparison method of Tiskin](https://arxiv.org/abs/0707.3619)
and the [range weighted LIS paper](https://arxiv.org/abs/2610.20983),
which explicitly discusses the planar exchange). Its averaging also answers
the offline concavity question in
[Arlotto–Nguyen–Steele, Remark 10](https://arxiv.org/abs/1408.6750),
as a consequence of that known deterministic inequality, not a separately
credited novel result. Averaging over a uniform permutation gives
$`f_{n+1}+f_{n-1}\le 2f_n`$.

The classical $`f_n\sim 2\sqrt{n}`$ and this concavity imply
$`\sqrt n(f_{n+1}-f_n)\to1`$ by bracketing the local increment
between the forward and backward secants of lengths
$`\lfloor\epsilon n\rfloor`$ and then taking $`\epsilon\downarrow0`$.
Thus $`\mathbb{E} R_n/\sqrt{n}\to 1`$, which equals the mean of the limiting
exponential R. For $`X_n=R_n/\sqrt n`$, convergence in law and of the means give, for
each fixed $`K>0`$,

```math
\mathbb E[(X_n-K)_+]=\mathbb E X_n-\mathbb E[\min(X_n,K)]
\longrightarrow \mathbb E[(R-K)_+] .
```

Moreover $`X_n\mathbf1_{X_n>2K}\le2(X_n-K)_+`$, so taking $`K\to\infty`$
and dealing with finitely many initial $`n`$ proves uniform integrability.
By inversion the largest
possible first value has the same distribution as $`R_n`$; since
$`M_n`$ is bounded by that value pointwise, $`M_n/\sqrt{n}`$ is uniformly
integrable too. It follows that its mean tends to $`\mathbb{E} Y`$, the stated
Euler–Gompertz integral.

## Scope, checks, prior work

The Hammersley/Busemann limit and stationary gap laws are prior
results. The main work here is locating the extremal first point by
two directional thresholds in the fixed-size rank coupling, using
the tagged jump and empty rectangle to identify its law, and
passing to means by exact insertion and interval concavity.
The statistic is not the usual LIS length. The exact-title,
source-identifier, public attempt and exact-law searches did not
find a matching prior result. The public registry records a [handback](https://lefttosolve.com/a/RiederIU) and a [subsequent decomposition](https://lefttosolve.com/a/davidNbreslauer?event=reduced), not a full answer. Wave 12's linear-tail work is on a different statistic.
No priority certification is claimed.

## Prior work and what is new

Ingredients taken from the literature (verification campaign, 2026-12):
- [Cator–Pimentel, *Busemann functions and equilibrium measures in last passage percolation models*, PTRF 2012, arXiv:0901.2450](https://arxiv.org/abs/0901.2450):
  Theorem 2.2 (for fixed direction, a.s. unique semi-infinite geodesics, convergence of
  finite geodesics along *every* endpoint sequence with that direction, coalescence),
  (3.2) (finite differences equal Busemann increments eventually), Proposition 3.2 and
  (3.4) (the horizontal Busemann measures evolve as the Hammersley process, with the
  future driven only by marks on one side), Proposition 3.1(3) and Corollaries 5.4–5.5
  (in the classical model, horizontal and vertical increments in direction $`5\pi/4`$ are
  rate-one Poisson; $`\gamma=2`$). Used after reflection through the origin.
- [Seppäläinen, arXiv:math/9909011](https://arxiv.org/abs/math/9909011), §2–3: the
  stick process (Hammersley's process seen from a tagged particle) and its i.i.d.
  exponential invariant laws. Not needed once the repair in §2 is used.
- Hammersley's interacting particle process and $`\mathbb E L_n\sim2\sqrt n`$:
  Aldous–Diaconis (1995), Logan–Shepp and Vershik–Kerov (1977).
- The Burke-type property of the stationary process: Cator–Groeneboom (2005),
  [arXiv:math/0506590](https://arxiv.org/abs/math/0506590), Theorem 3.1 (a box version);
  the form used here is derived in §2 from Cator–Pimentel.
- The interval inequality $`l[1,n+1]+l[2,n]\le l[1,n]+l[2,n+1]`$ is the standard
  (unit-)Monge property of semi-local LIS scores (Tiskin, arXiv:0707.3619); it
  answers the concavity question of Arlotto–Nguyen–Steele, Remark 10
  (arXiv:1408.6750), which we checked states that concavity of $`n\mapsto\mathbb E L_n`$
  was not known to them.

What this writeup adds: the identification of the extremal first point of an LIS with a
single Poisson point $`(R,Y)`$ in the Busemann picture, the exact joint law
$`P(R\in dr,Y>y)=e^{-r}e^{-(1+r)y}dr`$ via the tagged particle and the empty rectangle,
the insertion identity $`\mathbb E R_n=(n+1)(\mathbb E L_{n+1}-\mathbb E L_n)`$, and the
uniform-integrability argument giving $`\mathbb E M_n/\sqrt n\to e\,E_1(1)`$. Searches in
December 2026 (arXiv full-text and listing queries on the statistic, MO 510614 and its
answers, the public registry) found no earlier statement of this limit law.

Zenodo record (added in the verification campaign, 11 December 2026): the same theorem for $`M_n`$ is stated in Z. He, *The minimum first label of a longest increasing subsequence*, Zenodo [10.5281/zenodo.25038350](https://doi.org/10.5281/zenodo.25038350) (record created 10 December 2026, after this collection's public release), Theorem 1: $`M_n/\sqrt n\to Y`$ in distribution with $`P(Y>s)=e^{-s}/(1+s)`$ and $`\mathbb E M_n\sim e\,E_1(1)\sqrt n`$. The record uses the same route (an exact-size Poisson coupling, Cator–Pimentel stabilization of the extremal first atom, first-change rate $`1+x`$ of the leftmost Hammersley particle) and also proves convergence of every positive moment, by a Plancherel-growth tail bound. Specific to this entry: the joint limit of $`(R_n,M_n)/\sqrt n`$, the limit $`\mathbb E R_n/\sqrt n\to1`$ from the insertion identity, and the uniform-integrability argument by interval concavity.

## Reproducibility

The proof is computer-free; every bundled computation is **SANITY-ONLY**.
- `checks/lis_first_value.py` (Python 3, standard library, about 1 s): exact
  enumeration for $`n\le8`$ (46,233 permutations) of the insertion identity, the
  deletion identity, the equality in law of the largest first position and the
  largest first value, and the interval inequality.
- `checks/lis_busemann_sim.cpp` (C++17, about 10 s): Monte Carlo of
  $`\mathbb E M_n/\sqrt n`$, $`\mathbb E R_n/\sqrt n`$, $`P(M_n>\sqrt n)`$ and
  $`P(M_n>\sqrt n,\,R_n>\sqrt n)`$ for $`n\le16384`$; compare with $`0.5963`$, $`1`$,
  $`e^{-1}/2=0.1839`$ and $`e^{-3}/2=0.0249`$. Finite-size bias is visible (a few percent
  at $`n=10^4`$).

Exact commands and expected output: [`checks/REPLAY.md`](checks/REPLAY.md).
