> **ID:** `Wave 55.7` · **Category:** Partial Theorem
> **Field:** Discrete geometry and tilings · **Source Year:** 2026
> **Target / Source:** [MathOverflow 516372](https://mathoverflow.net/q/516372)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/rectangle-coding-replay.py`](checks/rectangle-coding-replay.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-55-7.md)
> **Independent overlapping work.** This result was also obtained independently by Zixuan He ([Zenodo 10.5281/zenodo.24768075](https://doi.org/10.5281/zenodo.24768075)) as part of a large-scale rapid publication campaign preceding the public release of this collection. The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication.

---

# 55.07 · Periodic mixtures for every rectangular rotation coding

**Scope.** This completely answers the explicitly requested rectangle-coding subquestion in [Duda's update to MathOverflow 516372](https://mathoverflow.net/questions/516372), a partial result toward [P10 of his paper](https://zenodo.org/records/23685391). It does not settle whether all extreme binary plaquette marginals are periodic.

**Theorem.** For all real $`\alpha,\beta`$, give $`u,v`$ independent uniform phases in $`\mathbb R/\mathbb Z`$ and define $`x_{ij}=\mathbf1[\{u+\alpha i\}+\{v+\beta j\}<1]`$. The $`2\times2`$ marginal is a finite convex combination of marginals of doubly periodic binary configurations. This conclusion also holds for the orbit marginal from each deterministic choice of $`u,v`$ under rectangular averaging.

## Phase-averaged marginals: reduction to the diagonal

Encode the bits of a plaquette by weights $`1,2,4,8`$ in row-major order. Take the $`\alpha`$ increment horizontally. Denote the 16-vector by $`F(a,b)`$ on the chamber $`0\le a\le b\le1/2`$. Reflections, swapping axes, and reducing increments modulo one put arbitrary parameters in this chamber, applying coordinate permutations to tile statistics and periodic configurations.

The function $`F`$ is quadratic on this whole triangle. Split the phase square at $`u=1-a`$ and $`v=1-b`$ into four rectangles; their wrap indicators are $`\epsilon,\eta\in\{0,1\}`$. In each rectangle the tests are $`u+v<t`$ with thresholds

```math
1,\quad 1-a+\epsilon,\quad 1-b+\eta,\quad
1-a-b+\epsilon+\eta .
```

For rectangle lower corner $`(u_0,v_0)`$ and side lengths $`s_1,s_2`$, the area below threshold $`t`$ is

```math
\tfrac12\big[z_+^2-(z-s_1)_+^2-(z-s_2)_+^2+(z-s_1-s_2)_+^2\big],
\qquad z=t-u_0-v_0.
```

Sorting the thresholds together with the four corner sums fixes all signs on this chamber. The union of these breakpoints in the no-wrap case is $`0,1-a-b,1-b,1-a,1,2-a-b`$ in order; in the two-wrap case it is $`1,2-a-b,2-b,2-a,2,3-a-b`$; in either one-wrap case it is $`1-b,1-a,1,2-a-b,2-b,2-a`$. Consecutive differences of the area formula therefore give quadratic probabilities, also on the boundary by continuity.

Use triangle vertices $`v_0=(0,0)`$, $`v_1=(0,1/2)`$ and $`v_2=(1/2,1/2)`$, with barycentric coordinates $`\lambda_i`$. Write $`F_i=F(v_i)`$ and $`B_{ij}=2F((v_i+v_j)/2)-(F_i+F_j)/2`$. The quadratic identity is

```math
F(a,b)=\sum_i\lambda_i^2 F_i+2\sum_{i<j}\lambda_i\lambda_j B_{ij}.
```

The diagonal edge $`[v_0,v_2]`$ accounts for all terms indexed by 0 and 2, multiplied by $`(\lambda_0+\lambda_2)^2`$. Terms involving vertex 1 have periodic representations:
- $`F_1=B_{01}`$ gives weight $`1/4`$ on $`0,3,12,15`$: mix alternating full and empty rows with weight $`1/2`$, and the two constant configurations with $`1/4`$ each.
- $`B_{12}`$ has weight $`1/8`$ on $`1,3,4,7,12,13`$ and $`1/4`$ on $`10`$. It is the torus with rows 1110 and 1000.
All evaluations follow by the rectangle area formula; the listed periodic representations are also verified by cyclic window counts. Thus only the diagonal remains.

## Diagonal parameters

Write $`F(a)=F(a,a)`$, $`s=a(1-2a)`$, and $`z=a^2/2`$. The area formula gives

```math
\begin{array}{c|c}
\text{tile indices}&\text{frequency of each}\\ \hline
0,15 & (1-2a)^2/2\\
10,12 & s\\
1,7 & s+z\\
2,4,8,11,13,14 & z
\end{array}
```

with all other entries zero. Use these periodic mixtures:
1. $`C=F_0`$: mix the two constant configurations equally.
2. $`D`$: the array with rows 0011, 0110, 1100, 1001. It gives weight $`1/4`$ on $`1,7,8,14`$.
3. $`R_L`$ for integer $`L\ge2`$: on an $`L`$ by $`L+1`$ torus, set $`x_{ij}=\mathbf1[i+j<L]`$ for $`0\le i<L`$, $`0\le j\le L`$. Average its marginal under transposition and the operation of simultaneously complementing bits and rotating the array by 180 degrees. Put $`M_L=L(L+1)`$. The resulting marginal has probability $`(L-1)/M_L`$ on each of $`1,7,10,12`$, and $`1/(2M_L)`$ on each of $`2,4,11,13`$. It has equal remaining mass on $`0,15`$ and no other mass. For verification, the nonwrapped interior windows supply $`L-1`$ copies each of tiles 1 and 7 (the two adjacent diagonals of starting sites); the other interior tiles are constant. The right wrapped column, including the doubly wrapped corner, supplies $`L`$ copies of tile 10. The bottom wrapped row without that corner supplies $`L-2`$ copies of tile 12 and one each of 4 and 13. Symmetrizing gives the stated distribution.
4. $`F_2`$: mix with equal weights the $`2\times2`$ torus with a single 1 and its complement. It has weight $`1/8`$ on each of the eight one-bit and three-bit patterns.

For $`0<a\le1/3`$, choose probabilities $`\pi_L`$ on the two integers bracketing $`m=1/a-1`$ (one if integral), so $`\sum_L\pi_LL=m`$. Give $`R_L`$ weights $`a^2\pi_L M_L`$ and give $`D`$ weight $`2a^2`$. The $`R_L`$ contribution to each of $`10,12`$ is $`a^2(m-1)=s`$, and to each of $`2,4,11,13`$ is $`a^2/2`$. All other nonconstant entries match by the contribution of $`D`$. Total assigned weight is $`1-a+(2+\mathrm{Var}_{\pi}(L))a^2\le1`$ because $`\mathrm{Var}_{\pi}(L)\le1/4`$ and $`a\le1/3`$. Assign the rest to $`C`$. The case $`a=0`$ is just $`C`$.

For $`1/3\le a\le1/2`$, use $`R_2`$ with weight $`6s`$, $`D`$ with weight $`2s`$, and $`F_2`$ with weight $`4(a^2-s)`$. All weights are nonnegative and total $`4a(1-a)\le1`$, so again assign the remainder to $`C`$. Each entry matches the table. This proves the diagonal assertion and hence the whole phase-averaged theorem.

## Fixed phases and rational increments

If both increments are irrational, each coordinate phase orbit is equidistributed, and rectangular averaging gives product uniform phases (the coding boundaries have zero area). If both are rational, the original configuration is doubly periodic.

If exactly one is rational, say $`\alpha`$, average the two columns at $`u+i\alpha`$ over its finite orbit and average the other phase $`v`$ uniformly. For fixed $`\alpha`$, this marginal is a function of $`(u,\beta)`$ that is piecewise affine on finitely many rational polygons: within each rational interval where every $`\{u+i\alpha\}`$ has a fixed affine branch, the unshifted $`v`$ tests have endpoints 0 and $`1-\{u+i\alpha\}`$, and the shifted tests have endpoints translated by $`-\beta`$ modulo one. Ordering these finitely many affine endpoints leaves polyhedral cells; a pattern probability is a sum of lengths between consecutive endpoints. For a point on a branch boundary take the branch specified by the fractional-part convention, or treat the rational boundary line itself as a cell. On the closure of a cell the affine formula is a convex interpolation of its vertex values.

Every such limiting vertex value is a mixture of periodic marginals. Its $`\beta`$ coordinate $`\beta_0`$ is rational. Replacing $`\beta`$ by $`\beta_0`$ along an approaching sequence changes each probability by at most $`4|\beta-\beta_0|`$ locally, because the two shifted indicators can change only near their endpoints in $`v`$. With the two rational increments fixed, all the marginals are mixtures of periodic arrays on one fixed finite torus (with sides the denominators), and that finite convex hull is closed. Hence the vertex limits, and their interpolations, belong to the convex hull of periodic marginals. The case with $`\beta`$ rational and $`\alpha`$ irrational is symmetric.

## Prior work and what is new

- **Source.** J. Duda, MathOverflow 516372 (posted 25 Oct 2026); the update of 28 Oct 2026 reports exact periodic mixtures in every tested case (seven types at $`\alpha=\beta=(\sqrt5-1)/4`$) and asks for a proof for all $`\alpha,\beta`$. The coding $`x_{ij}=\mathbf1[\{u+\alpha i\}+\{v+\beta j\}<1]`$ was suggested in the comments by V. Salo (25 Oct 2026), whose later comment (28 Oct) gives a heuristic "deform the diagonals" reason why such codings should not be extreme; it is not a proof. No earlier proof was found.
- **Same theorem in parallel work.** Z. He, *Exact periodic mixtures for two-by-two marginals of rectangular torus rotations*, Zenodo [10.5281/zenodo.24768075](https://doi.org/10.5281/zenodo.24768075) (created 3 Dec 2026, 09:30 UTC), Theorem 1, proves the phase-averaged statement for all real $`\alpha,\beta`$ by the same route (the four-rectangle area formula, a quadratic expansion on the closed chamber in barycentric coordinates, reduction to the diagonal, staircase rectangle tori averaged over transposition and half-turn with complementation, and a diagonal stripe of period four). Only there: a lower bound $`L^2\ge(4-7t)/(3t)`$ on the period area needed on the diagonal (Theorem 2). Only here: the fixed-phase statement (orbit marginals of each deterministic $`u,v`$ under rectangular averaging, including the case of exactly one rational increment). Duda's preprint, version 19 (Zenodo [10.5281/zenodo.25019585](https://doi.org/10.5281/zenodo.25019585), created 9 Dec 2026, 17:34 UTC), Remark "hard rules and rectangle codings", also states the phase-averaged result (a mixture of at most eight periodic types, attributed to an explicit staircase interpolation in its supplement); version 18 (14 Nov 2026) does not contain it.
- **What this writeup adds.** A complete proof of the requested rectangle-coding clause, with the fixed-phase extension. The main question of MO 516372 (are all extreme points of the $`2\times2`$ marginal body periodic) is not addressed.

## Reproducibility

`python3 checks/rectangle-coding-replay.py` (standard library only; about 2 s) prints `Passed 3275 exact chamber decompositions and 29 directly enumerated rectangle tori.` It computes the phase-averaged law exactly (rational arithmetic, the area formula above) at every point $`a=i/(2n)\le b=j/(2n)`$, $`n\le25`$, of the chamber, checks it equals the stated periodic mixture, and enumerates the window counts of the $`L\times(L+1)`$ staircase tori for $`L=2,\dots,30`$. The coefficient vectors $`F_i,B_{ij}`$ and the periodic representations of $`F_1,B_{12},D,F_2`$ are stated, not derived, in the text; the script is where they are checked, so that part of the computation is theorem-critical. The diagonal weights and the fixed-phase argument are analytic.
