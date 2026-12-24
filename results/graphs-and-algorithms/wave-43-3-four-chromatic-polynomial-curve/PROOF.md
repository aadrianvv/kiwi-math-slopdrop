> **ID:** `Wave 43.3` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2026
> **Target / Source:** [MathOverflow 511419](https://mathoverflow.net/q/511419)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/replay-polynomial-curve-fast.cpp`](checks/replay-polynomial-curve-fast.cpp), [`checks/replay-polynomial-curve-rational.py`](checks/replay-polynomial-curve-rational.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Answers the four-colour clause of MO 511419 (the five-colour clause is open). The polynomial (Peter Taylor, comment of 4 June 2026) and the reduction to a bounded interval (Paul Cusson, comment and answer of 20 and 23 May 2026) are in the MO thread; the 3-degeneracy certificate giving the upper bound 4 is the new part.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-43-3.md)

---

# A polynomial whose unit-distance graph has chromatic number four

**Exact scope.** [MathOverflow 511419](https://mathoverflow.net/questions/511419/are-there-real-polynomials-p-q-with-chi-gamma-p-4-chi-gamma-q-5) (18 May 2026) asks: for a real polynomial $`p`$ let $`\Gamma_p=\{(x,p(x)):x\in\mathbb R\}`$ with two points adjacent when their Euclidean distance is exactly 1 (the induced subgraph of the unit-distance graph of the plane); "Are there real polynomials $`p,q`$ with $`\chi(\Gamma_p)=4,\chi(\Gamma_q)=5`$?" This answers **the four-color existence clause**. The five-color existence clause remains open in this draft.

**Theorem.** For

```math
P(x)=72x^6-72x^4+19x^2,\qquad p(x)=\frac4{\sqrt{11}}P(x),
```

the unit-distance graph induced on $`\{(x,p(x)):x\in\mathbb R\}`$ has chromatic number exactly 4. In fact every finite induced subgraph is 3-degenerate.

## Lower bound (known interpolation)
Peter Taylor gave this polynomial in a comment on the question as an interpolation of the Moser spindle, without an upper bound. An explicit spindle consists of $`O=(0,0)`$, $`U_\pm=(\pm 1/2,\sqrt{11}/2)`$, and the reflection in $`x=0`$ of each of the two vertices

```math
V_e=\left(\frac{1-e\sqrt{11/3}}4,\frac{\sqrt{11}+e/\sqrt3}4\right),\quad e\in\{-1,1\}.
```

Direct substitution puts all seven on the curve. The unit edges from both $`O`$ and $`U_+`$ to each $`V_e`$, and the unit edge joining the $`V_e`$, force $`O`$ and $`U_+`$ the same color in any 3-coloring. Reflection forces the same for $`O,U_-`$, but $`U_+,U_-`$ are a unit apart. Thus three colors do not suffice.

## Upper bound: exact interval certificate for the continuum

A neighbor of any $`x>1`$ has $`y>0`$. Also $`y>9/10`$: on $`[0,9/10]`$ one has $`P(y)\le19(9/10)^2`$; on $`[1,\infty)`$, $`P(x)\ge19`$. Their vertical distance after rescaling thus exceeds 1. The derivative

```math
P'(t)=2t(19-144t^2+216t^4)
```

is strictly positive for $`t\ge9/10`$: the inner quadratic in $`t^2`$ is increasing there and positive at $`t=9/10`$. Consequently for fixed $`x>1`$, the squared distance to $`(y,p(y))`$ strictly decreases as $`y`$ increases to $`x`$ on this half-line, and strictly increases thereafter. Such a vertex has at most two neighbors; the same holds by reflection at $`x<-1`$.

The remaining interval $`[-1,1]`$ is covered by 1024 closed intervals of width $`1/512`$. We peel cells iteratively. For each still active $`x`$-cell $`I_i`$, and each active candidate $`y`$-cell $`I_j`$, discard that candidate if interval arithmetic certifies that zero is not in the range enclosure of

```math
F(x,y)=11(y-x)^2+16(P(y)-P(x))^2-11
```

on $`I_i\times I_j`$. As an acceleration, union ranges on the dyadic interval tree before descending to its leaves. Consecutive surviving $`y`$-cells are merged into closed intervals. For each merged interval $`Y`$, bound the number of roots with $`y\in Y`$ uniformly for $`x\in I_i`$:
- At most one if the interval enclosures exclude zero for $`F_y=22(y-x)+32(P(y)-P(x))P'(y)`$.
- At most two if they exclude zero for $`F_{yy}=22+32((P'(y))^2+(P(y)-P(x))P''(y))`$.
- Otherwise refuse to peel that $`x`$-cell this round.

These bounds are Rolle's theorem, and remain valid on closed endpoints. Enclose $`P`$ and $`P'`$ on short intervals by their values at the rational midpoint plus the interval remainder from the mean value theorem. Enclose the derivatives themselves by interval evaluation of the explicit polynomials. All discards are justified by enclosures; there is no sampling of points or assumption about the behavior between them.

If the resulting total bound is at most three, discard $`I_i`$ for the next round. A finite subgraph with minimum degree four would be confined to $`[-1,1]`$, and none of its vertices could be in any discarded cell, by induction. The exact rational [verifier](checks/replay-polynomial-curve-rational.py) certifies the entire active-cell sequence

```math
1024,\ 824,\ 796,\ 584,\ 358,\ 170,\ 90,\ 0.
```

Thus no finite subgraph has minimum degree four, giving finite 4-colorability by the greedy degeneracy ordering and full 4-colorability by the de Bruijn–Erdős compactness theorem. The ancillary [C++ replay](checks/replay-polynomial-curve-fast.cpp) uses outward-rounded intervals; the Python rational verifier needs no machine-rounding assumptions.

## Novelty and accounting

### Prior work and what is new

- **In the MO thread.** Peter Taylor's comment (4 June 2026) gives $`p_{\mathrm{Moser}}(x)=\frac4{\sqrt{11}}(72x^4-72x^2+19)x^2`$, the Lagrange interpolation of an embedded Moser spindle, so $`\chi(\Gamma_p)\ge4`$, and remarks that an upper bound "is not necessarily straightforward". Paul Cusson's comment (20 May 2026) and answer (23 May 2026) show that every vertex outside a compact set has degree 2 and that $`\chi(\Gamma_p)`$ equals the chromatic number of the part over a compact interval $`[a,b]`$; the tail argument above is an explicit instance of this reduction with $`[a,b]\subseteq[-1,1]`$. The lower bound and the Moser spindle (Moser and Moser, 1961) are not new.
- **What this writeup adds.** The upper bound: every finite subgraph of $`\Gamma_p`$ is 3-degenerate, certified by an exact rational interval computation, hence $`\chi(\Gamma_p)=4`$ (with de Bruijn–Erdős), and the remark that the upper bound persists for nearby polynomials of degree at most six. No earlier or parallel record of this upper bound was found (searches listed in the review report).

The linked question, comments, and answer already contained the explicit lower-bound polynomial and an observation about simplifying tails; neither contained the 4-colorability proof. Searches by title, exact identifier, Moser polynomial and certificate keywords, including indexed public proof repositories, surfaced related Hadwiger–Nelson work (e.g. Fischer's coloring of the Moser number field, not a coloring of this real curve), not the matching all-real upper bound. No claim is made about priority outside the sources checked.

## Reproducibility

The upper bound is **THEOREM-CRITICAL** computation: the peeling of the 1024 cells of $`[-1,1]`$ is the proof. The lower bound (seven points on the curve, eleven unit edges) is a hand computation.

- Exact verifier (the certificate): `python3 checks/replay-polynomial-curve-rational.py` (Python 3, standard library only, `fractions.Fraction`; about 2–4 s). Expected output, ending with exit status 0:
  ```
  1024 -> 824
  824 -> 796
  796 -> 584
  584 -> 358
  358 -> 170
  170 -> 90
  90 -> 0
  ```
  Every interval operation is exact rational arithmetic; the script asserts that each round removes at least one cell and stops when no cell is active.
- Ancillary floating-point replay with outward rounding: `g++ -O2 -std=c++17 -o fast checks/replay-polynomial-curve-fast.cpp && ./fast 1024` reproduces the same sequence; `./fast` with no argument uses 2048 cells and prints `2048 -> 1642 -> 1584 -> 1162 -> 698 -> 322 -> 164 -> 0` (one round per line), exit 0, under 0.1 s.

## Stability of the upper bound

The same certificate shows that 3-degeneracy holds for every polynomial of degree at most six in a sufficiently small coefficient neighborhood of $`p`$. There are finitely many interval decisions used in the verification, and all exclusions of zero are strict. The interval evaluation operations are continuous in the coefficients if $`F`$ is written as $`11((y-x)^2+(f(y)-f(x))^2-1)`$ with the fixed normalization $`f=4P_{\mathrm{variable}}/\sqrt{11}`$. All successful exclusion and derivative tests therefore persist on some neighborhood. Iterate the same deletion schedule, regardless of any additional tests that might now succeed. The outside argument also persists: on each tail the signed derivative divided by $`|x|^5`$ has strictly positive infimum for $`|x|\ge9/10`$, and perturbing a degree-$`\le6`$ coefficient vector changes this normalized derivative uniformly by at most a constant times the perturbation. Compactness preserves the strict vertical gap between $`f(\pm1)`$ and the maximum on $`[-9/10,9/10]`$. This asserts stable **upper** 4-colorability only, not stability of the exact spindle unit edges.
