> **ID:** `Wave 41.1` · **Category:** Self-Posed Follow-Up
> **Field:** Permutations, words and enumeration · **Source Year:** —
> **Target / Source:** Self-posed
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Uniform label-dependent signed joint O(n^-2) expansion beyond ordinary Poisson convergence (OEIS A288208). Earlier finite checks mentioned in prose were previously run and not bundled.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-41-1.md)

---

# A joint signed Poisson approximation for fixed points and forbidden adjacencies

**Theorem.** Let G_n be a simple graph on the ordered labels 1,...,n, with maximum degree at most a fixed Δ and E=|E(G_n)| at least c n for a fixed c>0. Put P=∑_v binom(deg(v),2) and C=|E(G_n)∩E(P_n)|, where P_n has edges joining consecutive numerical labels. Then a uniformly random permutation with neither a fixed point nor a pair of adjacent values joined in G_n has probability

```math
\exp(-1-2E/n)\cdot \bigl[1 + (2E^2/n - 2E - 2P - C)/n^2 + O(n^{-2})\bigr].
```

The implicit constant can depend only on c and Δ. In particular with prohibited adjacent numerical differences at most d, a fixed positive integer, the probability is

```math
\exp(-1-2d)\cdot \bigl[1 - (d^2-d+1)/n + O(n^{-2})\bigr].
```

For d=1 this recovers the first correction for A288208. This is a technical follow-up, not a purported new solution to the recurrence request already addressed by OEIS.

## Mixed moments

Let X be the fixed-point count and Y count consecutive-in-the-permutation G_n edges. For r+s=m≤log n, expand M_(r,s)=E[binom(X,r)binom(Y,s)] over a selected r-subset S of fixed labels and an s-subset F of required G_n edges. The only feasible F are disjoint unions of paths, since the total graph of edges appearing consecutively in a linear permutation is itself a path. Contract each chosen nontrivial path component to an orientable block. If c' is their number, t=s−c'; let u count selected fixed labels in nontrivial blocks and v the nontrivial blocks they touch. Pin the starts of those v oriented blocks and the other r−u singleton blocks. An ordering of the unpinned objects admits at most one placement of all pinned objects; its start positions are in the original uncontracted sequence. There are thus at most 2^c'(n−s−r+u−v)! feasible permutations for a given F and S.

At most n^c' Δ^s binom(s−1,t)/c'! choices of paths are possible: order them, specify their positive edge lengths summing to s, then their start vertices and each bounded-degree step. Choose the v touched paths, select from their at most 2v+t vertices, and choose the other r−u fixed labels freely. Relative to (2E/n)^s/(r!s!) this gives an upper bound C_0^s times O((C_1 m³/n)^(t+v)/(t!v!)), since s!/c'!≤m^t and r!/(r−u)!≤m^(2v+t); c,Δ are fixed. Thus t+v≥2 contributes only O(C_2^s (1+m)^6/n²) in the relative expansion. The s=0 moment is exactly 1/r!.

* t=v=0. The number of s-matchings in G_n is
  E^s/s! · [1−s(s−1)/(2E)−P s(s−1)/E²+O((1+m)^C0/n²)].
  Start from binom(E,s) and subtract the included pairs of intersecting edges; two simultaneous such obstructions have either three edges and O(n) placements or four and O(n²), by bounded degree, giving the uniform error. Choose S disjoint from the 2s endpoints in binom(n−2s,r) ways, then place the s labeled oriented dominoes in the position path with S removed. The position matching count averaged over S is n^s/s! times [1−((3s²−s)/2+2rs)/n+O((1+m)^C0/n²)]. For the generic fixed set S (no adjacent labels and neither endpoint), the position graph has n−1−2r edges and n+O(r+1) intersecting edge pairs. Use the same two-term inclusion–exclusion count as for value matchings. The exceptional S have proportion O((1+r)^2/n) uniformly in F (S excludes only 2s labels), and their matching counts differ from the generic expression by only O((1+m)^C0 n^(s−1)/s!), because only O(r) edges get altered. The other positions are filled in (n−2s−r)! ways. Expanding yields relative first-order term s(s−1)/(2n)−2rs/n−s(s−1)/(2E)−P s(s−1)/E².
* t=1,v=0. There is one 2-edge path and s−2 disjoint edges away from it. Count the incident edge pair in P ways, then choose s−2 other edges (discard collisions, a relative O(m²/n) effect). Orient and place the c'=s−1 blocks avoiding fixed positions, then fill unpinned singletons. Relative first-order term P s(s−1)/(2E²).
* t=0,v=1,u=1. Choose one of the s dominoes and one of its two values to fix. Its adjacent position can be chosen in two directions, except for O((1+m)/n) of choices due to boundary or colliding prescribed fixed positions; bounded degree makes endpoint labels negligible in the choice of G-edge. Relative term +2rs/n.
* t=0,v=1,u=2. The pinned G-edge must also be an edge of the numerical path, because both values are fixed and adjacency is required. There are C choices for it; the ascending orientation is forced. Other labels and positions are free to first order, with the same bounded-degree and placement errors. Relative term s r(r−1) C/(2nE). This component is absent when C=0; the uniform error estimate is absolute, so C need not be linear.

Consequently
    M_(r,s) = (2E/n)^s/(r!s!) ·
              [1 + s(s−1)/2 · (1/n − 1/E − P/E²)
                 + s r(r−1) C/(2nE) + O(C_3^s(1+m)^C0/n²)].

## Signed moment summation

Use Bonferroni at consecutive cutoffs of order log n. The alternating tails and the single boundary term are o(n^−2) by the uniformly factorial denominators; the summed error is O(n^−2). In the signed exponential moment for s with formal mean −2E/n, s(s−1) contributes (−2E/n)^2, and r(r−1) contributes (−1)^2=1. The total relative correction is
    (2E²/n²)(1/n − 1/E − P/E²) − C/n²,
which is the stated expression.

For G_n the d-th power of the numerical path, E=dn−d(d+1)/2, P=d(2d−1)n+O(1) and C=n−1. Expanding the leading exponential gives the second formula.

## Stronger joint distribution statement

The same expansion is valid for the entire bivariate probability generating function, uniformly on every compact subset of C². With λ=2E/n, z,w complex, it reads

```math
\begin{aligned} \mathbb{E}[z^X w^Y] &= \exp\bigl(z-1 + \lambda(w-1)\bigr)\\ &\quad \cdot \left[1 + \frac{\lambda^2}{2}(w-1)^2\left(\frac{1}{n}-\frac{1}{E}-\frac{P}{E^2}\right) + \frac{\lambda C}{2nE}(w-1)(z-1)^2\right] + O(n^{-2}). \end{aligned}
```

In particular, extracting coefficients from the displayed approximation gives the joint distribution up to O(n^−2) total absolute error. In addition to the stated zero-count specialization, the first-order dependence term is sensitive to labeling through C, even though the marginal edge count law is not.

To justify complex summation rather than only the Bonferroni specialization, here is a uniform global envelope. For s≤n−1, grouping feasible F by c′ paths,
    E[binom(Y,s)] ≤ (eΔ)^s ∑_(c′) [ 2^c′/c′! · binom(s−1,c′−1) n^(−(s−c′)) ]
                 ≤ (3eΔ)^s/s!.
Indeed the probability of a given F is 2^c′/(n)_s, the start/step counting bound above applies, and (n)_s≥(n/e)^s by the geometric mean of the largest s factors among 1,...,n and n!≥(n/e)^n. For the second inequality use s!/c′!≤n^(s−c′) and the binomial theorem. For X, E[binom(X,r)]≤1/r!. Therefore every fixed exponential moment of X or Y is uniformly bounded in n, and Cauchy–Schwarz gives the same for X+Y. On a given compact set take U several fixed exponential factors larger than max(|z−1|,|w−1|). The absolute tail for r+s>floor(log n) is bounded by the supremum of (max/U)^(r+s) times E[(1+U)^(X+Y)], hence o(n^−2). Sum the previously proved first-order moments for r+s≤floor(log n), whose factorially bounded errors add to O(n^−2). This yields the uniform compact statement. For the joint absolute error, take both Cauchy circles of any fixed radius larger than one, bound each coefficient by O(n^−2) times the inverse-radius weight, and sum the two geometric series.

## Independent checks and priority boundary

For each of d=1,2,3, an exact subset DP builds the allowed permutations through n=18; the normalized first corrections follow the predicted constants −1, −3, −7 with the observed O(1/n) convergence in the rescaled quantity. A second script verifies the exact one-succession mixed-moment formula against every permutation of orders 4–9 and checks its first correction with exact rational arithmetic.

The two scripts described in the preceding paragraph are **not bundled** with this entry (see Reproducibility below).

[Claesson's Hertzsprung paper](https://www.numdam.org/item/ALCO_2022__5_6_1257_0/) gives the surrounding adjacency-pattern context; [Diaconis–Evans–Graham](https://statistics.berkeley.edu/tech-reports/822) relate unseparated pairs and fixed points, and the [recent refinement](https://www.aimsciences.org/article/doi/10.3934/fcnt.2026014?viewType=HTML) studies related successions. These references are not claimed to give the bounded-degree joint signed correction with its label-overlap term. [OEIS A288208](https://oeis.org/A288208) already contains exact recurrences at d=1, so this is not credit for answering an open recurrence request. Targeted searches found no identical signed joint expansion or exact first-order labeling term; priority is provisional. This is a self-posed technical theorem.

## Prior work and what is new

- **Leading order.** That the probability tends to $`e^{-1-2E/n}`$ is a Poisson limit of standard type. For Hamiltonian *cycles* avoiding a graph $`G`$ with $`q`$ edges and maximum degree $`o(n)`$, the analogous leading term $`e^{-2q/n}`$ is due to J. Sheehan and E. M. Wright, *The number of Hamiltonian circuits in large heavily edged graphs*, Glasgow Math. J. 18 (1977) 35–37. For $`G=P_n`$ the joint law of fixed points and adjacencies is studied exactly by Diaconis, Evans and Graham, *Unseparated pairs and fixed points in random permutations*, Adv. in Appl. Math. 61 (2014) (the linked technical report), and refined by Du and Ji (Frontiers in Combinatorics and Number Theory 2 (2026) 75–79, arXiv:2404.00607); these give exact identities, not the bounded-degree expansion.
- **The $`d=1`$ data.** OEIS A288208 (exact values to $`n=30`$ and recurrences) and the Mathematics Stack Exchange question linked there ($`a(n)/n!\to e^{-3}`$). The first correction $`-1/n`$ stated here is consistent with the A288208 b-file (see Reproducibility).
- **What this writeup adds.** The relative $`1/n`$ correction for an arbitrary labelled bounded-degree graph with $`E\ge cn`$, jointly with fixed points, including the label-dependent term $`-C/n^2`$ and the bivariate generating-function version. The verification campaign (2026-12) found no earlier statement of this correction; the method (mixed factorial moments with first-order cluster terms, alternating summation) is standard.

## Reproducibility

The proof uses no computation. The subset-DP and mixed-moment scripts mentioned above were not bundled (`computation_role: SANITY-ONLY`). The verification campaign made two independent checks (not bundled):

- $`d=1`$ ($`C=n-1`$): from the A288208 b-file, $`n\,(e^3a(n)/n!-1)=-1.198,-1.121,-1.086,-1.067,-1.055`$ at $`n=10,15,20,25,30`$, tending to the predicted $`-1`$.
- A graph with $`C=0`$: edges $`\{i,i+2\}`$, so $`E=n-2`$, $`P=n-4`$ and the predicted first correction relative to $`e^{-1-2E/n}`$ is $`-2/n`$. An exact bitmask DP for $`n\le20`$ gives $`n\,(p\,e^{1+2E/n}-1)=-1.589,-1.640,-1.680`$ at $`n=16,18,20`$; two-point extrapolation in $`1/n`$ gives $`-2.04`$ and $`-2.03`$.
