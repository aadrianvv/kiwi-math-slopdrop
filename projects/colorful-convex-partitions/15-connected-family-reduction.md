# A connected family of weighted fair diagrams

> **Verification campaign (2026-12):** VERIFIED (a connected family; nothing about repairability) — [report](../../review/reports/p1e.md)

**Theorem.** Fix an eight-group input in three dimensions in affine general position, with stocks A = 8(k−2), B = 6, C = D = 5, where k≥3. There is a compact connected family of limiting regular diagrams, with fractional allocations, meeting both ends of the weight interval [0,1]. Each member balances total and A masses and gives equal values in its eight cells of

```math
F_t=(m_B-1)_+-t(m_C-1)_+-(1-t)(m_D-1)_+.
```

The family is recorded **modulo relabeling by the binary-tree group**. If the input has no colorful partition, every member fails direct witness rounding; at the two ends respectively only C or only D can be overfull and at least one such overflow occurs. The theorem supplies a connected family and nothing about whether connectedness forces a geometric repair.

### Compact site space and nonzero Euler number

For n=2^h use a rooted full binary tree. At each internal node v at depth j take a direction u_v on the unit sphere S², and offset the two children from their parent by ±λ^j u_v, for a fixed 0<λ<1/3. At the first branch where two leaves differ, their site difference has leading norm 2λ^j and later terms have total norm at most 2λ^{j+1}/(1−λ). Thus all sites are distinct uniformly over the product X_h=(S²)^{n−1}. The iterated binary wreath group Γ_h acts by subtree swaps and negation of the direction at a swapped node. A nonidentity automorphism has a highest swapping node; there the direction changes to its antipode. The action is free. The quotient M_h is a closed manifold of dimension 2(n−1), and the ordered sites are an equivariant map before taking the quotient.

Write W_n for the reduced permutation representation on the n leaves. Its associated bundle on M_h splits into the root sign line λ_h and a child-sum bundle E_h; the two child summands are exchanged by the root swap. The projection M_h→RP² records the root line, and its fiber is M_{h−1}×M_{h−1}. The sign line is pulled back from the tautological line on RP². The top class of the sum of two copies of W_n is therefore

```math
w_1(\lambda _h)^2 w_{2(n-2)}(E_h\oplus E_h).
```

On the fiber the second factor is the product of the corresponding top classes of the two smaller trees. Its fiber integral mod 2 is 1 by induction; integrating the first factor on RP² also gives 1. The base h=1 is just the tautological calculation on RP². In particular for n=8 this is a rank-14 bundle with odd Euler number mod 2. This is the binary-tree (wreath product of spheres) argument for n=2^h recorded in [Karasev–Hubard–Aronov, §5.4, see also §6.3](https://arxiv.org/abs/1306.2741), specialized to d=3.

### Continuation lemma

Let E be a rank-D real bundle on a compact smooth closed D-manifold M, with odd Euler number mod 2. The zero set of any continuous family of sections parametrized by [0,1] has a connected component meeting both end slices.

Indeed, the total zero set Z is compact. If no component met both ends, it would split into disjoint compact sets Z_0,Z_1 containing the respective sets of endpoint zeros. To see the splitting, components equal quasicomponents in a compact Hausdorff space: for every point of the first end, take clopen neighborhoods whose intersection avoids the other end, take a finite intersection by compactness of the other end, then take a finite union for the first end. Choose disjoint open neighborhoods of Z_0,Z_1 in [0,1]×M, the first disjoint from the second end slice and the second disjoint from the first end slice. A sufficiently close smooth approximation, transverse to the zero section in the interior and at both ends, has all its zeros in those neighborhoods. The zeros in the first neighborhood form a compact one-dimensional manifold with an odd number of boundary points, because their endpoint count equals the Euler number mod 2 on the first slice. This is impossible.

### Application, recording, and passage to the limit

Smooth the input by small point-balls, and add positive background of mass tending to zero on a fixed compact convex support K to A. For each of the tree site parameters use the continuous site-indexed power diagram balancing total mass [Karasev–Hubard–Aronov, §2](https://arxiv.org/abs/1306.2741). The centered A balance and the centered F_t vector define a continuous section of the sum of two reduced bundles. At a zero the background belongs to A, so the exact minor mass is two in every cell. Apply the continuation lemma at each smoothing radius.

Record a point of the zero set by its parameter $`t`$, site parameter, **normalized intercept vector** $`b = (b_1,\ldots,b_8)`$ (normalized to $`\sum_j b_j = 0`$, uniformly bounded by the intercept inequality below), and fractional allocation of the balls. For rigor, record the site parameter, normalized intercept vector, and allocation **together in the diagonal $`\Gamma_3`$ quotient** of $`X_3 \times [-B,B]^8`$ times the allocation cube before taking the Hausdorff limit, so that the limiting family consists of actual power diagrams (not merely projected site/allocation records). The section lives on M_3, where ordered labels need not be continuous; the diagonal quotient makes the recording well-defined and continuous. Its target is compact metrizable. The image of each connecting component is nonempty compact and connected. Take a Hausdorff convergent subsequence of these compact sets. The limit is again nonempty compact and connected and meets both end slices.

A limit record is still a valid diagram and allocation. Indeed, the sites remain uniformly separated. Write cell scores as s_j·x+b_j with the site slopes s_j uniformly bounded; normalize the intercepts to sum zero. Each cell has positive total mass and hits K. For a point x in cell i and K, winning gives b_j−b_i≤(s_i−s_j)·x. This bounds all ordered intercept differences uniformly, so along a subsequence the scores also converge. Distinct limiting sites ensure pairwise bisectors are genuine hyperplanes. Any point whose limiting allocation to cell i is positive lies in its closed cell, and all limiting balance equations hold. Integral assignments on these eligible arcs have disjoint hulls by the general-position separator argument in the [common rounding proof](README.md#two-common-elementary-steps).

### Consequences for a hypothetical counterexample

At t=0 a common positive value would force B>1 in all eight cells, and a common negative value would force D>1 in all eight cells, both impossible. Hence B,D are not overfull. If C were also nowhere overfull, the full witness flow would round, so C is overfull somewhere on any counterexample. At t=1 exchange C,D. In the interior, [weighted Hall localization](09-weighted-Hall-localization.md) gives four C- and four D-dominant cells with overflows u,v and tu=(1−t)v. On a counterexample u=1/4 for t<1/4 and v=1/4 for t>3/4. At t=1/2 if both overflows are strict, at most three cells are cross-positive. These are restrictions on a counterexample's family, not a proof of a partition.

## Prior work and what is new

- **Not new.** The nonvanishing mod 2 of the top Stiefel–Whitney class of the (d−1)-fold sum of the reduced permutation bundle over the wreath product of spheres for n=2^h ([Karasev–Hubard–Aronov](https://arxiv.org/abs/1306.2741), §5.4, attributed there to earlier work; iterated convex equipartitions of this kind are also studied by Blagojević–Sadovek, [arXiv:2305.10711](https://arxiv.org/abs/2305.10711)); continuous equal-mass site-indexed power diagrams (KHA §2); the continuation lemma is the classical Leray–Schauder/Whyburn continuation argument (for a general formulation see the Pötzsche–Skiba reference in [PRIORITY.md](PRIORITY.md)); components equal quasicomponents in compact Hausdorff spaces.
- **New here.** The application to the weighted functional F_t on the eight-group saturated stock, the recording in the diagonal quotient that makes the limiting family consist of actual power diagrams, and the endpoint restrictions on a hypothetical counterexample. No earlier statement was found (see the report).
- **Reproducibility.** No computation is used.
