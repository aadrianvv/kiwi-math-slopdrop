> **ID:** `Wave 4.5` · **Category:** Result on Externally Posed Problem
> **Field:** Posets, set systems and topology · **Source Year:** 2015
> **Target / Source:** [Mirzakhani–Vondrák, Sperner's Colorings, Hypergraph Labeling Problems and Fair Division, SODA 2015, §8](https://theory.stanford.edu/~jvondrak/data/Sperner-SODA.pdf)
> **Verification Status:** ✅ Lean checks the ranked weighted and mesh lower bounds for geometric triangulations, plus the explicit lattice triangulation and matching growth order on the Section 6 grid. See [exact scope and replay](../../../formalization/WAVE4-5-SPERNER-SCOPE.md).
> **Scope & Prior-Work Credit:** Credits Calvo Pascual et al. (Aug 28, 2026, Thms. 1.1–1.2) for j=2 on their regular lattice triangulation. Retained scope: general j and arbitrary fine subdivisions / weighted mesh.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-4-5.md)

---

# A diameter bound for multicolored Sperner simplices

A proof draft of the asymptotic lower-bound conjecture (distinguishing the classical $`j=k`$ case and the $`j=k-1`$ Sperner-type deduction from the general lower-growth argument below; this is not an exact finite minimum for every profile) in the final section of Mirzakhani and Vondrák, [Sperner's Colorings, Hypergraph Labeling Problems and Fair Division](https://theory.stanford.edu/~jvondrak/data/Sperner-SODA.pdf) (SODA 2015). This does not claim the exact finite-q minimum asked alongside the conjecture. The proof uses all full-dimensional cells of a triangulation, not merely the already-studied simplex-lattice subhypergraph.

## Statement

**Source question.** Mirzakhani–Vondrák, SODA 2015, §8 "Conclusions and open questions" (verbatim): "How many cells must contain at least j colors? It is clear that these questions depend on the structure of the subdivision, and some assumption of regularity would be needed to obtain a general result. More specifically, we can ask these questions about the concrete subdivision defined in Section 6. • For a Sperner-admissible labeling of a “regular simplicial subdivision” (e.g., the one defined in Section 6), what is the minimum possible number of non-monochromatic cells? What is the minimum possible number of cells containing at least j colors? We conjecture that for constant j ≤ k and q → ∞, the number of cells containing at least j colors is Ω(q^{k−j}). (For j = k−1, this can be shown by an argument similar to the proof of Sperner’s Lemma.)"

Here $`\Delta_{k,q}=\{x\in\mathbb R^k_{\ge0}:\sum_i x_i=q\}`$ (dimension $`k-1`$), the Section 6 subdivision has vertex set $`V_{k,q}=\Delta_{k,q}\cap\mathbb Z^k`$, and a labeling $`\ell:V_{k,q}\to[k]`$ is Sperner-admissible if $`v_{\ell(v)}>0`$ for all $`v`$. By their Lemma 6.2 the subdivision has $`q^{k-1}`$ cells, all of volume $`q^{-(k-1)}\mathrm{vol}(\Delta_{k,q})`$, and any two points of one cell differ by at most $`2`$ in every coordinate.

**Setup and notation.** In the theorem below, a *triangulation* $`T`$ of a $`d`$-simplex $`\Delta`$ is a finite geometric simplicial complex whose union is $`\Delta`$; *cells* are its $`d`$-simplices; $`\mathrm{diam}`$ is Euclidean diameter, $`D=\mathrm{diam}(\Delta)`$; $`\mathrm{vol}_d`$ is $`d`$-dimensional volume and $`\mathrm{svol}`$ signed volume. "Sperner rule" is the condition above: the label of a vertex $`x`$ is a vertex of $`\Delta`$ with positive barycentric coordinate in $`x`$ (for $`\Delta_{k,q}`$, vertex $`qe_i`$ for label $`i`$, so this is Sperner-admissibility). A cell "uses $`j`$ labels" if its $`d+1`$ vertices carry exactly $`j`$ distinct labels.

## Theorem

Let Δ be a Euclidean simplex of dimension d≥1 and diameter D, triangulated by T. Label its triangulation vertices with the d+1 vertices of Δ according to the Sperner rule: a label must be a vertex of the smallest face of Δ containing the point. For 1≤j≤d+1, let T_j be the set of full-dimensional cells of T using at least j labels. Then

```math
\sum_{C\in T_j}\mathrm{diam}(C)^{d-j+1}
\ \ge\ \frac{d!\mathrm{vol}_d(\Delta)}{D^{j-1}}.
```

In particular, when each cell has diameter at most δ, their number satisfies

```math
|T_j|\ \ge\ \frac{d!\mathrm{vol}_d(\Delta)}{D^{j-1}\delta^{d-j+1}}.
```

## Proof

Map each triangulation vertex to its label vertex and extend affinely on each cell, obtaining a continuous piecewise-affine map f:Δ→Δ. The Sperner condition implies f(F)⊆F for every face F of Δ.

For t≥0 consider H_t(x)=x+t f(x) after choosing the origin at a vertex of Δ. The normalized map G_t=H_t/(1+t) sends each face into itself. The sum of the signed image volumes of the top-dimensional cells under any such G_t equals vol(Δ). Indeed orient all cells consistently; that sum is the integral of the oriented volume form pulled back by G_t. One may see the identity by degree (G_t is joined to the identity by a face-preserving homotopy) or use the elementary induction below. Rescaling back, for every t≥0,

```math
\sum_{C\in T}\mathrm{svol}(H_t(C))
=(1+t)^d\mathrm{vol}_d(\Delta).
```

For a consistently oriented cell C=[v_0,...,v_d], write X_i=v_i−v_0 and Y_i=f(v_i)−f(v_0). The signed image volume is 1/d! times the determinant with columns X_i+tY_i. This is a polynomial in t. Put r=j−1 and compare coefficients of t^r in the preceding volume identity. Each term in a cell's coefficient uses r columns from Y and d−r from X. If the cell uses fewer than j labels, the Y columns span dimension at most j−2, so every such term vanishes. For a cell with at least j labels, the absolute value of its coefficient is at most

```math
\frac{\binom{d}{r}}{d!}D^r\mathrm{diam}(C)^{d-r},
```

by Hadamard's inequality and the triangle inequality. The coefficient on the right of the volume identity is exactly binom(d,r) vol(Δ). Cancel the common factor to obtain the theorem. No determinant positivity on individual cells is needed.

Explicitly (verification campaign): the $`t^r`$ coefficient of $`\sum_C\mathrm{svol}(H_t(C))`$ is $`\frac1{d!}\sum_C\sum_{|S|=r}\det\bigl(Y_i\ (i\in S),\ X_i\ (i\notin S)\bigr)`$, where $`|Y_i|\le D`$ because $`f(v_i),f(v_0)`$ are vertices of $`\Delta`$, and $`|X_i|\le\mathrm{diam}(C)`$. Only cells in $`T_j`$ contribute, so
```math
\binom dr\mathrm{vol}_d(\Delta)\ \le\ \sum_{C\in T_j}\frac{1}{d!}\binom dr D^r\,\mathrm{diam}(C)^{d-r},\qquad r=j-1,
```
which is the theorem. The identity $`\sum_C\mathrm{svol}(G(C))=\mathrm{vol}_d(\Delta)`$ for $`G=G_t`$ uses only that $`G`$ is affine on each cell and maps every face of $`\Delta`$ into itself: $`G_t(x)=(x+tf(x))/(1+t)`$ is a convex combination of $`x`$ and $`f(x)`$, both in the smallest face containing $`x`$ (the carrier simplex of $`x`$ in $`T`$ lies in that face, so its vertices' labels are vertices of that face). The cases $`j=1`$ and $`j=d+1`$ are consistent with Hadamard's bound $`d!\,\mathrm{vol}(C)\le\mathrm{diam}(C)^d`$ and with Sperner's lemma ($`d!\,\mathrm{vol}(\Delta)\le D^d`$).

### Elementary signed-volume identity

For any consistently oriented positive-dimensional simplex, its signed volume is the sum of the signed volumes obtained by coning its oriented boundary facets to a fixed apex p, with the usual boundary signs. This is the determinant identity from expanding with p as origin, and holds for degenerate images as well. Choose p to be a vertex of Δ. Summing this formula over the images of all top cells under a face-preserving piecewise-affine map cancels all contributions of interior facets in pairs. Boundary facets lying in any original facet through p give zero cone volume, even after mapping. All the remaining boundary facets lie in the facet opposite p; for each, its signed cone volume is its signed (d−1)-volume times the fixed altitude divided by d, with consistent outward orientation. The restriction of the map to this opposite facet also preserves each of its faces. Induction therefore gives the same total as the original simplex. The zero-dimensional base is the signed count of one vertex. This proves the identity without any local injectivity or nondegeneracy assumption.

## Application and exact scope

The original grid simplex with k coordinates has dimension d=k−1. Normalize its coordinate sum q to 1. In a regular grid subdivision, the normalized maximal cell diameter is O_k(1/q), so the theorem gives Ω_{k,j}(q^(k−j)) top-dimensional cells with at least j colors. This proves the lower-bound conjecture simultaneously for all j and even for arbitrary triangulations satisfying the same diameter bound. Concretely, for the Section 6 subdivision, Lemma 6.2 of the source gives normalized cell diameter $`\delta\le2\sqrt k/q`$; with $`d=k-1`$, $`D=\sqrt2`$ and $`(k-1)!\,\mathrm{vol}_{k-1}(\Delta_{k,1})=\sqrt k`$ the theorem gives at least $`\sqrt k\,q^{k-j}/\bigl(2^{(j-1)/2}(2\sqrt k)^{k-j}\bigr)`$ cells with at least $`j`$ colors, for every $`q\ge1`$ and every Sperner-admissible labeling.

For usual regular grid triangulations where each normalized cell volume is bounded below by a positive constant times q^(-d), the exponent is also attainable. Give each vertex the least index of a positive barycentric coordinate. If a cell sees at least j labels, one of its labels is at least j; the corresponding vertex lies in the face where the first j−1 coordinates vanish. The whole cell is within O_k(1/q) of this fixed codimension-(j−1) face. That neighborhood in Δ has d-volume O_k(q^(-(j−1))). By the lower bound on cell volume, at most O_k(q^(d-j+1)) cells can lie there. Thus the optimal order is Θ(q^(k−j)) for such grid triangulations. This does not determine the exact count or the optimal leading constant.

The [Calvo Pascual et al. paper](https://doi.org/10.1371/journal.pone.0356507) proves the matching order for j=2 on its specified triangulation, and cites the broader multi-color question. I did not find the all-j determinant argument in the initial literature screen. No priority claim is made.

## Prior work and what is new

- **Question.** Mirzakhani–Vondrák, SODA 2015, §8 (quoted above); the case $`j=k`$ is Sperner's lemma, and the source itself notes that $`j=k-1`$ follows by a Sperner-type argument. The longer version (arXiv:1611.08339, "Other open questions") repeats the "how many cells must contain at least j colors?" question without the $`\Omega(q^{k-j})`$ conjecture.
- **j = 2.** Calvo, Merchán, Raboso, Rodrigo, Rodríguez, *On the minimum number of non-monochromatic simplices for Sperner labelings of a regular triangulation*, arXiv:2506.05581 (June 2025); PLOS ONE 21(8): e0356507 (28 Aug 2026), Theorem 1.1 ($`m_{k,q}\ge\binom{q+k-3}{k-2}`$) and Theorem 1.2 ($`m_{k,q}\le q^{k-1}-(q-1)^{k-1}`$) on the regular triangulation of $`\Delta_{k,q}`$. These give the order $`q^{k-2}`$ with explicit constants for $`j=2`$; the present theorem gives a weaker constant for $`j=2`$.
- **Ingredients.** The signed-volume (degree) identity for face-preserving piecewise-affine self-maps of a simplex is the classical degree proof of Sperner's lemma; Hadamard's inequality is standard. The first-choice labeling used for the upper bound is the one in the source (§2).
- **What this writeup adds.** The coefficient-extraction inequality $`\sum_{C\in T_j}\mathrm{diam}(C)^{d-j+1}\ge d!\,\mathrm{vol}(\Delta)/D^{j-1}`$ for arbitrary triangulations, hence the conjectured order $`\Omega(q^{k-j})`$ for every fixed $`j`$ (with explicit constant) for the Section 6 subdivision and for any triangulation of mesh $`O(1/q)`$, and the matching $`O(q^{k-j})`$ for equal-volume grid subdivisions. The exact minimum and the optimal constant (the "minimum possible number" in the source) remain open. Searches (arXiv abstract/full-text, citing literature of the source, web; December 2026) found no earlier proof for general $`j`$; this is a negative search result, not a priority certificate.

## Reproducibility

The proof uses no computation. Both bundled scripts are **SANITY-ONLY**: `checks/check_sperner_mixed.py` tests the signed-volume polynomial identity and the rank vanishing on the regular grid; `checks/check_irregular_triangulations.py` (added in the verification campaign) tests the identity, the vanishing and the theorem's inequality on random irregular triangulations (random stellar subdivisions, exact rationals), and tabulates the first-choice counts on the grid. Commands and expected output: [`checks/REPLAY.md`](checks/REPLAY.md).

## Lean ranked closure

[`wave4_5_ranked_closure`](../../../formalization/KiwiLean/Wave4_5Closure.lean)
packages the arbitrary-subdivision weighted diameter inequality with the actual
Section 6 grid’s explicit lower bound for every admissible labeling and the
first-positive-color upper bound. Thus it proves both the general ranked lower
bound and the matching grid order, without assuming a signed-facet certificate.

From `formalization/`, run `./replays/check-wave4-5-cold.sh`. The strict
nine-module cold replay passed with source hashes, warnings as errors,
`--error=hasSorry`, and 13 axiom reports using only `propext`, `Classical.choice`,
and `Quot.sound`. Exact finite-`q` minima and optimal constants remain outside
scope. See [the verification record](../../../formalization/WAVE4-5-SPERNER-SCOPE.md).
