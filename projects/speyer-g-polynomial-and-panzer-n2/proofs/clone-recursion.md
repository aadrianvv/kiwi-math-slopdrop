# A positive Speyer recursion for interchangeable blocks

The recursion is an exact identity in every rank and degree. It reduces both the whole sign problem and the antepenultimate sign problem to clone-free matroids; it does not solve either problem there.

Let $`T`$ be a block of $`m\ge2`$ elements of $`M`$ such that **every permutation of $`T`$ fixing the complement is a matroid automorphism**. This includes any set of pairwise clones in the standard sense. Write $`O=E-T`$, $`r=r(M)`$, $`a=r_M(T)`$, $`d=r-r_M(O)`$. The possible numbers of block points in a basis run from $`d`$ to $`a`$. For $`d\le j\le a`$, let $`D_j`$ be the matroid on $`O`$ obtained by contracting any $`j`$ points of $`T`$ and deleting the remaining block points. For $`j<a`$, let $`L_j`$ be the analogous minor retaining **one** further block point $`w`$. These matroids are well-defined up to the canonical relabeling of $`w`$; they have rank $`r-j`$, and $`L_j-w=D_j,\ L_j/w=D_{j+1}`$. If $`d<a`$, then

```math
g_M(t)=\sum_{j=d}^{a-1}g_{L_j}(t)\frac{g_{U_{j+1,m+1}}(t)}{t}
+\sum_{j=d+1}^{a-1}g_{D_j}(t)g_{U_{j,m}}(t). \qquad (1)
```

If $`d=a`$, then $`M=D_a\oplus U_{a,m}`$ and use direct-sum multiplicativity instead. This includes degenerate loop/coloop cases with the usual conventions.

## Proof by slicing, valid without representability

Subdivide the base polytope by the parallel planes $`x(T)=d+1,\ldots,a-1`$. Every old edge changes $`x(T)`$ by at most one, so these integer cuts introduce no new vertices. More formally a slab vertex is either an old vertex or on an old edge meeting one of its two boundary hyperplanes; no old edge crosses either integer strictly between its endpoint values. Thus its vertices are exactly old bases with $`j`$ or $`j+1`$ points of $`T`$. The basis exchange graph connects bases attaining the minimum and maximum, so each intermediate integer is attained.

For the slab $`j\le x(T)\le j+1`$, take the 2-sum of $`L_j`$ with $`U_{j+1,m+1}`$ on $`T+w`$, along $`w`$. The shared point is neither a loop ($`j<a`$) nor a coloop ($`j\ge d`$), in either factor. If the uniform basis takes $`w`$, the 2-sum basis selects any $`j`$ points from $`T`$ and a basis of $`D_j`$ outside; if the uniform basis omits $`w`$, it selects any $`j+1`$ points of $`T`$ and a basis of $`D_{j+1}`$ outside. By block symmetry these are precisely the old bases of that slab. The interior interface $`x(T)=j`$ is $`D_j\oplus U_{j,m}`$ by the same basis characterization. Internal interfaces and full slabs are the only interior cells: every proper face of an interface lies on the ambient boundary since the hyperplane cuts the relative interior. Apply covaluativity and the [Fink–Speyer 2-sum and direct-sum rules](https://arxiv.org/abs/1004.2403) to obtain (1). When $`d=a`$, $`r(T)+r(O)=r(M)`$ gives the indicated direct sum. All $`g_{U_{j+1,m+1}}/t`$ are ordinary nonnegative polynomials, by the [uniform formula](https://doi.org/10.1112/jlms.12984).

For an independent pair of interchangeable elements $`p,q`$ with spanning complement this specializes to the simple identity

```math
g_M=g_{M-q}+g_{M/p}+t\,g_{(M/p)-q}. \qquad (2)
```

Parallel and series pairs give their familiar invariance as the endpoint cases. The new ingredient of (2) is the independent, coindependent clone pair.

## Consequences for minimal counterexamples and small clonal quotients

* **Full conjecture.** A smallest-ground-set counterexample to coefficientwise nonnegativity has no two interchangeable points. All nonuniform, nontrivial inputs $`D_j,L_j`$ in (1) have strictly fewer elements than $`M`$, and the other factors are known nonnegative. This directly reduces the problem to clone-free matroids, not only to simple/cosimple ones.
* **Fixed distance from the smaller-degree bound.** For a matroid $`N`$ write $`u(N)=\min(r(N),c(N))`$. In an interface the factor ranks and coranks add exactly to those of $`M`$; in a 2-sum the totals of both bounds are reduced by one, as is the exponent after dividing by $`t`$. Hence if a summand contributes to degree $`u(M)-k`$, its coefficient from the smaller $`D_j`$ or $`L_j`$ is at most $`k`$ below that matroid's own $`u`$. Explicitly the other factor contributes at most its own smaller-degree bound, and the sum of those two bounds (minus any division by $`t`$) is at most $`u(M)`$. In particular, assuming the established top and [the general nominal penultimate theorem](penultimate.md), a smallest counterexample to the **antepenultimate** must also be clone-free. This does not assume signs in lower coefficients.
* **Many elements, few classes.** Let $`s`$ be the number of clonal classes of $`M`$, including singleton classes. Process the original classes one at a time: (1) retains at most one point of the chosen class, and arbitrary permutations in any other class still act after the deletions and contractions because they fixed all processed elements. Thus every coefficient is a nonnegative linear combination of coefficients of minors on at most $`s`$ elements. If $`s\le7`$, all coefficients of these minors are covered by published rank/corank at most three, so the entire polynomial is nonnegative, with no bound on rank, corank, or total number of elements of $`M`$. In fact the [rank-or-corank-five theorem](low-rank.md) gives the same conclusion for $`s\le11`$, since a matroid on at most 11 elements has rank or corank at most five.
