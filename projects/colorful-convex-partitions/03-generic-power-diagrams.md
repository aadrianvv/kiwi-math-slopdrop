# Generic regular strengthening of the prime-group theorem

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p1a.md)

In a sufficiently generic point configuration, the prime-group colorful partition can be chosen to come from **a single power diagram**, not just to have pairwise disjoint hulls. The same upgrade applies to any partial composite result whose proof has the two features isolated below (power-diagram smoothing along a subsequence, and integral flow over positively eligible arcs); whether a particular composite-count proof has them is checked in that proof's own file, not here. This does not resolve composite group counts in general, and the regularity conclusion uses stronger genericity than ordinary affine general position.

## Statement

Notation as in [the prime-group theorem](02-prime-groups.md): $`X\subset\mathbb R^d`$ is a colored set of $`kp`$ points in general position (every at most $`d+1`$ points affinely independent), $`p`$ prime, $`d\ge2`$, $`k\ge d`$, and the color stocks satisfy the feasibility (count) criterion $`\sum_i\min(c_i,p)\ge dp`$ of [HKV, Lemma 4](https://arxiv.org/abs/1602.02264); a group is *d-colorful* if it meets at least $`d`$ color classes.

A labelling $`\lambda:X\to\{1,\dots,p\}`$ is *strictly regular* if there are affine functions $`f_1,\dots,f_p`$ on $`\mathbb R^d`$ with $`f_{\lambda(x)}(x)>f_j(x)`$ for every $`x\in X`$ and every $`j\ne\lambda(x)`$; equivalently, every group lies in the interior of its own cell of one power diagram (slope $`2s_i`$ of $`f_i`$ is realised by site $`s_i`$ and the intercept by its power weight; a tiny perturbation of the coefficients makes the sites distinct). Strict regularity implies pairwise disjoint hulls.

For $`N=|X|`$, let $`M(X)`$ be the matrix with one row $`(e_i-e_j)\otimes(x,1)\in\mathbb R^{p(d+1)}`$ for every $`x\in X`$ and every ordered pair $`i\ne j`$ of labels; its entries are linear polynomials in the coordinates of $`X\in(\mathbb R^d)^N`$. Call $`X`$ *generic* if every square minor of $`M(X)`$ that is not identically zero as a polynomial in the coordinates is nonzero at $`X`$. Generic configurations form the complement of finitely many proper algebraic hypersurfaces, hence a dense open subset of $`(\mathbb R^d)^N`$; so do configurations that are both generic and in general position.

**Theorem.** If $`X`$ is in general position, generic, and feasible for $`p`$ groups ($`p`$ prime), then $`X`$ has a partition into $`p`$ d-colorful sets of size $`k`$ that is strictly regular (realised by one power diagram).

## Strict power assignments are locally constant at generic inputs

For a fixed labeling of the N input points into cells, strict regular realizability means existence of affine functions f_i such that f_i(x)>f_j(x) for every point x labeled i and each j≠i. Maximizing a collection of affine functions is a power diagram: a slope 2s_i is realized by site s_i, and the intercept is set by its freely chosen power weight. For a finite strict assignment a tiny perturbation of coefficients can make sites distinct if desired.

Write the inequalities as A(X)v>0, where the entries of A are linear polynomials in the point coordinates. By Gordan's alternative, infeasibility is equivalent to a nonzero nonnegative dependence among its row vectors. If such a dependence exists, choose one of minimal support. It is strictly positive on its support, and its space of dependencies is one-dimensional there: otherwise perturb among dependencies up to the first zero coefficient, reducing the support. Thus positivity of a minimal dependence is decided by signs of matrix minors, using a full-rank set of coordinates and the cofactor formula for the unique relation. The zero-row case is immediate. Therefore feasibility is determined by the signs of finitely many minors.

(In detail: $`A(X)`$ is the submatrix of $`M(X)`$ on the rows of the given labelling. The labelling is infeasible iff some set $`C`$ of rows is a circuit, i.e. $`\mathrm{rank}\,A_C=|C|-1`$ with every proper subset independent, whose unique-up-to-scale dependence has all coefficients of one sign. Whether $`C`$ is a circuit is decided by which minors of $`A_C`$ vanish, and the coefficient signs by Cramer's rule are signs of maximal minors of a full-rank $`(|C|-1)`$-column restriction. All of these are minors of $`M(X)`$.)

Take the complement of the zero loci of all minors, for all labelings, which are not identically zero in the coordinate space. This is a dense open set. At any such X the signs of all relevant minors, and therefore strict regular feasibility of each labeling, are constant in some neighborhood of X. (A minor that is identically zero vanishes at all configurations; every other minor is nonzero at a generic $`X`$ and keeps its sign nearby.)

## The power-diagram proof gives arbitrarily close strictly regular solutions

In every branch of the [prime-group proof](02-prime-groups.md), including the explicit smoothed treatment of the heavy branches, take the simultaneous balanced power diagrams of the smoothed unit point balls along a subsequence giving a limiting fractional allocation. Round by the witness/filler flow using only point-to-cell arcs having positive limiting fractions. Every arc used by the integral solution has positive fraction in the sufficiently late smoothed diagrams. For each point, independently choose a representative inside its small ball and the interior of its assigned power cell. Such a point exists since the overlap mass is positive and the polyhedral boundary has measure zero. The representatives arbitrarily closely approximate the original points, and the discrete labeled partition of these representatives is strictly realized by that diagram, with no change in colors, sizes, or witnesses.

At a generic original configuration, strict feasibility of that same labeling is locally constant. Thus it is strictly realizable at the original points as well. This upgrades the prime theorem to one power diagram on this dense open set. (The integral labelling is fixed along the subsequence, and the representatives lie within the ball radius $`\varepsilon_\nu\to0`$ of the original points, so for late $`\nu`$ they lie in the neighbourhood of $`X`$ on which feasibility of that labelling is constant.)

For recursive supercell results where both the first stage and each refinement are strictly regular, one can use lexicographic combination of scores: if f_i separates the first-stage cells, and g_ij strictly realizes the refinement within cell i, then M f_i+g_ij simultaneously realizes the whole labeling for sufficiently large M. All restrictions are finite and strict. A strict plane cut admits such a score representation as well. This is compatible with the new three-group example: its partition is globally regular but no feasible first plane cut exists.

## Prior work and what is new

Gordan's alternative and the description of strict linear feasibility by circuits/oriented matroids are classical; maxima of affine functions are power diagrams ([Aurenhammer–Hoffmann–Aronov 1998](https://doi.org/10.1007/PL00009187)). The existence part is the [prime-group theorem](02-prime-groups.md). What is added here is only the observation that the smoothed power diagrams of that proof yield strictly regular labellings of nearby representatives, together with local constancy of strict regularity on a generic set; no earlier statement of the regular strengthening was located (see the [report](../../review/reports/p1a.md)).

## Reproducibility

No computation is used.
