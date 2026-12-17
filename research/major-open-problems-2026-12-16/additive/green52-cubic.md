# Bounded linear codimension for cubic four-colorings of cubelike graphs

Let $V$ be a finite-dimensional vector space over $\mathbb F_2$, and write
$$
 D(f)=\{s\in V:\ f(x+s)\ne f(x)\text{ for every }x\in V\}.
$$
For $f:V\to\mathbb F_2^2$ of coordinatewise Boolean degree at most three, there exists a linear subspace of codimension at most **63** disjoint from $D(f)$. Equivalently a cubelike graph admitting a four-coloring by such cubics has a linear coloring of bounded size. An immediate sumset consequence: for $A$ the graph of any such $f$ in $V\times\mathbb F_2^2$, $A+A$ contains a subspace of codimension at most 63. Apply the result to $(x,y)\mapsto f(x)+y$, whose complement of $D$ is exactly $A+A$. These graphs have additive complements of size four.

This is a restricted result toward [Ben Green's Problem 52](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=26), not a solution for general complement size four or even arbitrary four-colorings. [L. Eriksson, Theorem 1.4](https://airr.science/papers/ARR-2026-0RCV4Y668A971V69/versions/v1/) treats quadratic four-colorings with the stronger codimension two; his radical argument is recalled below. This is a dimension-free bound in the direction of his [Open Problem 8.2](https://airr.science/papers/ARR-2026-0RCV4Y668A971V69/versions/v1/ARR-2026-0RCV4Y668A971V69-v1.pdf#page=9), which asks for codimension two; no optimality claim is made for cubics.

## An alternating-form lemma

Let $\omega$ be an alternating trilinear form on $V$. Put $S=\{s:\operatorname{rank}\omega(s,\cdot,\cdot)\le2\}$. Then $S$ is covered by **three** linear subspaces on each of which $\omega$ vanishes identically.

If $s,t,u\in S$ have $\omega(s,t,u)=1$, put $B=\langle s,t,u\rangle$. Write $V=B\oplus U$ where $U$ is the common kernel of $\omega(s,t,-),\omega(t,u,-),\omega(u,s,-)$; they restrict to a basis of $B^*$. The radical of $\omega(s,\cdot,\cdot)$ is precisely the common kernel of $\omega(s,t,-),\omega(s,u,-)$, by the rank bound. In particular it contains $U$. The same holds for $t,u$, hence all mixed terms of $\omega$ across this direct sum vanish.

Iterate on the complement, each time using its own rank-at-most-two locus. We obtain orthogonal three-blocks $B_i$ carrying the nonzero volume form and a remainder $U_0$ where the span $W$ of the low-rank directions is isotropic for the remainder. Contraction ranks add across the blocks. Therefore any original $s\in S$ has projection into $W$ on the remainder and a nonzero projection onto at most one $B_i$. Cover each $B_i$ by three planes (the planes through one fixed line); take the direct sums of corresponding planes over the blocks, each enlarged by $W$. These three spaces have the claimed properties.

## Degree reductions

Write $\Delta_s h(x)=h(x+s)+h(x)$. For any quadratic Boolean function $q$, the absolute bias $|\mathbb E(-1)^q|$ equals zero or $2^{-r/2}$ for rank $r$ of its alternating polar. Indeed the squared bias is the mean over $s$ of $\mathbb E_x(-1)^{\Delta_s q(x)}$; only the radical contributes, with a sign character there. For a cubic Boolean function $h$, $\omega_h(s,t,u)=\Delta_s\Delta_t\Delta_u h$ is alternating trilinear, and restricting to any linear space isotropic for it makes $h$ quadratic there. These facts follow also by expanding squarefree monomials.

For $s\in D(f)$, the three nonzero scalar combinations $h$ of the two coordinates satisfy
$$
 \sum_{h}\mathbb E_x(-1)^{\Delta_s h(x)}=-1
$$
by character orthogonality (index the combinations by coefficient vectors even if functions coincide). Some bias is at most $-1/3$, so the polar rank of this quadratic derivative is at most two. Apply the lemma to each of the three $\omega_h$. We obtain nine spaces covering all such $s$, on each of which one chosen combination $h$ becomes quadratic.

Fix one such space and restrict the coloring to it, taking coordinates $(h,g)$ by an invertible linear change. Any originally bad shift in this space remains bad after restriction. If $\Delta_s h=1$ identically, a single linear functional can exclude these shifts: on the radical of the polar of $h$, $s\mapsto h(s)+h(0)$ is linear, so extend it arbitrarily. Otherwise the bias of $\Delta_s h$ is 0 or 1. One of the remaining two biases is at most $-1/2$, and both remaining derivatives have the same polar, $\omega_g(s,\cdot,\cdot)$. Its rank is at most two. Three further spaces thus cover the remaining shifts, on each of which **both** coordinates are now quadratic.

For completeness, in the quadratic case write $R_1,R_2,R_3$ for the polar radicals of $h,g,h+g$. On each, the corresponding normalized function $\lambda_i(s)=h_i(s)+h_i(0)$ is linear. There exist linear $\ell_1,\ell_2$ with $\ell_1|_{R_1}=\lambda_1$, $\ell_2|_{R_2}=\lambda_2$, $(\ell_1+\ell_2)|_{R_3}=\lambda_3$. Indeed define a functional on $R_1\times0,0\times R_2$ and the diagonal of $R_3$ by these prescriptions. Any relation among the three reduces to a common element of $R_1\cap R_2\cap R_3$, where compatibility is immediate. Extend to the whole square and split into its two coordinates. Since all three derivatives are affine, a negative bias forces one of them to be identically one. Hence $\ell_1,\ell_2$ exclude every bad shift there.

Extend each functional obtained on the nested spaces arbitrarily to $V$ and intersect their kernels. At most $9(1+3\cdot2)=63$ functionals are used, and every bad shift was excluded in one branch. $\square$
