# Cubical g-nonnegativity for spheres in a cube

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r474.md). This is not peer review or formal verification.

Proposed proof, pending external review.

**Theorem.** Let $X$ be any $d$-dimensional cubical subcomplex of a standard cube, combinatorially, and an $\mathbb F_2$-homology sphere. Then its long cubical $h$-vector $c$ satisfies
$$
 c_0\le c_1\le\cdots\le c_{\lfloor(d+1)/2\rfloor},
 \qquad c_i=c_{d+1-i}.
$$
This includes every cubical topological sphere embeddable as a subcomplex of a cube, and in particular every convex cubical polytope with such a boundary. The homology-sphere assumption includes the sphere conditions on links: the simplicial vertex links are $\mathbb F_2$-homology $(d-1)$-spheres.

This proves the indicated cases of [Stanley, Problem 8(b), p. 10](https://math.mit.edu/~rstan/pubs/pubfiles/116.pdf#page=10) and [Adin, Question 2](https://fpsac-archive.github.io/FPSAC94/ARTICLES/01Adin.pdf#page=8). It does **not** prove the assertions for unrestricted Gorenstein* complexes or all cubical polytopes. The embedding assumption here is stronger than the existence of a facewise map in the accompanying nonnegativity result: coordinates of distinct edges at any vertex must be distinct. We use the characteristic-two simplicial Lefschetz theorem, not a conjectural extension to arbitrary characteristic. [Klee, Theorems 3.2 and 3.6 and Proposition 3.7](https://link.springer.com/content/pdf/10.1007/s00454-011-9329-9.pdf#page=6) already proves the first inequality for all cubical pseudomanifolds, the whole monotonicity range for cubical four-spheres, and the final inequality for odd-dimensional cubical polytopes. The argument below proves all inequalities simultaneously in the stated all-dimensional class. See also the [locally injective version](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/cubical-long-h/LOCAL.md) and [sharp cones](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/cubical-long-h/CONES.md).

Use the notation
$$
 s(t)=\sum_{j=0}^d f_j(2t)^j(1-t)^{d-j},\qquad
 (1+t)c(t)=2^d+t s(t)+2^d t^{d+2}.                             \tag{1}
$$
The last term uses $\widetilde\chi(X)=(-1)^d$. Counting faces with a marked vertex gives Hetyei's identity $s(t)=\sum_v h_{\Delta_v}(t)$ for the simplicial vertex links $\Delta_v$. Thus $s$ is palindromic by simplicial Dehn–Sommerville, giving symmetry of $c$ (also Adin's cubical Dehn–Sommerville theorem).

## 1. The link-ring differential

Work over a field $k$ of characteristic two. Write $X\subseteq[0,1]^m$, $S=k[x_1,\ldots,x_m]$. Index vertices of each link by the corresponding coordinate directions. A set $I\subseteq[m]$ is a face of $\Delta_v$ when the coordinate cube through $v$ varying precisely in $I$ belongs to $X$. Use the Stanley–Reisner ring $R_v=k[\Delta_v]$ as a graded $S$-module; absent variables act by zero.

On the graded module $C=\bigoplus_v R_v$ define a degree-one differential $\delta=\sum_i \delta_i$. On monomials the rule is
$$
 \delta_i [v,x^\alpha]
   =[v,x_i x^\alpha]+[v^{(i)},x_i x^\alpha],                  \tag{2}
$$
where $v^{(i)}$ toggles coordinate $i$ and both terms are taken to be zero if $\operatorname{supp}(\alpha)\cup\{i\}$ is not a face at $v$. Otherwise the two terms exist because they use the same cube. This is $S$-linear: multiplying by another variable before or after (2) requires exactly the same enlarged cube. For $i\ne j$, both orders of applying $\delta_i,\delta_j$ give zero if the enlarged cube is absent and otherwise give the sum over its four indicated vertices, so they commute. Also $\delta_i^2=0$ in characteristic two. Hence $\delta^2=0$.

**Lemma.** The cohomology in ordinary polynomial degrees of $(C,\delta)$ is $H^*(X;k)$.

Filter by support size, taking supports of size at least $p$ as the $p$-th decreasing filtration space. With fixed support cube $F$ of dimension $p$, the support-preserving differential on the associated graded is the tensor differential of $p$ copies of the complex
$$
 k^2\xrightarrow{1+\tau} k^2\xrightarrow{1+\tau} k^2
 \xrightarrow{1+\tau}\cdots
$$
starting in degree one, where $\tau$ switches the two coordinates. Indeed the exponents in the varying directions are all positive, and the $2^p$ vertices of $F$ index the corresponding tensor basis. For $p=0$ use one copy of $k$ in degree zero per vertex. The one-coordinate complex has only degree-one cohomology, the constant line. Thus each $p$-face contributes a single class in degree $p$, represented by the squarefree monomial in its directions summed over its vertices. The part increasing support carries this representative to the sum of the analogous representatives for all codimension-one cofaces, each once. This is exactly the cellular coboundary in characteristic two. The bounded support filtration now has no possible higher differentials, since on its first page the only terms have polynomial degree equal to support size. This proves the lemma.

## 2. Artinian reduction and ranks

The case $d=0$ is immediate from (1); for $d=1$ only the first inequality is needed, proved below. Assume $d\ge2$. Take
$$
 k=\mathbb F_2(a_{ji}:1\le j\le d,\ 1\le i\le m),\qquad
 \theta_j=\sum_i a_{ji}x_i,
$$
with mutually algebraically independent coefficients. At each vertex these restrict to a generic linear system of parameters, because the edge coordinates at that vertex are distinct. The link face rings are Cohen–Macaulay by the simplicial homology-sphere condition, so these are regular sequences. Put $C_j=C/(\theta_1,\ldots,\theta_j)C$. Multiplication by $\theta_j$ commutes with the differential and gives a short exact sequence of complexes
$$
 0\to C_{j-1}[-1]\xrightarrow{\ \theta_j\ }C_{j-1}\to C_j\to0,
$$
where the term in degree $i$ of the shift is the old degree $i-1$ (no sign issue in characteristic two).

The lemma gives cohomology of dimension one in degrees $0,d$ and zero otherwise before reduction. At each step, if the old cohomology is supported in these two degrees, every induced multiplication map from old degree $i-1$ to old degree $i$ is zero since $d\ge2$. Hence the long exact sequence doubles each old cohomology dimension without introducing new degrees. In particular, in $\overline C=C_d$ the cohomology has dimension $2^d$ at both ends and zero in between.

The Hilbert series of $\overline C$ is $s(t)$ by the link-ring formula for simplicial $h$-vectors. It follows that
$$
 \dim\operatorname{im}(\delta:\overline C^{\,i-1}\to\overline C^{\,i})=c_i
 \qquad (1\le i\le d).                                            \tag{3}
$$
Indeed the first rank is $s_0-2^d=c_1$, and each subsequent rank is obtained by subtracting the previous rank from the corresponding $s_i=c_i+c_{i+1}$.

## 3. The inequalities

We use the characteristic-two Lefschetz theorem for generic Artinian reductions of simplicial homology spheres, due to Papadakis–Petrotou and subsequent work. In the exact form needed here see [Karu–Larson–Stapledon, Theorem 1.4 and the deduction on p. 3](https://arxiv.org/pdf/2412.04561#page=2), at $p=2$, or [Karu–Xiao, Theorem 1.2](https://arxiv.org/pdf/2204.07758#page=2). For a simplicial homology $(d-1)$-sphere the generic Artinian reduction is already Gorenstein and multiplication by the sum of the variables is injective in degree $i<d/2$. Each link sees exactly its own generic coefficient array in the corresponding subfield of $k$. Extending to $k$ preserves injectivity, and unused variables act by zero. Consequently **one** form $\ell=\sum_{i=1}^m x_i$ acts injectively on $\overline C^i$ for $i<d/2$. No separate choices of Lefschetz forms at adjacent vertices are being identified.

Since $\ell$ commutes with $\delta$, it injects the image in (3) into the next image for $1\le i<d/2$. This proves $c_i\le c_{i+1}$ for the required $i\ge1$.

Finally $c_1\ge c_0$ is equivalent to $f_0\ge2^{d+1}$. In fact any nonzero reduced $d$-cycle over $\mathbb F_2$ in a standard cube uses at least $2^{d+1}$ vertices. For $d=0$ this is the zero-augmentation condition. For $d>0$ choose a direction varying on some cube of the cycle. Keep the cubes varying in that direction and project off this coordinate. The resulting $(d-1)$-chain is nonzero since distinct selected cubes project distinctly. For $d\ge2$ its boundary vanishes by the original cycle equations on faces varying in that direction. For $d=1$ its augmentation vanishes by summing the boundary equations over all vertices on one side of the direction. Every vertex used by the projected cycle gives both lifts among the original vertices. The induction follows, without any connectedness assumption on the coordinate slices. This completes the proof.
