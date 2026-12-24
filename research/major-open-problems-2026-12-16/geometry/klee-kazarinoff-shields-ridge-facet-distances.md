# The Shields–Kazarinoff ridge-to-facet inequality (Klee K18(iii))

Research draft, 18 December 2026. Let \(S\) be a nondegenerate \(d\)-simplex, \(p\in S\), and \(D_j(p)\) the sum of Euclidean distances from \(p\) to its closed \(j\)-dimensional faces, as sets, rather than merely their affine spans.

**Theorem.** For every \(d\ge3\),
\[
 D_{d-2}(p)>\left(\frac d2+\frac2{d+1}\right)D_{d-1}(p).
\]
In particular \(D_1>2D_2\) for every tetrahedron. This confirms the conjecture of N. D. Kazarinoff and A. Shields presented as part (iii) of [Klee’s October 1960 collection, K18, printed p.50](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=54). We do not assert an optimal coefficient or answer K18(i) or (ii) here. The result also holds if all distances in both sums are instead taken to the affine spans of the faces, as discussed below. The computer-assisted [Kazarinoff vertex-to-facet draft, 2026](https://aixiv.online/abs/2611.03114) has a distinct left-hand side (and its section on points on edges still estimates the vertex-to-facet ratio). Focused searches found no direct earlier proof of this ridge-to-facet comparison.

## 1. The nearest-point normals balance

Translate \(p\) to zero, initially in the interior. Write the vertices as \(v_1,\ldots,v_m\), \(m=d+1\), the opposite facets as \(F_i\), and the distances to them as \(r_i>0\). Let \(r_i u_i\) be the unique closest point of the compact convex face \(F_i\) to zero, where \(u_i\) is unit. The projection inequality gives
\[
u_i\cdot v_j\ge r_i\quad (j\ne i).
\]
Indeed differentiate squared length along the segment from the closest point toward \(v_j\). Let \(\lambda_j>0\) be the barycentric coordinates of zero. The matrix \(M=(u_i\cdot v_j)\) has \(M\lambda=0\) and strictly positive off-diagonal entries. With \(A=M\operatorname{diag}(\lambda)\), a sufficiently small \(t>0\) makes \(I+tA\) strictly positive and row-stochastic. Its strictly positive stationary row vector \(w^\top\) satisfies \(w^\top A=0\) and hence \(w^\top M=0\). Existence follows, for example, by taking a limit of Cesàro averages of iterates of any probability row; strict positivity then follows from stationarity. Since the \(v_j\) linearly span \(\mathbb R^d\), this proves \(\sum_i w_i u_i=0\).

Put \(c_{ij}=\max(0,-u_i\cdot u_j)\). Squaring the balance and using \(2w_iw_j<\sum_\ell w_\ell^2\) for each pair gives
\[
\sum_\ell w_\ell^2=-2\sum_{i<j}w_iw_j(u_i\cdot u_j)
 \le 2\sum_{i<j}w_iw_jc_{ij}
 <\left(\sum_\ell w_\ell^2\right)\sum_{i<j}c_{ij}.
\]
The strict step is valid since the preceding inequality forces at least one \(c_{ij}>0\). Hence \(\sum_{i<j} c_{ij}>1\).

## 2. Pairwise metric estimate and layer-cake summation

Write \(s_{ij}=\operatorname{dist}(0,F_i\cap F_j)\). Every point \(x\) of that ridge obeys \(u_i\cdot x\ge r_i,\ u_j\cdot x\ge r_j\). In particular \(s_{ij}\ge\max(r_i,r_j)\). If \(u_i\cdot u_j=-c<0\), then \(c<1\), since the two positive requirements are feasible at a ridge point. Projection into the two-normal plane, followed by inversion of the \(2\times2\) Gram matrix, yields
\[
s_{ij}^2\ge\frac{r_i^2+r_j^2+2c r_i r_j}{1-c^2}.
\]
For \(R=\max(r_i,r_j)\) and \(t=\min(r_i,r_j)/R\) the numerator of the difference from \((1+2ct)^2R^2\), after multiplying by \((1-c^2)/R^2\), is exactly \([c-(1-2c^2)t]^2\). Consequently, in all cases,
\[
s_{ij}\ge\max(r_i,r_j)+2c_{ij}\min(r_i,r_j). \tag{1}
\]

Use layer cake on \(r_i\): for the level set \(A_t=\{i:r_i>t\}\), \(\sum r_i=\int|A_t|\,dt\). The contribution of the maxima in (1) at a level of size \(k\) is the number of unordered pairs hitting \(A_t\), namely \(k(m-(k+1)/2)\). If \(k\le m-1\), this is at least \(km/2\), at least \(k((m-1)/2+2/m)\) for \(m\ge4\). If \(k=m\), the contribution from maxima and minima is \(\binom m2+2\sum c_{ij}>\binom m2+2\), strictly larger than \(m((m-1)/2+2/m)\). There is a positive-length interval with \(k=m\) because every \(r_i>0\). Integration proves the claimed strict bound in the interior.

## 3. Boundary and affine-span conventions

On the boundary the number \(k_0\) of positive \(r_i\) is at most \(m-1\) and at least one. The baseline \(s_{ij}\ge\max(r_i,r_j)\) suffices for strictness when \(m>4\), since \(m/2>(m-1)/2+2/m\). It also suffices when \(m=4\) unless exactly three \(r_i\) are positive and equal. In that remaining case \(p\) is in the relative interior of the fourth facet. Equality would give \(s_{ij}=r_i=r_j\) for every pair among the three positive facets. As their nearest points are unique, they would all coincide at the vertex opposite the fourth facet. Call it \(z\). Every vertex \(v\) of the fourth facet belongs to at least one of those three facets, so their projection inequalities give \((p-z)\cdot(v-z)\le0\). Averaging over a convex representation of \(p\) in the fourth facet gives \(|p-z|^2\le0\), impossible.

For affine-span distances, take \(u_i\) instead to be the unit normal pointing from the interior point to the supporting hyperplane of \(F_i\). The inequalities \(u_i\cdot v_j\ge r_i\) used in §1 become equalities for \(j\ne i\); the rest of the proof for the interior is unchanged, because the ridge affine span lies in both corresponding hyperplanes. On the boundary the baseline remains valid; in the exceptional case of three equal positive distances, two distinct supporting hyperplanes cannot have a common closest point of that same positive length unless their normals pointing from \(p\) coincide. Distinct simplex facet hyperplanes are nonparallel, so the strict comparison follows.