# Companion: two odd cyclic factors and the diamond-grid invariant

This supplements [the mixed-prime obstruction](hedetniemi-five.md). Here a more elementary invariant suffices. We study the **generator** version \(B_R(S,\epsilon)\) used by [Raanes](https://arxiv.org/abs/2608.07818), not graphs testing every nonidentity group element. In the latter convention the topology and bounds are different.

Let \(p,q\) be odd primes, and take odd \(m,n>pq\). Let \(J,K\) be scalar primitive rotations of orders \(p,q\) on the complex unit spheres \(S^m,S^n\). Then for all sufficiently small positive radii the chromatic number of
\[
  B_J(S^m,\epsilon)\times B_K(S^n,\epsilon)
\]
is **at least five**. For distinct \(p,q\ge5\) it is exactly five.

## 1. Pure axes cannot lie in the same component

For any odd \(p,q\ge3\), let
\[
 H=\operatorname{Hom}(C_p\times C_q,K_4).
\]
Here \(C_r\) is the cycle on \(\mathbb Z/r\), and the product is categorical. Its vertices \((i,j)\) are joined to \((i\pm1,j\pm1)\) with independent signs. As before, \(P\in H\) assigns probability vectors \(P_{ij}\) on four colors with disjoint supports at adjacent vertices. The two cyclic groups act by independent shifts. We prove that **no path component contains both a point independent of \(i\) and a point independent of \(j\)**.

Use the diamond grid of the plane with vertices
\[
 (x,y)\in\mathbb Z^2,\qquad x\equiv y\pmod2,
\]
edges of displacements \((\pm1,\pm1)\), faces the unit diamonds around the remaining integer points. Work modulo periods \((2p,0),(0,2q)\). Mark a vertex by
\[
 (-1)^x(P_{x\bmod p,\,y\bmod q}-b),\qquad b=(1,1,1,1)/4.
\]
Extend affinely over diamonds split along the horizontal diagonal. This extension never vanishes, and the same holds for any choice of convex interpolation on each diamond. Indeed the vertices of either sign have combined support disjoint from that of the other sign, and both supports are nonempty. For a convex combination, write \(U,V\) for the corresponding nonnegative weighted sums of the two signs' probability vectors before signing or centering, with masses \(u,v\) and \(u+v=1\). Vanishing would require \(U-V=(u-v)b\). If \(u>v\), a coordinate in the negative vertices' combined support is impossible; likewise for \(v>u\). If \(u=v\), disjointness rules out \(U=V\).

Normalize the extension in the unit sphere \(S^2\) of the sum-zero space. This gives continuously in \(P\) a map \(F_P\) satisfying
\[
 F_P(x+p,y+q)=-F_P(x,y).
\]
Splitting along the other diagonal instead gives an equivariantly homotopic map by convex interpolation before normalization. If \(P\) depends only on \(x\), split along the **vertical** diagonal; then the raw extension and its normalization depend only on \(x\), by piecewise linear interpolation between consecutive integer \(x\)-slices. Likewise a \(y\)-only point gives a \(y\)-only map by horizontal splitting (the signs agree on the grid). Any continuous \(x\)-only map satisfying the displayed identity is equivariantly homotopic to the equator \(e^{\pi i x/p}\). Indeed its first half-period is a path between antipodes, the endpoints may be moved in antipodal pairs, and paths with like endpoints are homotopic relative to endpoints by simple connectivity of \(S^2\). The analogous statement holds in \(y\).

These two equators are **not** equivariantly homotopic. In coordinates \(u=x/p,\ v=y/q-u\) of period 2, the involution is \(u\mapsto u+1\), and the two maps are \(e^{\pi i u}\), \(e^{\pi i(u+v)}\). If a homotopy existed, fill the \(v\)-loops by disks continuously for \(0\le u\le1\) and for the homotopy parameter in \([0,1]\), starting from constant disks for the first map. This is possible by homotopy extension for \(D^2,S^1\), without imposing equivariance on the fillings. At each homotopy time compare the disk at \(u=1\) with the antipode of the disk at \(u=0\). Their boundaries agree, so gluing them defines a sphere map of constant degree parity. Initially it is even. At the second equator, choose instead the northern hemisphere fillings, rotated through \(\pi u\) about the polar axis. These give odd parity, since the comparison glues a northern and a southern cap. Changing this family of fillings cannot change the comparison parity: the difference between two families is a glued sphere degree of constant parity in \(u\), so changes at 0 and 1 cancel modulo 2. This contradiction proves the assertion.

## 2. Product bounds

A proper four-coloring induces a continuous equivariant map from \(S^m\times S^n\) to \(H\), just as in §1 of the mixed companion, here using all images \((J^i x,K^j y)\). Every one of the four diagonal moves is an edge at the sphere level, also after sufficiently small perturbations. The source is connected, so the image lies in a single component, necessarily invariant under both shifts. That component lacks fixed points for at least one of the two cyclic groups by §1. Since the orders are prime, the action of that group on the component is free. Moreover \(\dim H\le pq\): consecutive support sizes sum to at most four, so summing over edges of this regular graph gives total support size at most \(2pq\); subtract one per vertex. Restricting to the corresponding sphere factor contradicts Dold's theorem.

For distinct odd primes the Sylow homotopy proof of the mixed companion, §4, works for \(G=C_p\times C_q\) acting on \(S^3\) by the two coordinate rotations through \(\pi(1-1/p)\) and \(\pi(1-1/q)\), respectively. Thus the product of the given spheres maps equivariantly to \(S^3\). Under simultaneous moves with independent signs, the dot product of a unit vector with its image is at most \(-\min(\cos(\pi/p),\cos(\pi/q))\). This is strictly below \(-2/3\) when both primes are at least five.

The five-color rule by a largest coordinate in the sum-zero subspace of \(\mathbb R^5\) separates any such pair, by the following sharper margin. If unit vectors \(x,y\) have a common maximizing coordinate, with maxima \(a,b\), then
\[
 x\cdot y\ge-5ab
 \quad\text{by summing }(a-x_i)(b-y_i)\ge0,
 \qquad
 2+2x\cdot y=|x+y|^2\ge\tfrac54(a+b)^2\ge5ab
\]
by Cauchy on the other four coordinates. Hence \(x\cdot y\ge-2/3\). Uniform continuity now gives the five-color upper bound for small graph radii. The same calculation also lowers the mixed companion's sufficient prime threshold \(11\) to \(5\). \(\square\)
