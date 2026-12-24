# The sharp dimensional order of Melzak’s inscribed right-cylinder problem

Let \(K\subset\mathbb R^n\) be a convex body. A right cylinder is \(D+[0,h]u\), where \(h>0\), \(u\) is a unit vector and \(D\) is a convex body in an affine hyperplane perpendicular to \(u\). Its base need not be a ball. Write \(c_n\) for the infimum over \(K\) of the supremum of \(|D+[0,h]u|_n/|K|_n\) over cylinders contained in \(K\).

**Theorem.** For \(n\ge2\), there is an explicitly specified \(n\)-simplex in which every right cylinder has relative volume at most \(C/\sqrt n\), with \(C\) absolute. Combined with the companion lower bound \(c_n\ge1/(16\sqrt n)\), this gives \(c_n\asymp n^{-1/2}\) for all \(n\ge2\). This determines the order, not the optimal numerical constant or a minimizing shape.

Historical source: [Melzak, *Problems connected with convexity* (1965), Problem (38), printed p. 572/PDF p. 8](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D8F67E2AFD2A9E1FF5474D2EA1D6DEDD/S0008439500054874a.pdf/problems_connected_with_convexity.pdf#page=8). The problem explicitly asks for a lower bound on the largest **right** cylinder, allowing arbitrary base shape. The present upper example is a same-problem companion to [the lower bound](melzak-inscribed-right-cylinder-square-root.md).

## 1. Exact directional optimization in a simplex

Work in the Euclidean space \(H=\mathbf1^\perp\subset\mathbb R^{n+1}\). Set \(M=n+1\), \(k=\sqrt{M(M+1)}\) and \(S=\operatorname{conv}\{k(e_j-\mathbf1/M):1\le j\le M\}\). Fix a positive definite self-adjoint map \(T:H\to H\) and put \(K=TS\). In the coordinate system of \(\mathbb R^M\) its barycentric map is
\[
\lambda(x)=\mathbf1/M+T^{-1}x/k.
\]
If \(u\in H\) is a unit vector, define \(b=T^{-1}u/k\) and \(a=\sum_j(-b_j)_+=\|T^{-1}u\|_1/(2k)>0\); the equality uses \(\sum_jb_j=0\).

The base of a right cylinder of height \(h\) in direction \(u\) lies in a slice perpendicular to \(u\) of \(L_h=K\cap(K-hu)\). Conversely any full \((n-1)\)-dimensional slice there is a valid base, since each of its endpoints in direction \(u\) lies in \(K\) and \(K\) is convex. In barycentric coordinates \(L_h\) is given by \(\lambda_j\ge h(-b_j)_+\) and \(\sum_j\lambda_j=1\). Thus for \(ha<1\) it is a translate of \((1-ha)K\), at \(ha=1\) it is a singleton, and for \(ha>1\) it is empty. In particular, defining
\[
Q_K(u)=\sup_{t\in\mathbb R}|K\cap\{x\cdot u=t\}|_{n-1},
\]
the exact directional supremum of relative cylinder volume is
\[
\frac{Q_K(u)}{|K|_n}\max_{0\le h\le 1/a}h(1-ha)^{n-1}
= \left(1-\frac1n\right)^{n-1}\frac{Q_K(u)}{n a|K|_n}.
\tag{1}
\]
The overlap factor acts on section area with exponent \(n-1\), while the normalization here is the volume of the original \(K\).

Let \(X\) be uniform in \(K\) and \(f_u\) the density of \(X\cdot u\). By disintegration \(f_u(t)=|K\cap\{x\cdot u=t\}|_{n-1}/|K|_n\) almost everywhere. Its essential supremum equals \(Q_K(u)/|K|_n\): Brunn–Minkowski gives the usual concavity of the \((n-1)\)st root of the section function, also with actual endpoint slices, so an endpoint slice cannot exceed the essential supremum. The marginal is log-concave.

For clarity, if a log-concave compactly supported probability density has essential supremum \(m\), a mode \(x_0\) can be chosen in its upper-semicontinuous version. On each side it either reaches \(m/e\) at a distance \(s\le e/m\), or its support ends within \(e/m\), by integrating the density along the portion above \(m/e\). In the first case concavity of the logarithm bounds the density beyond that level by \(m e^{-x/s}\) at distance \(x\) from \(x_0\); in the second case there is no tail beyond \(e/m\). Hence
\[
\operatorname{Var}(X\cdot u)
\le 2m\int_0^{e/m}x^2\,dx+2m\int_{e/m}^{\infty}x^2e^{-mx/e}\,dx
\le \frac{14e^3}{3m^2}.
\]
In particular with \(C_1=\sqrt{14e^3/3}\) we have \(Q_K(u)/|K|_n\le C_1/\sigma(u)\), where \(\sigma(u)^2=\operatorname{Var}(X\cdot u)\).

The regular simplex \(S\) above has covariance the identity on \(H\): its uniform barycentric vector is uniform on the probability simplex, whose diagonal and off-diagonal second moments are \(2/[M(M+1)]\) and \(1/[M(M+1)]\), respectively (elementary monomial integration on the simplex). Therefore \(\sigma(u)=\|Tu\|_2\). By (1) it suffices to make \(n a\|Tu\|_2\) uniformly of order at least \(\sqrt n\).

## 2. A single simplex controlling every axis

Take the real Fourier orthonormal basis \(z_1,\ldots,z_n\) of the mean-zero space \(H\) on \(\mathbb Z/M\mathbb Z\), in any fixed order. For \(1\le j<M/2\) include the pair
\[
\left(\sqrt{2/M}\cos(2\pi j\ell/M)\right)_\ell,\qquad
\left(\sqrt{2/M}\sin(2\pi j\ell/M)\right)_\ell;
\]
when \(M\) is even include also \(((-1)^\ell/\sqrt M)_\ell\). Orthogonality follows by summing the roots of unity, and \(\|z_j\|_\infty\le\sqrt{2/M}\) in every case. Set \(Tz_j=2^jz_j\). This \(T\), independent of the cylinder axis, specifies the example \(K=TS\).

For any unit \(u\), write \(u_j=\langle u,z_j\rangle\) and set \(A=\max_j2^{-j}|u_j|\), \(B=\max_j2^j|u_j|\). Both are positive. By duality with the flat basis and by the Euclidean norm, respectively,
\[
\|T^{-1}u\|_1\ge\sqrt{M/2}\,A,\qquad \|Tu\|_2\ge B.
\]
With \(L=\sqrt{B/A}\), the pointwise bound \(u_j^2\le AB\min\{(2^j/L)^2,(L/2^j)^2\}\) follows from both maxima. On either side of \(L\), the summands in braces are bounded by a geometric sequence of ratio \(1/4\), beginning at a number no greater than \(1\). Consequently \(1=\sum_j u_j^2\le(8/3)AB\), so
\[
n a\sigma(u)
=\frac{n\|T^{-1}u\|_1\|Tu\|_2}{2\sqrt{(n+1)(n+2)}}
\ge \frac{3n}{16\sqrt{2(n+2)}}.
\]
Now (1) gives the claim, for example with \(C=(32/3)C_1\), since \(n+2\le 2n\). The proof controls all directions, not only the coordinate axes of \(T\). The example is deliberately highly anisotropic; an arbitrary affine change does not preserve right cylinders.

## 3. Scope and comparison

This is an upper example for the general Euclidean problem, with no imposed aspect-ratio or symmetry condition. Upper bounds for circular cylinders, or for one prescribed orientation, do not imply it. The exact overlap computation is elementary; the use of a flat orthonormal basis and lacunary axis lengths ensures the same upper bound simultaneously in every direction. It is not an affine/oblique prism statement: rightness must be kept after distorting the simplex.

Focused primary-source searches for Melzak (38), the maximum-volume right cylinder with general base in arbitrary simplices, and the optimal dimensional order did not locate an upper example or an exact same-scope result. [Lutwak’s inscribed-cone minimax inequality](https://doi.org/10.1006/jmaa.1993.1205) and [Mustafaev’s 2024 treatment](https://doi.org/10.4153/S000843952300067X) involve origin-symmetric inscribed double cones and their polar circumscribed cylinders, not the present right-cylinder infimum/supremum. This comparison is not a claim that no prior source exists.