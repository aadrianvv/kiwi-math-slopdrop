# Sharp codimension loss for subgaussian convex projections

## Statement and priority

For a convex body \(L\), write
\[
 b(L)=\sup_{\ell\ne0,\ p\ge2}\frac{\|\ell(U_L)-\mathbb E\ell(U_L)\|_p}
                  {\sqrt p\,\operatorname{sd}(\ell(U_L))},
\]
where \(U_L\) denotes normalized Lebesgue measure in its affine hull. Here \(\ell\) ranges over nonconstant linear directions on that hull. This is equivalent up to absolute factors to the usual centered \(\psi_2/L_2\) constant (and hence to the \(L_1\) denominator convention by the one-dimensional convex-volume estimate below, or its usual reverse Hölder form). For all integers \(m\ge1,\ k\ge0\), put
\[
 D(m,k)=\sup_{L,E:\ \dim L=m+k,\ \dim E=m}\frac{b(P_E L)}{b(L)}
\]
with \(L\) full-dimensional and \(P_E\) orthogonal projection. Then
\[
 \boxed{D(m,k)\asymp \min\{\sqrt m,k+1\}.}
\tag{1}
\]
All constants are absolute. The upper bound needs no symmetry. The lower witnesses are centrally symmetric, with \(b(L)\le C\) uniformly and \(b(P_E L)\ge c\min\{\sqrt m,k+1\}\). Thus bounded codimension preserves uniform subgaussianity, with sharp linear dependence up to the intrinsic dimensional limit. In particular codimension \(k\) produces the largest possible order \(\sqrt m\) when \(m\) is of order \(k^2\).

This is a sharp quantitative refinement of the third clause in Grigoris Paouris's [AIM Algorithmic Convex Geometry Problem 7, p. 2](https://aimath.org/WWN/convexgeometry/convexgeometry.pdf#page=2), not the first negative answer. Alper Ferudun, [Subgaussian Convex Bodies Need Not Have Subgaussian Projections](https://eulersolve.org/papers/aim-convex-geometry-0026/paper.pdf?v=bf93f0c5c5ae), 18 October 2026, already answers that clause negatively: his Theorem 1 conditions a Euclidean ball in ambient dimension \(64m^2\) to produce a projection proportional to the cross-polytope, and his Theorem 3 lifts any symmetric body in sufficiently large dimension. Neither is a codimension upper bound or attains the maximal-order loss with codimension of order \(\sqrt m\). The one-coordinate law of the projected cone used below is the same elementary beta calculation as in his §4 (and the older cross-polytope moments he credits). The new witness is the lift and its joint moment control. A targeted search did not find the joint sharp estimate (1). We do not address the zonoid or general characterization clauses. Geometric projection with uniform volume is different from pushing forward the original uniform measure, which preserves its directional bound trivially.

## 1. Upper bound: a cap midpoint and a high-fiber set

Suppose \(k\ge1\). Let \(B=P_E L\), write \(\nu\) for uniform probability on \(B\) and \(\mu=(P_E)_\# U_L\). Define \(q(x)=|L\cap(x+E^\perp)|_k^{1/k}\). Brunn–Minkowski for the fibers makes \(q\) nonnegative concave, strictly positive on \(\operatorname{int} B\). Fubini gives exactly
\[
 d\mu=\frac{q^k}{\int q^k\,d\nu}\,d\nu .
\tag{2}
\]
The superlevel-volume function of \(q\) is log-concave by Brunn–Minkowski in \(E\). For a positive random variable \(W\) with log-concave survival and \(\mathbb P(W>0)=1\), one has \(\|W\|_{2p}\le C_0\|W\|_p\) for \(p\ge1\). Indeed at \(a=e\|W\|_p\), Markov bounds survival by \(e^{-p}\), then log-concavity gives \(\mathbb P(W>ua)\le e^{-pu}\) for \(u\ge1\). Integrating this tail yields the displayed moment comparison (the remaining integral is bounded by \(\Gamma(2p+1)/p^{2p}\)). Apply it to \(q\) and set \(M=(\int q^k\,d\nu)^{1/k}>0\). Cauchy–Schwarz and Paley–Zygmund give
\[
 \mu(A)\le C_0^k\nu(A)^{1/2}
 \quad\text{and}\quad
 \nu(q\ge M/2)\ge \tfrac14 C_0^{-2k}.
\tag{3}
\]
For the second bound use \(W=q^k\), threshold \(\tfrac12\mathbb E W\), which implies \(q\ge2^{-1/k}M\ge M/2\).

Fix a linear direction on \(E\), write \(T=\ell-\mathbb E_\nu\ell\), and put \(s=\operatorname{sd}_\nu(\ell)>0\), \(s_\mu=\operatorname{sd}_\mu(\ell)>0\). We use the elementary convex-volume tail
\[
 \nu(|T|>t)\le C e^{-ct/s},\qquad \|T\|_{p,\nu}\le Cp\,s,\quad p\ge1.
\tag{4}
\]
For instance the one-sided function \(\nu(T>t)\) is log-concave by Brunn–Minkowski for parallel caps. Chebyshev gives bounds \(3/4\) from below at \(-2s\) and \(1/4\) from above at \(2s\); extend the secant slope to the right, then apply the same argument to \(-T\). From the upper likelihood comparison in (3) and (4), integrate \(\mu(|T|>t)\le\min\{1,C\exp(Ck-ct/s)\}\). It follows that
\[
 s_\mu+|\mathbb E_\mu T|\le C(k+1)s.
\tag{5}
\]

For a reverse tail comparison choose an absolute large \(C_1\) so that the set
\[
 S=\{q\ge M/2,\ |T|\le H\},\qquad H=C_1(k+1)s,
\]
has \(\nu(S)\ge\tfrac18 C_0^{-2k}\), using (3) and (4). If \(A=\{T>t\}\) and it has positive volume, \(J=(A+S)/2\) is contained in \(B\), and on \(J\) one has \(q\ge M/4\) and \(T>(t-H)/2\). Since \(\nu(J)\ge(\nu(A)\nu(S))^{1/2}\) by Brunn–Minkowski and (2) weights \(J\) by at least \(4^{-k}\), we obtain
\[
 \nu(T>t)\le e^{C(k+1)}\,\mu(T>(t-H)/2)^2 .
\tag{6}
\]
The same holds with \(T\) replaced by \(-T\). This is not an assertion about preserving the pushforward density; the set midpoint is what prevents paying a \(k\) multiplier in the tail exponent. All sets here can be restricted to the interior up to null sets; equivalently apply Brunn–Minkowski first to compact subsets of the cap and \(S\), then exhaust.

Let \(b=b(L)\). By definition and Markov optimized in \(p\), the centered \(\mu\)-variable has tail \(\mu(|T-\mathbb E_\mu T|>v)\le C\exp[-c v^2/(b^2s_\mu^2)]\); it is the corresponding linear functional of \(U_L\). Equations (5)–(6) give
\[
 \nu(|T|>C(k+1)s+v)\le \min\{1,C\exp(Ck-cv^2/(b^2s_\mu^2))\}.
\]
Shifting \(v\) by \(C b s_\mu\sqrt{k+1}\) yields a usual Gaussian tail (use \((a+v)^2\ge a^2+v^2\)). Consequently
\[
 \|T\|_{p,\nu}\le C(k+1)s+C b s_\mu\sqrt{p+k+1}.
\tag{7}
\]
For \(p\ge k+1\) this is at most \(C b(k+1)\sqrt p\,s\) by (5) and \(b\ge 1/\sqrt2\). For \(2\le p<k+1\), (4) gives an even smaller \(C\sqrt{k+1}\) standardized bound. This proves \(b(B)\le C(k+1)b\).

The dimension bound \(b(B)\le C\sqrt m\) is elementary as well. If \(R=\sup_B |T|\), reverse its sign if needed so a point \(x_0\in B\) has \(T(x_0)=R\). Its homothetic cap \(3x_0/4+B/4\) has normalized volume \(4^{-m}\) and \(T\ge R/2\) throughout. Hence \(\|T\|_{m,\nu}\ge R/8\), and (4) bounds \(R\le Cm s\). Thus \(\|T\|_{p,\nu}\le Cs\min(p,m)\le Cs\sqrt{pm}\). Together with \(b\ge1/\sqrt2\) this gives the minimum in (1). For \(k=0\) the ratio is exactly one.

## 2. Matching lift with a double-cone projection

For integers \(r,j\ge1\) consider the centrally symmetric convex body
\[
 K_{r,j}=\{(t,y,z)\in\mathbb R\times\mathbb R^r\times\mathbb R^j:
             |t|+|y|_2\le1,\ |z|_2^2+|y|_2\le1\}.
\tag{8}
\]
The constraints are convex and the body is compact with nonempty interior. Its projection onto \((t,y)\) is \(B_r=\{|t|+|y|_2\le1\}\). For normalized volume on \(B_r\) its coordinate \(T=t\) satisfies
\[
 \mathbb P(|T|\ge u)=(1-u)^{r+1},\quad
 \mathbb E T^2=2/[(r+2)(r+3)] .
\]
Taking \(p=r+1\) and \(u=1/2\) yields \(\|T\|_p\ge1/4\) and \(b(B_r)\ge c\sqrt{r+1}\).

Under normalized volume on \(K_{r,j}\), condition on \(|Y|=1-S\). The \(t\)-interval has radius \(S\), the \(z\)-ball has radius \(\sqrt S\), and polar volume of \(Y\) contributes \((1-S)^{r-1}\). Hence the exact representation is
\[
 S\sim\mathrm{Beta}(a,r),\quad a=j/2+2,\quad d=a+r;\qquad
 (T,Y,Z)=(SU,(1-S)\Theta,\sqrt S\,W).
\tag{9}
\]
Here \(U\) is uniform on \([-1,1]\), \(\Theta\) uniform on \(S^{r-1}\) (the two signs if \(r=1\)), and \(W\) uniform on \(B_2^j\); these three variables and \(S\) are mutually independent. The \(+2\) in the first beta parameter includes the \(S\) from the interval volume and the \(+1\) from the density exponent. Conditional means vanish so the three blocks have zero cross covariance.

For \(q\ge1\) the beta moment product gives
\[
 \|S\|_q\le C\frac{a+q}{d+q},\qquad
 \|S\|_2\ge a/d,\quad \mathbb E S=a/d,\quad
 \|1-S\|_2\ge r/d .
\tag{10}
\]
For the upper bound take integer \(l=\lceil q\rceil\) and use
\(\mathbb E S^l=\prod_{i=0}^{l-1}(a+i)/(d+i)\le ((a+l)/(d+l))^l\).
The lower bounds are Jensen. For either a sphere or a ball in dimension \(h\ge1\), the coordinate has \(L_p\)-norm at most \(C\min\{\sqrt{p/h},1\}\); the \(L_2\)-norm is \(1/\sqrt h\) or \(1/\sqrt{h+2}\), respectively. These follow, for even powers, from the standard sphere formula \(\mathbb E\Theta_1^{2l}=(2l-1)!!/[h(h+2)\cdots(h+2l-2)]\), also valid for the two signs in \(h=1\); the independent ball radius is at most one. Round up to even \(p\) for the bound.

For the \(T\)-coordinate, \(\sigma_T=\|S\|_2/\sqrt3\). Its \(L_p/(\sqrt p\,L_2)\) ratio is at most
\[
 C\frac{d(a+p)}{a(d+p)\sqrt p}\ \le\ C(1+\sqrt d/a).
\]
For any \(Z\)-direction use (9)–(10); its variance per unit squared coefficient is \((a/d)/(j+2)\). The square of the standardized ratio is at most
\[
 C\,\frac{d(a+p)}{a(d+p)}\min(1,j/p)\le C,
\]
since \(a\asymp j+1\). For a \(Y\)-direction its variance per unit squared coefficient is \(\mathbb E(1-S)^2/r\ge r/d^2\), while its \(L_p\)-norm per unit coefficient is at most \(C\sqrt{p/r}\). Its standardized ratio is at most \(C d/r\). Therefore whenever \(j\le r\) and \(r\le (j+1)^2\), all three blocks have bounded standardized moment ratios. By the triangle inequality in \(L_p\) and the zero cross-covariances, this proves \(b(K_{r,j})\le C\) for every linear direction, not merely the axes.

Given \(m\ge2,k\ge1\), choose \(r=\min\{m-1,k^2\}\) and \(j=\min\{k,r\}\); these satisfy the preceding two inequalities and \(\sqrt{r+1}\asymp\min\{\sqrt m,k+1\}\). Pad (8) by a product cube with \(m-1-r\) horizontal and \(k-j\) vertical coordinates. Uniform volume on the product is independent, a cube has an absolute standardized subgaussian bound by Hoeffding's inequality, and the triangle inequality with variances adding preserves a uniform bound for this two-factor product. The projection is \(B_r\) times the horizontal cube, so its \(T\)-coordinate gives the stated loss. When \(m=1\) or \(k=0\), the standard cube supplies the constant-order lower bound. This proves (1).

*Status: proof checked independently internally; not externally refereed. No claim to resolve the still distinct zonoid clause.*
