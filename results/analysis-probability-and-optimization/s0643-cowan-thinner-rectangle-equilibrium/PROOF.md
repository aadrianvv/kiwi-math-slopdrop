# The equilibrium density for Cowan's thinner-choice rectangles

In [problem 3 of Cowan's unsolved-problem list](https://extern.maths.usyd.edu.au/u/richardc/unsolved.html), one cuts the current rectangle at a uniformly random point of its longer side, perpendicular to that side, then keeps whichever daughter has smaller short-to-long ratio. Cowan asks for the equilibrium law of that ratio, contrasting the known elementary density for the *fatter* choice in [Chen–Cowan, Advances in Applied Probability 31 (1999), 1–14](https://doi.org/10.1239/aap/1029954262). The formula below determines the entire thinner-choice density by an explicit geometric series of integrals on \([0,1/2]\), and two scalar quadratures on \([1/2,1]\), with a uniform geometric truncation estimate. It is not merely the invariant equation or a simulation. We do not claim an elementary closed form or treat the other cutting-direction law on Cowan's page. Targeted searches around both 1999 papers and the author's exact problem found no matching formula; the model and statement here are taken directly from the author's problem page.

## 1. Transition and existence of equilibrium

Write \(r\in(0,1]\) for the current ratio, and \(p\) for the smaller of the two lengths into which the unit longer side is cut. Then \(p\) is uniform on \((0,1/2)\), density \(2\). The two daughter ratios are
\[
 \min(p/r,r/p),\quad \min((1-p)/r,r/(1-p)).
\]
The smaller of them is \(Y=\min(p/r,r/(1-p))\), since the other two candidates are pointwise at least one of these. Write
\[
 h(x)=\frac{x}{1+x^2},\qquad \tau(x)=\frac{1}{2x}.
\]
The conditional CDF at \(x\in(0,1)\) is \(\min(1,2\max(rx,1-r/x))\); indeed either \(p\le rx\) or \(p\le1-r/x\) suffices. Taking the derivative gives the conditional density
\[
 k(r,x)=\frac{2r}{x^2}\mathbf 1_{\{x/2<r<h(x)\}}
       +2r\,\mathbf 1_{\{h(x)<r<\tau(x)\}}
 \tag{1}
\]
away from branch endpoints, which have zero Lebesgue measure for fixed \(r\). It is positive a.e. exactly for \(0<x<M(r):=\min(2r,1/(2r))\).

For \(0<\theta<1\),
\[
 \mathbb E[Y^{-\theta}\mid r]
 \le 2\int_0^{1/2}(1-p)^\theta dp\ r^{-\theta}
        +\frac{2^\theta}{1-\theta}r^\theta,
 \tag{2}
\]
by bounding the maximum of the negative powers by their sum. The first coefficient is strictly below one. Thus \(V(r)=r^{-\theta}\) has geometric drift \(PV\le\lambda V+C\mathbf 1_{[\delta,1]}\) for suitable \(\lambda<1,\delta<1/4,C<\infty\). On \(r\in[\delta,1]\) the conditional density is at least \(2\delta\) a.e. on \((\delta,3\delta/2)\), since \(M(r)\ge 2\delta\). This is a one-step minorization with the minorizing measure inside the small set, hence aperiodicity once irreducibility is checked. From any \(r>0\), the first transition has positive density a.e. on \((0,M(r))\). From an interval \((0,d_0)\), \(d_0\le1/2\), the union of these next support intervals is \((0,2d_0)\), and from one containing ratios arbitrarily close to \(1/2\) it is \((0,1)\). Iterating the positive density and integrating over intermediate ratios proves Lebesgue irreducibility on \((0,1]\). By the [geometric drift theorem of Meyn–Tweedie, Theorem 15.0.1](https://doi.org/10.1017/CBO9780511626630), there is a unique equilibrium on \((0,1]\), with geometric total variation convergence from every positive ratio. Ratio zero is not the shape of a rectangle and is excluded.

Write its density as \(f\), which exists since (1) is a density. Put \(m=\int_0^1 r f(r)\,dr>0\) and \(U(x)=m^{-1}\int_0^x r f(r)\,dr\). Integrating (1) gives a continuous version of \(f\) on \((0,1]\):
\[
 \frac{f(x)}m=\frac{2}{x^2}\big[U(h(x))-U(x/2)\big]
        +2\big[U(\min(1,\tau(x)))-U(h(x))\big],\qquad U(1)=1.
 \tag{3}
\]
Thus \(U'=x f/m\). The strict next-label choice does not need a tie convention since the two ratios agree only on null cuts, except a null endpoint.

## 2. Exact solution on the lower half

For \(0<x\le1/2\) define
\[
 (\mathcal T v)(x)
 =2(x^{-2}-1)\int_{x/2}^{h(x)} r v(r)\,dr
      -2\int_0^{x/2}r v(r)\,dr,\qquad
 (\mathcal T v)(0)=\tfrac34 v(0).
\]
The lower-half normalized density is explicitly
\[
 v(x)=\sum_{j=0}^\infty \mathcal T^j(2)(x),\qquad
 U(x)=\int_0^x r v(r)\,dr\quad(0\le x\le 1/2).
 \tag{4}
\]
Indeed, (3) on this half is \(v=2+\mathcal T v\). The operator maps \(C[0,1/2]\) to itself, including the declared value at zero by continuity. Its absolute row integral, with \(z=x^2\), is
\[
 \frac{1-z}{(1+z)^2}-\frac14+\frac z2\le\frac34 ,
\]
so (4) converges uniformly, with the tail after term \(j=N\) at most \(8(3/4)^{N+1}\).

We must also show that this bounded fixed point is the actual invariant density, without assuming boundedness at \(0\). The actual \(w=f/m\) satisfies (3), so for \(x\downarrow0\),
\[
 0\le x w(x)\le \frac2m\int_{x/2}^{x}f(r)\,dr+2x\longrightarrow0.
\]
The difference \(d(x)=x(w-v)(x)\) is continuous at \(0\) with value zero. Its homogeneous equation from (3) and (4) has absolute row coefficient at \(x>0\)
\[
 x\left(2(x^{-2}-1)[h(x)-x/2]+x\right)
       =\frac{1-z+2z^2}{1+z}<1 .
\]
If \(|d|\) had a positive maximum on the lower half it would be attained at \(x>0\), contradicting this bound on its equation there. Thus (4) is the actual density on the lower half; in particular \(f(0)=8m\) by the endpoint equation. No power-series analyticity at zero is assumed.

## 3. Exact solution on the upper half

All the evaluations below at \(h(x)\) and \(x/2\) use the already known lower half, since both arguments are at most \(1/2\). Set
\[
 A(x)=2(x^{-1}-x)U(h(x))-\frac2x U(x/2),\qquad
 W(x)=1-2U(1/2)-\int_{1/2}^{x}\big[A(z)+A(\tau(z))\big]\,\frac{dz}{z}.
\]
Then the unique solution is given explicitly by
\[
 U(x)=x\left[\,2U(1/2)+\int_{1/2}^{x}(W(z)+A(z))\,\frac{dz}{z}\right],
 \qquad \frac12\le x\le1. \tag{5}
\]
To verify, on this half (3) gives \(U'=2x U(\tau(x))+A(x)\), where \(\tau\) is an involution of \([1/2,1]\). Let \(D(x)=U(x)/x\), \(E(x)=2x U(\tau(x))\). Taking the derivative with respect to \(\log x\) gives \(D'=E-D+A(x)\), \(E'=E-D-A(\tau(x))\). Thus \(E-D=W\) by the first quadrature and the initial values \(D(1/2)=2U(1/2)\), \(E(1/2)=U(1)=1\). Integrating \(D'\) gives (5). These formulas were derived from the equilibrium already proved to exist, so the endpoint compatibility \(U(1)=1\) and positivity of \(U'\) do not need independent assumptions.

Finally \(f(x)=m U'(x)/x\), with
\[
 m=\left(\int_0^1 U'(x)\,\frac{dx}{x}\right)^{-1}.
\]
On \([0,1/2]\) the integrand is simply \(v\) from (4); on \([1/2,1]\) it equals \((U(x)/x+W(x)+A(x))/x\). The upper-half quadrature maps and these density evaluations are bounded linear operations in the uniform norm on the lower-half input (plus the displayed constants). Hence the same geometric truncation order holds for the full unnormalized density, and for the normalized one for all sufficiently long truncations. As a numerical check only, direct quadrature gives \(m\approx0.2863542\). No quadrature accuracy claim is needed for the exact integral-series formula.
