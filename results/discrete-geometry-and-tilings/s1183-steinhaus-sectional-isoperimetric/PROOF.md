# Sharp sectional isoperimetric power up to constants, and a finite normalized power

For an $n$-dimensional convex body $K$, let
\[
Q_n(K)=\frac{n^n\kappa_n\, |K|^{n-1}}{S(K)^n},\qquad
q_k(K)=\inf_H Q_k(K\cap H),\quad 2\le k<n,
\]
where $\kappa_n$ is unit-ball volume, $S$ denotes boundary area in the dimensional space in question, and $H$ ranges over all affine $k$-planes giving sections with positive $k$-volume. The normalization is $Q_n(\text{ball})=1$. Then there is a constant $c_{n,k}>0$ such that
\[
Q_n(K)\ge c_{n,k}\,q_k(K)^{(n-1)/(k-1)}. \tag{1}
\]
The exponent in (1) cannot be decreased with any positive constant. Moreover some finite $\mu_{n,k}$ satisfies $Q_n(K)\ge q_k(K)^{\mu_{n,k}}$ for every $K$. The near-round statement behind this is
\[
\limsup_{q_k(K)\uparrow1,\ q_k(K)<1}
\frac{1-Q_n(K)}{1-q_k(K)}
\le\frac{n(n-1)}{k(k-1)}. \tag{2}
\]
No smoothness of $K$ is required.

**Original scope.** [Croft–Falconer–Guy §A24, printed pp.35–36 (1991)](https://dokumen.pub/unsolved-problems-in-geometry-unsolved-problems-in-intuitive-mathematics-1nbsped-9781461269625-9781461209638.html) asks first if $Q_3\ge q_2^2$, then for which exponents $Q_3\ge q_2^\mu$ and specifically whether smaller prefactors help. They trace the theme to Steinhaus (citing Colloq. Math. 5 (1958), Problem P232), without the present note dating the exact infimum comparison earlier than the 1991 text. The smaller-prefactor power is resolved here, a finite ball-normalized exponent is proved, and the original $Q_3\ge q_2^2$ and the sharp ball-normalized exponent remain open in this note. An oblate ellipsoid is **not** an asymptotic counterexample in dimension three: the ratio $Q_3/q_2^2$ tends to $128/\pi^4>1$. The separate mean-curvature comparison in §A24 is not treated. [Groemer 1969](https://doi.org/10.4153/CJM-1969-146-9) studies the different existence of a single fairly round section.

## 1. Sharp power

For an ellipsoid with ordered semiaxes $\lambda_1\ge\cdots\ge\lambda_j>0$, its volume is $\kappa_j\prod_i\lambda_i$ and its surface area is comparable with constants depending on $j$ to $\prod_{i<j}\lambda_i$. For the latter, the linear area formula bounds the surface area above by $|S^{j-1}|\prod_{i<j}\lambda_i$, and projection onto the longest $j-1$ axes bounds it below by twice the area of that projection. The same comparability applies to any body sandwiched between this ellipsoid and a dimension-constant concentric multiple, by volume and surface-area monotonicity.

Apply John's theorem to $K$ with such an ellipsoid in dimension $n$. We get
\[
Q_n(K)\asymp_n\frac{\lambda_n^{n-1}}{\prod_{i<n}\lambda_i}.
\]
The centered section in the span of axes $1,\ldots,k-1,n$ is sandwiched likewise, so
\[
q_k(K)\le C_{n,k}\frac{\lambda_n^{k-1}}{\prod_{i<k}\lambda_i}.
\]
Since $\prod_{i<n}\lambda_i\le(\prod_{i<k}\lambda_i)^{(n-1)/(k-1)}$, (1) follows.

For sharpness take the ellipsoid with semiaxes $1,\ldots,1,\epsilon$. Every positive affine section is similar to its central parallel section by completing the square, and that central section has $k-1$ semiaxes one and last semiaxis in $[\epsilon,1]$ (or all axes one), with the endpoint $\epsilon$ attained. Thus $q_k\asymp_k \epsilon^{k-1}$, whereas $Q_n\asymp_n\epsilon^{n-1}$. In $n=3,k=2$, the perimeter of $(1,\epsilon)$ tends to four, so $q_2\sim(\pi^2/4)\epsilon$, and $Q_3\sim8\epsilon^2$. For the stated exact limiting ratio, the planar quotient increases with the minor-to-major axis ratio: after scaling the axes to $e^t,e^{-t}$, the area is constant and the perimeter is an even convex function of $t$, by integrating the log-convex functions $(e^{2t}\sin^2\theta+e^{-2t}\cos^2\theta)^{1/2}$.

## 2. Almost round sections give a common spherical shell

Consider any sequence $q_k(K)\to1$. Normalize each diameter to two. Use its diameter endpoints $a,b$ and contract their chord by a factor $1-\eta$ toward an interior point, with $\eta\to0$, so the new chord has interior endpoints and midpoint $o_\eta$. Every $k$-plane through this chord has positive section volume. In each such plane the centered unit $k$-ball about $o_\eta$ is Hausdorff-close to the section, uniformly over all those planes. If not, rotate a sequence of exceptional planes into one fixed $\mathbb R^k$, with the chord along its first direction and midpoint zero. By Blaschke compactness the sections have a limit containing the full diameter chord. The limit cannot be lower-dimensional: the first John axis stays bounded below, the last tends to zero if the limit degenerates, and the comparability in §1 would force $Q_k\to0$. Thus by continuity the limit has $Q_k=1$ and is a $k$-ball of diameter two. Its center is the chord midpoint, a contradiction.

Hausdorff closeness of convex bodies to the ball implies inner and outer disk bounds with the same center, by support functions. The union over these planes gives an inner and outer spherical shell of radii $1+o(1)$ for $K$ about $o_\eta$. The volume centroid differs from $o_\eta$ by $o(1)$, by the volume bound for its symmetric difference with the centered unit ball. Hence the same shell estimate holds after recentering at the centroid.

## 3. Averaging the radial isoperimetric expansions

Now write the radial function about the centroid as $\rho=1+f$, after rescaling to mean radial value one. Thus $\langle f\rangle=0$ and $\|f\|_\infty=o(1)$, where brackets denote normalized spherical integration. The inner/outer shell bounds also give $\|\nabla f\|_\infty=o(1)$ in the essential sense: the support distance at a radial differentiability point is $\rho/\sqrt{1+|\nabla\rho|^2/\rho^2}$ and is at least the inner radius. Radial functions are Lipschitz because the shell encloses a positive radius ball. The same slope estimate holds uniformly for the radial functions of all central sections.

Set $E=\langle|\nabla f|^2\rangle$, $B=\langle f^2\rangle$, and let $f_1$ be the degree-one spherical harmonic. The centroid condition $\int u(1+f)^{n+1}\,du=0$ implies $\|f_1\|_2=O_n(\|f\|_\infty\sqrt B)$ after expanding the power to first order. The first spherical eigenvalue on degrees $\ge2$ is $2n$, so $B\le(1/(2n)+o(1))E$.

For a central $k$-plane $H$ let $E_H$ and $\operatorname{Var}_H f$ denote its normalized angular gradient energy and variance. In ordinary radial volume and area formulae for that section, first rescale in its own plane by $1+\langle f\rangle_H$, so the perturbation has zero angular mean. Uniformly in the plane,
\[
1-Q_k(K\cap H)
=\frac{k}{2}\big[E_H-(k-1)\operatorname{Var}_H f\big]
  +o(1)\big(E_H+\operatorname{Var}_H f\big).
\]
Indeed for a zero-mean radial perturbation $g$, the normalized volume in dimension $j$ is $1+\binom j2\langle g^2\rangle+o(\langle g^2\rangle)$, and the normalized area is $1+\binom{j-1}2\langle g^2\rangle+\frac12\langle|\nabla g|^2\rangle+o(\langle g^2+|\nabla g|^2\rangle)$. Use the uniform small slopes and radii to bound the remainder in $\sqrt{1+|\nabla g|^2/(1+g)^2}$; the local mean rescaling is $1+o(1)$ uniformly, so it only changes the error.

With $\delta=1-q_k$, average the sectional display over Haar $k$-planes. The gradient mean is $(k-1)/(n-1)$ times $E$, since conditional on its sphere point the tangent directions form a uniform $(k-1)$-plane. The average variance is at most $B$. Therefore
\[
\delta\ge\frac{k(k-1)}{2(n-1)}
       [E-(n-1)B]-o(E).
\]
Since $B\le(1/(2n)+o(1))E$, this gives $E=O(\delta)$. The corresponding $n$-dimensional expansion gives $1-Q_n=(n/2)[E-(n-1)B]+o(E)$, proving (2).

If $q_k=1$ the shell argument, applied with a constant sequence and contracted chords, gives a ball. For $q_k$ sufficiently close to one, (2) implies $Q_n\ge q_k^\mu$ for any fixed $\mu>n(n-1)/(k(k-1))$, by the expansion of $q^\mu$ at one. On $0<q_k\le q_0<1$, (1) implies $Q_n\ge q_k^\mu$ whenever $\mu\ge(n-1)/(k-1)+|\log c_{n,k}|/|\log q_0|$ after reducing $c_{n,k}$ to at most one. A single finite larger exponent covers the full range.
