# The sharp Sobolev threshold for radial differences of intersection bodies

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

## Result

We use the formulation in [R. J. Gardner's September 2026 update to *Geometric Tomography*, Problem 8.5, p. 35](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=35). In this terminology a generalized intersection body has continuous radial function $h=R\mu$ for an even finite **signed** measure $\mu$ on the sphere, where $R$ denotes the spherical Radon (Funk) transform. The question is whether it is always possible to write
$$
 h=h_1-h_2,\qquad h_j=R\nu_j\ \text{continuous},\quad \nu_j\ge0.
 \tag{1}
$$
This is the radial-sum identity $L_1=L\widetilde{+}L_2$ with intersection bodies $L_1,L_2$. We are not using the different higher-codimension meaning of “generalized intersection body.”

**Prior answer.** Gardner's [research page](https://faculty.gardner.wwu.edu/research.html) dates a negative answer in every $n\ge3$ to August 30, 2026. The September draft [*Generalized intersection bodies and radial sums*](https://faculty.gardner.wwu.edu/problem8_5v5.pdf), posted there as tentative, uses a zonal generator $|t|^{-1/2}\sin(|t|^{-4})$ with $t=v_n$, together with the positivity and injectivity obstruction in (2) below. That generator is integrable but not square integrable. The same draft credits Boris Rubin for the sufficient condition that the transforms of both Jordan parts be continuous. The negative answer itself is **not** claimed here.

Our result concerns regularity. At the critical exponent a nonzonal generator with no rapid oscillation in latitude still defeats (1), whereas any strictly higher exponent forces Rubin's condition. More precisely, for $n\ge3$:

* If $h\in H^s(S^{n-1})$ with $s>(n-1)/2$, then (1) holds.
* There are positive continuous $h\in H^{(n-1)/2}$ for which (1) fails even if the two transforms on the right are merely required to be bounded. The signed generating measure can have a density in $H^{1/2}$ and every finite $L^p$.

## 1. The necessary domination and the positive range

Use probability surface measure $\sigma$ and probability averages on equators, inessential constant factors being absorbed into the generators. Extend $R$ to measures by duality. It is positive and self-adjoint on functions; $R(f\sigma)=(Rf)\sigma$ for $f\in L^1$ by Fubini over perpendicular pairs. In degree $2j$ its eigenvalue is
$$
 \lambda_{2j}=(-1)^j\prod_{\ell=1}^j\frac{2\ell-1}{n+2\ell-3}.
$$
Indeed, use rotational invariance and evaluate the harmonic $(x_1+\mathrm i x_2)^{2j}$ at $e_1$ after averaging, giving a coordinate moment on $S^{n-2}$. The odd eigenvalues vanish. Thus $R$ is injective on even measures by polynomial density, and an isomorphism $H^b_{\rm even}\to H^{b+(n-2)/2}_{\rm even}$ since $|\lambda_{2j}|\asymp (1+j)^{-(n-2)/2}$.

If (1) holds, symmetrize the generators. Then $\mu=\nu_1-\nu_2$, hence
$$
 R|\mu|\le R\nu_1+R\nu_2 .
 \tag{2}
$$
In particular essential unboundedness of the density of $R|\mu|$ is an obstruction, independent of how one attempts to write the difference.

For $s>(n-1)/2$, on the other hand, $\mu=f\sigma$ with $f\in H^b$ for some $1/2<b<1$. Both $f^+$ and $f^-$ belong to $H^b$ by the fractional difference-quotient norm and the Lipschitz property of truncation. Their transforms belong to $H^{b+(n-2)/2}\subset C^0$ by Sobolev embedding. Adding the same positive constant to both transforms, if necessary, makes both radii strictly positive.

## 2. A counterexample at the endpoint

Near the equator use coordinates $v=(\sqrt{1-t^2}\,w,t)$, $w\in S^{n-2}$. Fix a smooth nonzero even function $\phi$ on this smaller sphere with mean zero, for example $w_1^2-1/(n-1)$. Choose $0<\beta<1/2$ and an even smooth cutoff $\chi$ equal to 1 near 0 and supported in $|t|<1/4$. Set
$$
 f(v)=\chi(t)\big(\log(1/|t|)\big)^\beta\phi(w)
$$
with value zero at $t=0$ and outside the band.

Then $f$ is even and in every finite $L^p$. It also lies in $H^{1/2}$. For the only nontrivial part of the one-dimensional difference seminorm on the positive half-line, put $t=e^{-x}$ and $t'=e^{-x-y}$ with $x$ large and $y>0$. The integral is bounded by a constant times
$$
 \int_{x_0}^\infty\!\int_0^\infty
 |(x+y)^\beta-x^\beta|^2\,\frac{e^{-y}}{(1-e^{-y})^2}\,dy\,dx
 \le C\int_{x_0}^\infty x^{2\beta-2}dx<\infty .
$$
Opposite signs of $t,t'$ only enlarge the denominator, by evenness. Smooth cutoff terms cause no difficulty. Multiplication by the smooth angular factor preserves this conclusion in product charts: in the difference seminorm split the product difference into its two terms, integrate out the other variable in the kernel, and use the one-dimensional estimate and smoothness respectively.

We claim that $Rf$ has a continuous representative whereas $R|f|$ is essentially unbounded. Away from the poles $u=\pm e_n$, the equatorial average is continuous: the coordinate $t$ on $u^\perp\cap S^{n-1}$ has the law of $a z$ with
$$
 a=\sqrt{1-u_n^2}
$$
and $z$ a fixed spherical coordinate on $S^{n-2}$. For $a$ bounded below, the contribution from $|t|<\eta$ tends uniformly to zero with $\eta$ by integrability of the logarithm; off that strip use continuous truncations.

Near the north pole take the rotation through the smaller angle carrying $e_n$ to $u$, transporting $(w,0)$ to the equator of $u$. Its last coordinate is $-a(w\cdot e)$ for a unit equatorial vector $e$, and the normalized horizontal coordinate differs from $w$ by $O(a)$ uniformly. Write $A=\log(1/a)$, $B(w)=\log(1/|w\cdot e|)$. Then $B$ has bounded integral independent of $e$. Since
$$
 0\le (A+B)^\beta-A^\beta\le\beta A^{\beta-1}B,
$$
the zero mean gives
$$
 Rf(u)=O(A^{\beta-1}+aA^\beta)\longrightarrow0.
$$
The same estimate with $|\phi|$ instead shows, for probability measure $\sigma'$ on $S^{n-2}$,
$$
 R|f|(u)=A^\beta\int|\phi|\,d\sigma'+O(A^{\beta-1}+aA^\beta)\longrightarrow\infty .
$$
Evenness handles the other pole. The divergence occurs throughout punctured caps, not just at an exceptional equator.

Now take $\mu=(1+\epsilon f)\sigma$ for sufficiently small $\epsilon>0$. Then $h=1+\epsilon Rf$ is continuous, positive and in $H^{(n-1)/2}$ by §1. But $R|\mu|$ has density at least $\epsilon R|f|-1$, contradicting (2) for any proposed bounded decomposition.
