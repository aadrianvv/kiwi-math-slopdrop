# Polyharmonic capacitary overshoot and failure of exact subadditivity

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

[In Maz’ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations* (2018), §§5.13–5.14, pp. 19–20](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=20), Problem 34 asks about extending \(0<U_F<2\) to \(m=2,n\ge8\) and \(m>2,n\ge2m+3\) and about optimality of the constant 2; Problem 35 asks about upper subadditivity of the \(m\)-harmonic capacity. Here \(m\) is an integer; upper subadditivity is the exact inequality with constant one, not subadditivity up to a dimension/order-dependent constant. The latter is immediate from the cited capacity comparison.

**Theorem.** For every integer \(m\ge2\) and \(n>2m\), there are compact sets \(F_j\) consisting of finitely many disjoint smooth closed balls, all near the unit sphere and away from the origin, for which the exterior capacitary potentials satisfy
\[
 U_{F_j}(0)\longrightarrow
 V_{m,n}:=\frac{(m-1)!}{(2m-2)!}\,\frac{\Gamma(n/2+m-1)}{\Gamma(n/2)}. \tag{1}
\]
Every time \(V_{m,n}>2\), one such \(F_j\) and a sufficiently small closed ball \(B\) about the origin are a counterexample to exact upper subadditivity:
\[
 \operatorname{cap}_m(F_j\cup B)>\operatorname{cap}_m(F_j)+\operatorname{cap}_m(B). \tag{2}
\]
In particular both overshoot and nonsubadditivity hold for \(m=2,n\ge9\), and for every \(m\ge3,n\ge2m+3\). The case \(m=2,n=8\) has \(V_{2,8}=2\); we prove a sequence approaching 2 there, not an overshoot or subadditivity verdict in that dimension. Since \(V_{m,2m+2}=2-1/m\), 2 is the best **uniform** upper constant over the dimensions/orders where Maz’ya already records \(U_F<2\). No fixed-pair optimality in his previously proved range is asserted.

Prior scope: Maz’ya cites \(0<U_F<2\) in the lower-dimensional ranges, together with earlier examples showing one cannot simply replace 2 by 1. For example see [Maz’ya, *The Wiener test for higher order elliptic equations*](https://rmi.tsu.ge/memoirs/vol64/vol64-1.pdf), §2.4, bound (2.4.1) and Proposition 2.4.1. Their higher-order weighted-positivity arguments are not used here. A targeted search for capacitary potentials exceeding 2, disjoint-ball constructions, and counterexamples to Problem 35 located no exact prior; this is not exhaustive. The constructive mechanism is a value-only spherical trace obtained as a limit of fully clamped tiny obstacles, not treating the surface itself as a capacitary obstacle.

## 1. Hilbert formulation and a limiting single trace constraint

Put \(s=n-2m>0\). Use the real homogeneous Sobolev space \(\mathcal D=\dot H^m(\mathbb R^n)\), the completion of real \(C_c^\infty\) under
\[
 \|u\|_{\mathcal D}^2
 =\sum_{|\alpha|=m}\frac{m!}{\alpha!}\int|\partial^\alpha u|^2
 =\int|\xi|^{2m}|\widehat u(\xi)|^2\,d\xi
\]
(with the unitary Fourier convention). The homogeneous Sobolev embedding identifies elements with functions in \(L^{2n/s}\); in particular convergence in \(\mathcal D\) implies local \(H^m\) convergence (use the same lower-order Sobolev embeddings for the derivatives, then Hölder on bounded sets). Multiplication by a fixed compactly supported smooth cutoff is continuous from \(\mathcal D\) to itself by these local bounds. The capacity is the minimum squared norm on the closed affine class \(\mathcal A_F\), the \(\mathcal D\)-closure of smooth compactly supported functions equal to 1 near \(F\). This class is a fixed such function plus
\(\mathcal V_F=\overline{\{u\in C_c^\infty:u=0\text{ near }F\}}\).
Its unique minimizing element \(U_F\) is orthogonal to \(\mathcal V_F\), hence \(\Delta^m U_F=0\) distributionally off \(F\), and is smooth there by elliptic regularity.

Let \(\sigma\) be uniform probability measure on the unit sphere. The dual squared norm of a measure of finite Riesz energy is a fixed positive constant times \(\iint |x-y|^{-s}\,d\mu(x)d\mu(y)\), with the usual bilinear interpretation also for signed differences. This is the Fourier identity for the Riesz kernel \(I_{2m}=c_{m,n}|x|^{-s}\), normalized as the inverse of \((-\Delta)^m\). In particular \(\sigma\in\mathcal D^*\), since \(s<n-1\). Its Riesz representer \(P=I_{2m}*\sigma\) is radial, smooth off the sphere, and continuous, since uniformly in \(x\) near the sphere
\(\int_{|x-y|<\eta}|x-y|^{-s}\,d\sigma(y)\le C\eta^{n-1-s}\). The latter follows from the sphere cap measure bound and annular summation. Thus \(P(e_1)=\langle \sigma,P\rangle>0\), where the pairing is the continuous extension of integration; to see this identification one can first mollify \(P\) and then use local continuity and convergence in \(\mathcal D\). Therefore
\[
 V=P/P(e_1)
\]
is exactly the unique least-norm element with \(\langle\sigma,V\rangle=1\). Moreover \(V=1\) pointwise on the sphere.

The affine class \(\mathcal A_{S^{n-1}}\) itself would also enforce higher trace constraints and is not used. Instead \(V\) has radial smooth compact approximants \(\psi\) with \(\psi(1)=1\) and energy arbitrarily close to \(\|V\|_{\mathcal D}^2\): take smooth compact approximants in \(\mathcal D\), average them over rotations (isometries), and divide the radial approximants by their values on the sphere, which tend to 1 by continuity of the \(\sigma\) pairing.

## 2. A sieve of tiny, fully clamped balls realizes this limit

Take a maximal \(\delta\)-separated set \(\{x_i\}_{i=1}^N\) on the sphere, with \(N\asymp\delta^{-(n-1)}\), and corresponding Voronoi cells (break ties measurably). Let \(w_i\) be their \(\sigma\)-masses. Then \(\sum_i w_i=1\), \(w_i\le C\delta^{n-1}\), and the weighted mass of centers within distance \(r\) of any center is at most \(Cr^{n-1}\) for \(r\ge\delta\); this follows from the cells having diameter \(O(\delta)\) and the sphere cap bound. Set \(\varepsilon=\delta^\beta\) with
\[
 (n-1)/(s+2)<\beta<(n-1)/s .
\]
The lower endpoint exceeds 1 since \(m\ge2\), so \(\varepsilon=o(\delta)\). In particular
\[
 \delta^{n-1}\varepsilon^{-s}\longrightarrow0,\qquad
 N\varepsilon^{s+2}\longrightarrow0 . \tag{3}
\]
Let \(F_\delta=\bigcup_i\overline B(x_i,\varepsilon)\). Write \(\nu_\delta=\sum_i w_i \mu_i\), where \(\mu_i\) is normalized Lebesgue measure on \(B(x_i,\varepsilon)\).

We claim \(\nu_\delta\to\sigma\) strongly in \(\mathcal D^*\). Weak convergence of the probability measures follows by coupling each cell to its ball at distance \(O(\delta+\varepsilon)\). The Riesz self-interaction of each \(\mu_i\) is \(O(\varepsilon^{-s})\), by scaling and \(s<n\); the total same-ball contribution is at most \(C\varepsilon^{-s}\sum_i w_i^2\to0\). For distinct centers, the distance between any two points from their respective balls is at least half the center distance for small enough \(\delta\). Contributions for point pairs of distance \(<t\) thus come from center distances \(<2t\) for all sufficiently small \(\delta\) at each fixed \(t>0\); their total is \(O(t^{n-1-s})\) by dyadic annular summation of the weighted cap bound, using distances between centers \(\ge\delta\). With a continuous bounded truncation of the Riesz singularity at distance \(t\), weak convergence of the product measures gives convergence of the truncated energies, and those estimates let \(t\downarrow0\). This proves \(E(\nu_\delta)\to E(\sigma)\). The cross term converges as well since the potential of \(\sigma\) is continuous on the fixed compact region containing the measures. The energy identity now proves the claim.

Each \(U_\delta:=U_{F_\delta}\) annihilates the affine constraint defect in the sense that \(\langle\nu_\delta,U_\delta\rangle=1\): it holds for every smooth admissible function, and each \(\nu_\delta\) has finite energy. For the upper energy bound, fix one of the smooth radial \(\psi\) above. Let \(\chi_i\) be translates/dilates of a fixed smooth cutoff equal to 1 on a neighborhood of the unit closed ball and supported in the ball of radius 2, scaled by \(\varepsilon\) about \(x_i\). Then
\[
 \psi_\delta=\psi+\sum_i (1-\psi)\chi_i
\]
is smooth compact and equal to 1 near every closed obstacle ball. Because \(\psi(x_i)=1\), its correction on each ball of radius \(2\varepsilon\) has derivatives of order \(m\) bounded by \(C_\psi\varepsilon^{1-m}\) by Leibniz (if all derivatives fall on the cutoff, use \(|1-\psi|=O(\varepsilon)\)). The support balls are disjoint, so the squared homogeneous norm of the entire correction is at most \(C_\psi N\varepsilon^{n+2-2m}\to0\) by (3). This yields \(\limsup_\delta\|U_\delta\|_{\mathcal D}^2\le\|\psi\|_{\mathcal D}^2\); approximate \(V\).

In particular \(U_\delta\) is bounded, and strong dual convergence gives \(\langle\sigma,U_\delta\rangle\to1\). Decompose \(U_\delta=\langle\sigma,U_\delta\rangle V+W_\delta\), where \(W_\delta\perp V\) by the Riesz formula. The upper norm bound and the convergent coefficient imply \(\|W_\delta\|_{\mathcal D}\to0\), hence \(U_\delta\to V\) strongly in \(\mathcal D\). On a fixed ball about 0 both functions are \(m\)-polyharmonic for all small \(\delta\). The Sobolev embedding gives \(L^2\) convergence there, and interior estimates for \(\Delta^m\) give \(U_\delta(0)\to V(0)\). For instance one may read off the center value by a compactly supported smooth radial integral kernel in that ball, of integral 1 and with all radial moments of orders \(2,4,\ldots,2m-2\) zero: the spherical mean about 0 of an \(m\)-polyharmonic smooth function has only the even powers through degree \(2m-2\).

## 3. Exact sphere value

For uniform \(\Theta\) on the sphere, \((1-\Theta_1)/2\) is beta with parameters \((n-1)/2,(n-1)/2\). Thus the reciprocal center value is, with \(b=(n-1)/2\),
\[
 V(0)^{-1}
 =\mathbb E |e_1-\Theta|^{-s}
 =2^{-s}\frac{\operatorname B(b-s/2,b)}{\operatorname B(b,b)}
 =\frac{(2m-2)!}{(m-1)!}\frac{\Gamma(n/2)}{\Gamma(n/2+m-1)} ,
\]
by gamma duplication and \(s=n-2m\). The fundamental-solution constant cancels. For \(m=2\) this gives \(V(0)=n/4\). For \(m=3,n=9\) it gives \(V(0)=99/48>2\). Along \(n=2m+3\) the ratio of the value at \(m+1\) to that at \(m\) is
\[
 \frac{(2m+\tfrac12)(2m+\tfrac32)}{2(2m-1)(m+\tfrac32)}>1,
\]
and at fixed \(m\) the value is increasing in \(n\) since the gamma ratio is a product of \(m-1\) increasing linear terms. This proves the asserted overshoot ranges. Taking \(n=2m+2\) gives \(2-1/m\) exactly.

## 4. Adding one ball converts overshoot to nonsubadditivity

For any compact \(F\) and \(x\notin F\) one has the small-ball variation at \(x\):
\[
 \operatorname{cap}_m(F\cup\overline B(x,r))-\operatorname{cap}_m(F)
 =(1-U_F(x))^2\operatorname{cap}_m(\overline B(x,r))+o(r^s).
 \tag{4}
\]
We give the proof because a truncation/Markov argument would not be valid in this Sobolev norm. Put \(U=U_F\), \(U_r=U_{F\cup\overline B(x,r)}\), \(t=1-U(x)\), \(D_r=U_r-U\in\mathcal V_F\). Orthogonality gives exactly that the left hand side of (4) is \(\|D_r\|_{\mathcal D}^2\). Also \(\operatorname{cap}_m(\overline B(x,r))=r^s\operatorname{cap}_m(\overline B(0,1))\) by scaling.

For the upper bound, take \(\phi\in C_c^\infty\) equal to 1 near \(\overline B(0,1)\), and use the variation \((1-U(y))\phi((y-x)/r)\), smooth compact off \(F\) for small \(r\). Its sum with \(U\) is in the affine class for the union: approximate \(U\) by admissible smooth functions for \(F\), and using a fixed smooth cutoff supported off \(F\), equal to 1 near the added ball, modify those functions to be \(U\) on that neighborhood. This preserves convergence in \(\mathcal D\) by local Sobolev continuity of multiplication and smoothness of \(U\) there. The sum is then admissible for the union. The variation is \(t\phi((\cdot-x)/r)\) plus an error of \(\mathcal D\)-norm \(O_\phi(r^{s/2+1})\), by the local smoothness of \(U\) and the same Leibniz scaling estimate as above. Minimality and orthogonality give the upper bound in (4) by choosing \(\phi\) with energy arbitrarily close to the unit-ball capacity.

For the lower bound, choose a fixed smooth cutoff \(\chi\) equal to 1 near \(\overline B(0,1)\) and set \(E_r(y)=(U(y)-U(x))\chi((y-x)/r)\), again of \(\mathcal D\)-norm \(O(r^{s/2+1})\). Then \(D_r+E_r\) lies in the \(t\)-valued affine closure for the ball alone. Indeed approximate \(U_r\) by admissible compact smooth functions for the union and \(U\) by compact smooth functions modified to be exactly \(U\) near the added ball as just described. Subtract and add \(E_r\); each difference equals \(t\) in a neighborhood of the ball. Thus
\[
 \|D_r\|_{\mathcal D}\ge |t|\sqrt{\operatorname{cap}_m(\overline B(x,r))}-\|E_r\|_{\mathcal D}.
\]
This also applies trivially when \(t=0\). The upper and lower bounds prove (4).

Now choose any \(F_\delta\) from §2 with \(U_{F_\delta}(0)>2\) in the overshoot ranges. In (4) the coefficient \((1-U_{F_\delta}(0))^2\) is strictly larger than 1, so taking \(r\) small after fixing \(F_\delta\) proves (2). This disproves the exact upper subadditivity of Problem 35 and also shows in general why such subadditivity would imply \(0\le U_F\le2\) in the exterior.