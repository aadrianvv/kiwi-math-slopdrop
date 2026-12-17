# All-sample expected facet monotonicity near ellipsoids

Research note, 17 December 2026. **The theorem is restricted to a neighborhood of ellipsoids.** In dimension at least four it addresses a different face number from the all-dimensional vertex manuscript. It extends an all-n statement to a full C² neighborhood of ellipsoids, with an explicit C^{1,1} sufficient condition.

## 1. Statement and comparison to prior

Fix d≥2, put m=d−1, and set
\[
r^2=\frac{1}{1000d},\quad \alpha=\frac{r^2}{16},\quad \eta_d=\frac{\alpha}{1000d(d+1)}.
\]
Let h:R^d→R be continuously differentiable, h(0)=0, ∇h(0)=0 and Lip(∇h)≤η_d. For the convex body
\[
K=\{x:\Phi(x)=\tfrac12\|x\|^2+h(x)\le\tfrac12\}
\]
and its invertible affine images, the expected number of facets of the hull of n independent uniform points is strictly increasing for every n≥d+1. No symmetry of h is assumed. The class includes all convex bodies whose normalized radial function is sufficiently C²-close to one: use \(\Phi(x)=\|x\|^2/[2\rho(x/\|x\|)^2]\), set \(\Phi(0)=0\), and note that \(D^2(\Phi-\|x\|^2/2)\) off zero is homogeneous of degree zero and goes uniformly to zero with the C² perturbation. The gradient extends continuously to zero, so integrating along segments (split at zero if necessary) gives the Lipschitz bound. A non-C² example is \(h(x)=\frac{\eta}{2}(|x_d|-1/2)_+^2\) for 0<η≤η_d. Its derivative in the last variable is η-Lipschitz. The boundary has different second derivatives in the last coordinate across its two latitude seams, which can be seen by solving the positive first coordinate as a function of the last coordinate with the remaining coordinates zero. It is not an ellipsoid or an affine image of a ball.

Prior: [Devillers–Glisse–Goaoc–Moroz–Reitzner](https://arxiv.org/abs/1211.7020) establish exact planar and eventual higher-dimensional facet monotonicity under positive power asymptotics. [Beermann–Reitzner](https://arxiv.org/abs/1706.08342) and [Bonnet–Grote–Temesvari–Thäle–Turchi–Wespi](https://arxiv.org/abs/1703.02321) give all-n radial laws including balls and thus affine ellipsoids; the latter's Lemma 5 and Section 4, equation (7), make the sign-crossing comparison explicit under the radial scaling property (9). [Aiger](https://arxiv.org/abs/2612.05819) covers all convex K in d=3 by the vertex argument and Euler, not by normal-wise facet comparison. The present near-ball result uses the same BP criterion outside the radial class, but a first-moment simplex monotonicity argument and quantitative slice control replace their radial scaling. The separate directional decrement note shows this basic comparison cannot hold in every direction for arbitrary K, even symmetric.

## 2. First simplex moment and a radial derivative criterion

In an m-dimensional section S let J(S)=∫_{S^{m+1}} Δ(x_0,…,x_m) dx_0…dx_m, where Δ is the absolute simplex volume, and let F(S)=J(S)/|S|. For S⊂L, F(S)≤F(L), and F(aS)=a^{md}F(S). Homogeneity is direct. For monotonicity interpolate ν_s=1_S dx+s1_{L\setminus S}dx. Put M=ν_s(R^m) and let E be expectation for independent ν_s/M points. For each fixed x, the oriented cone identity and triangle inequality give
\[
\mathbb E\Delta(X_0,\dots,X_m)\le\sum_{i=0}^m\mathbb E\Delta(x,X_{\ne i}).
\]
Differentiating J(ν_s)/M gives M^{m−1} times the integral of the right side minus the left side over \(1_{L\setminus S}dx\), hence a nonnegative derivative. This proof includes nonstrict inclusions, and F is invariant under translations.

Fix a unit u and let S_t=K∩{x·u=t}, in affine (d−1)-coordinates, A(t)=|S_t|, W(t)=∫_{−∞}^t A(s)ds. Suppose in a height interval the sections are star-shaped about a fixed horizontal coordinate, with positive radii \(\rho(t,v)\), v on the unit sphere of u^\perp, and the radii and their height derivatives vary continuously. Use a(t)=sup_v ∂_t log ρ(t,v). Uniform first-order comparison of radial functions gives \(S_{t+b}\subset [1+b\,a(t)+o(b)]S_t\) in these common centered coordinates, for b→0+. Reverse inclusion with another uniform scaling gives local Lipschitz continuity of log F. The logarithmic derivative of F(S_t)/W(t)^m exists a.e. and is at most \(m[d\,a(t)-A(t)/W(t)]\). Thus the strict sufficient condition is
\[
d\,a(t)<A(t)/W(t).
\tag{1}
\]
We apply it on separate local intervals, each with its own fixed horizontal center; F does not depend on these translations. If sections decrease by inclusion instead, F/W^m decreases strictly since W'>0.

## 3. Tip control without any twice-differentiability assumption

Use η=Lip ∇h≤η_d. The global first-order Taylor remainder of Φ is between (1−η) and (1+η) times half the squared increment. It follows also that
\[
B_{R_-}\subset K\subset B_{R_+},\qquad R_-=(1+\eta)^{-1/2},\quad R_+=(1-\eta)^{-1/2}.
\]
Let p be the unique lower support point in direction u; strong convexity guarantees uniqueness and ∇Φ(p)=−κu with .98≤κ≤1.02 (because |p|∈[R_-,R_+] and |∇h(p)|≤η|p|). For every y∈u^\perp with |y|≤r, the lower boundary on the line p+y+su is \(s=g(y)\) with \(0\le g(y)\le2|y|^2\). Indeed Taylor gives Φ(p+y)≥1/2, gives Φ(p+y+2|y|²u)≤1/2, and over \(|y|\le r,0\le s\le2r^2\) we have
\[
|\partial_s\Phi(p+y+su)+\kappa|\le 2r^2+\eta(r+2r^2)<3r^2,\qquad
\|\nabla_y\Phi(p+y+su)\|\le2r.
\]
The first estimate uses y⊥u and the exact quadratic term; the second uses ∇_yΦ(p)=0. Thus the relevant function of s is strictly decreasing. The implicit graph is C¹ and \(\|\nabla g\|\le3r\).

For points X=p+y+g(y)u and Y=p+z+g(z)u, the global Taylor estimate and Φ(X)=Φ(Y)=1/2 show
\[
\frac{\lambda}{2}|z-y|^2
\le g(z)-g(y)-\nabla g(y)\cdot(z-y)
\le \frac{\Lambda}{2}|z-y|^2,\quad
\lambda=\frac{1-\eta}{\kappa+3r^2},\quad
\Lambda=\frac{(1+\eta)(1+9r^2)}{\kappa-3r^2}.
\]
Here \(-\partial_s\Phi(X)\) multiplies the middle expression, and \(|Y-X|^2\) lies between \(|y-z|^2\) and \((1+9r^2)|y-z|^2\). In particular \(\lambda>1/2\) and \(\Lambda/\lambda\le(1+3r^2)(1+9r^2)(1+7r^2)\le1+25r^2<1+1/(8d)\). Adding this Taylor inequality in the two orders on any ray through zero gives \( \lambda a\le\partial_a g(av)\le\Lambda a\), and integration gives \( \lambda a^2/2\le g(av)\le\Lambda a^2/2\).

For a depth \(0<s\le s_0=r^2/8\) above p, the section in tangent coordinates is exactly the sublevel \(\{g\le s\}\) inside the chart: within the disk this is the monotone implicit description, and any point outside the disk would give a point at its boundary on the segment from p with depth ≤s, contrary to \(g(y)\ge\lambda r^2/2>s_0\) there. Its radius \(\rho(s,v)\) has
\[
\frac{\lambda}{2\Lambda s}\le\partial_s\log\rho(s,v)\le\frac{\Lambda}{2\lambda s}.
\]
This follows from \(\partial_s\log\rho=(\rho\,\partial_\rho g)^{-1}\) and the two quadratic bounds. Integrating the lower bound on 0<x<s gives \(A(x)\le A(s)(x/s)^{m\lambda/(2\Lambda)}\) in depth coordinates. Hence \(A(s)/W(s)\ge[1+m\lambda/(2\Lambda)]/s\). The derivative criterion (1) now holds since
\[
1+\frac{m\lambda}{2\Lambda}-\frac{d\Lambda}{2\lambda}>\frac38.
\]
For the upper tip apply the same existence and sublevel description to −u; its sections decrease by inclusion as height in the original u direction increases. This proves strict decrease of F/W^m at both tips.

## 4. Explicit middle-band margin

For heights \(-1+\alpha\le t\le1-\alpha\) the point tu lies inside the inner ball. Use it as section center in horizontal coordinates. For each tangent direction v write the boundary as \(tu+\rho v\). The ball radii bound \(\rho^2\) within 2η of \(D_0=1-t^2\ge\alpha\); the differentiable implicit equation gives
\[
\partial_t\log\rho=-\frac{t+\partial_u h}{D},\quad
D=\rho(\rho+\partial_v h),\quad |D-D_0|\le5\eta,\quad D\ge D_0/2.
\]
Consequently its difference from \(a_0=-t/(1-t^2)\), the spherical derivative, is at most
\[
\frac{4\eta}{D_0}+\frac{10\eta |t|}{D_0^2}.
\tag{2}
\]
Here derivatives of h are evaluated at the indicated boundary, where |x|≤R_+≤1.01<2, so |\partial h|≤2η; in the product \(|\rho\partial_v h|\le3\eta\).

Write A_0,W_0 for unit-ball slice area and cap volume. The ball inclusions give
\[
A(t)/W(t)\ge e^{-3d\eta/\alpha} A_0(t)/W_0(t).
\tag{3}
\]
Indeed \(A(t)\ge(1-\eta/\alpha)^{m/2}A_0(t)\ge e^{-m\eta/\alpha}A_0(t)\). Also \(W(t)\le R_+^d W_0(t/R_+)\) and \(R_+^d\le e^{d\eta}\). For t≥0 the argument shift only decreases W_0. For t<0 it increases the height by at most η and the log derivative of W_0 at any s≥t in that short interval is ≤ d/(s+1)≤d/α. To check this upper bound, concavity of \(\sqrt{1-s^2}\) and its value zero at s=−1 give \(W_0(s)\ge A_0(s)(s+1)/d\). These inequalities prove (3).

For t<0, substituting v=1−s² in W_0(t)=∫_{−1}^t A_0(s)ds gives
\[
W_0(t)\le \frac{A_0(t)(1-t^2)}{(d+1)|t|}.
\]
Thus \(d a_0\le[d/(d+1)]A_0/W_0\) for t≤0 including t=0. Also \(A_0/W_0\ge1/(t+1)\ge1/D_0\) there since the lower spherical area is increasing. Dividing d times (2) by A_0/W_0, the error is at most \(4d\eta+10\eta/\alpha\). For η≤η_d, this error plus \(3d\eta/\alpha\) is less than \(1/(d+1)\), proving (1) by (3). For t≥2η, \(\partial_t\log\rho\le0\) directly. For the remaining \(0<t<2\eta\), \(A_0/W_0\ge(1-4\eta^2)^{m/2}/2\ge1/4\) (use the bounding cylinder for total volume and $(1-4\eta^2)^{m/2}\ge(1-4\eta^2)^m\ge1-4m\eta^2$), while \(d\,\partial_t\log\rho\le 5d\eta\) by \(D\ge D_0/2\) and the numerator. Equation (3) again gives (1). Finally the middle overlaps both tip neighborhoods because the heights of the support points differ from ±1 by at most η and \(s_0=2\alpha\). The cap ratio F/W^m decreases strictly over the entire interval of interior heights, for every u.

## 5. All-n conclusion

Put w=W(t)/|K|. To see the directional normalization, the two sides of an oriented sample hyperplane supply the factors $w^{n-d}$ and $(1-w)^{n-d}$. On integrating over opposite orientations they give equal integrals. The affine Blaschke–Petkantschin formula contributes $J(S_t)\,dt$; since $dw=A(t)\,dt/|K|$, this becomes a constant times $F(S_t)\,dw$. Thus, using $\binom nd\mathrm{B}(d,n-d+1)=1/d$, the n-dependent directional factor is \(\mathbb E R(B_n)\) where \(R(w)=F(S_{t(w)})/w^m\) and \(B_n\) is Beta(d,n−d+1). The latter is the dth smallest of n independent uniform [0,1] variables. Couple the nth and (n+1)st sample counts by adding one variable. Then \(B_{n+1}\le B_n\) surely and the inequality is strict with positive probability. Since R decreases strictly, the directional factor increases strictly; integration over u proves the theorem.
