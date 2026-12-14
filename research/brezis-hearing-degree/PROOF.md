# One cannot hear the winding number at positive Hölder regularity

Research draft. This is about equality at *every* Fourier coefficient modulus, not about failure of a universal summation process.

Let $\mathbb T=\mathbb R/(2\pi\mathbb Z)$, with $\widehat f(n)=\int f(t)e^{-int}\,dt/(2\pi)$.

**Theorem.** There exists an $f\in C^{0,1/14}(\mathbb T;S^1)$ with winding number one such that
$$
 |\widehat f(n)|=|\widehat f(-n)|\qquad(n\in\mathbb Z).
$$
Consequently $f$ and $\overline f$ have identical Fourier moduli and winding numbers $1$ and $-1$. The same example belongs to $W^{1/p,p}$ for every $p>14$, since the integrand in the difference-quotient seminorm is $O(|x-y|^{p/14-2})$ locally.

[Bourgain and Kozma (2007)](https://ems.press/content/serial-article-files/31604#page=3) proved non-determination for continuous maps. We use their broad strategy of correcting nearly unimodular polynomials by high frequencies while preserving the spectral constraint, but with a deterministic chirped correction. The theorem gives a negative answer to the same-regularity part of [Brezis, Open Problem 5.5](https://ems.press/content/serial-article-files/40170#page=17) for $0<\alpha\le1/14$ and $p>14$, **not** throughout the open range and not for the mixed-regularity question. [Cieszyński](https://arxiv.org/abs/2607.23598) and [Frank–Ivanisvili](https://arxiv.org/pdf/2607.25862#page=3) treat the different universal summation problem, No. 5.6; the latter explicitly distinguish the equal-moduli question. No coefficientwise choice of signs relating the two transforms is claimed.

## 1. Sampling a quadratic wave

Let $A$ be smooth and supported in a compact subinterval of an interval of length $<2\pi$ in $[-2\pi,4\pi]$. Let
$$
 \phi(y)=c+b y+\gamma y^2/2,\qquad \gamma\ne0
$$
be real. For $L\ge1$ define
$$
 C(n)=\frac{\exp(i\,\mathrm{sgn}(\gamma)\pi/4)}{\sqrt{2\pi L|\gamma|}}\,
       \exp\left(iL\left[c-\frac{(n/L-b)^2}{2\gamma}\right]\right)
       A\left(\frac{n/L-b}{\gamma}\right).
 \tag{1}
$$
This finitely supported sequence gives the uniform approximation
$$
 \left\|\sum_n C(n)e^{int}-\operatorname{Per}(A e^{iL\phi})\right\|_\infty
 \le C_\gamma L^{-1}\|A\|_{C^2(\mathbb R)},
 \tag{2}
$$
where $\operatorname{Per}$ sums translates by multiples of $2\pi$. The support in frequency is contained in $L\phi'(\mathrm{supp}\,A)$. Crucially, replacing $\phi$ by $-\phi$ and $A$ by $\pm A$ gives coefficients of **exactly equal modulus at the opposite indices**, even for complex $A$.

To prove (2), define $C(\xi)$ by the same formula on the real line. Its inverse integral $G(t)=\int_\mathbb R C(\xi)e^{i\xi t}\,d\xi$, after $\xi=L(b+\gamma y)$, is
$$
 G(t)=e^{iL\phi(t)}\sqrt{\frac{L|\gamma|}{2\pi}}\,
 e^{i\,\mathrm{sgn}(\gamma)\pi/4}
 \int_{\mathbb R}e^{-iL\gamma(y-t)^2/2}A(y)\,dy .
 \tag{3}
$$
By the Fresnel integral (or Gaussian damping followed by its limit), replacing $A(y)$ by $A(t)$ on the full line gives exactly $e^{iL\phi(t)}A(t)$. For the difference, take $u=|y-t|$ and combine the two signs. Then $B(u)=A(t+u)+A(t-u)-2A(t)$ satisfies
$$
 |B(u)|\le H u^2,\qquad |B'(u)|\le2H u,\qquad |B''(u)|\le2H,\qquad
 H=\|A''\|_\infty.
$$
Up to $U=(L|\gamma|)^{-1/2}$ the difference integral before the prefactor is $O(HU^3)$. On $[U,\infty)$ integrate twice by parts against the quadratic phase. Boundary terms at infinity vanish since $B$ is eventually constant. The terms at $U$ are
$O(HU/(L|\gamma|)+H/(U(L|\gamma|)^2))$ and the remaining integral is bounded by
$C H(L|\gamma|)^{-2}\int_U^\infty u^{-2}du$,
using $|((B/u)'/u)'|\le C H/u^2$. This proves the pointwise error $O_\gamma(H/L)$.

For $t$ at distance $D\ge1$ from the fixed interval $[-2\pi,4\pi]$, integrating (3) twice by parts directly gives $|G(t)|\le C_\gamma L^{-3/2} D^{-2}\|A\|_{C^2}$. Thus periodization costs only a fixed factor in the error. Since $C$ is smooth and compactly supported, Fourier inversion gives $\operatorname{Per}(G)=\sum_n C(n)e^{int}$, proving (2).

## 2. Correcting the modulus without losing spectral symmetry

Call a trigonometric polynomial $F$ balanced if $|\widehat F(n)|=|\widehat F(-n)|$ for every $n$. Suppose it has degree at most $M\ge1$ and
$$
 \delta\le1-|F|^2\le4\delta,\qquad 0<\delta\ll1 .
 \tag{4}
$$
We construct a balanced polynomial $P$ of degree at most $C_0 L$, for every sufficiently large $L\ge M+1$, such that
$$
 \|P-F\|_\infty\le C\sqrt\delta+C\sqrt\delta\,M^2/L,\qquad
 \big\|\,|P|-1\,\big\|_\infty\le C\big(\delta^4+\sqrt\delta\,M^2/L\big).
 \tag{5}
$$
All constants are absolute. The key is to expand an *exact* unit-modulus correction into finitely many signed local waves up to a small remainder, then apply (1) separately on disjoint frequency bands.

Take three open arcs $I_i$ with centers $c_i=2\pi i/3$ for $i=0,1,2$, each of radius $2\pi/5$. They cover the circle and have length $<\pi$. Each nonempty intersection is connected and has a common lift inside $[-2\pi,4\pi]$, on which the signed local coordinates $y_i=t-c_i$ modulo $2\pi$, $|y_i|<2\pi/5$, are affine of slope one. Fix real smooth functions $\chi_i$ supported compactly inside $I_i$, with $\sum_i\chi_i^2=1$.

Write $s=-\log |F|$. It is comparable to $\delta$, with $\|s^{(r)}\|_\infty\le C\delta M^r$ for $r=1,2$: apply Bernstein to $1-|F|^2$ of degree at most $2M$, then differentiate. Define $J_m$ by
$$
 e^{ib\sin u}=\sum_{m\in\mathbb Z}J_m(b)e^{imu}.
$$
These coefficients are real for real $b$, $J_{-m}=(-1)^m J_m$, $J_m(b)=O(b^{|m|})$ at zero and $J_0(b)=1-b^2/4+O(b^4)$, immediately from the exponential series. There is a smooth odd function $B$ near zero satisfying $-\log J_0(B(v))=v^2$ and $B(0)=0$, by inverting the analytic odd square root with derivative $1/2$. Set
$$
 b_i=B(\chi_i\sqrt s),\qquad
 \prod_i J_0(b_i)=e^{-s}=|F|.
$$
Then $\|b_i^{(r)}\|_\infty\le C\sqrt\delta M^r$ for $0\le r\le2$, by the bounds on $s$ including its lower bound.

For each $i$ let $a_i=20^i$ and choose local real phases
$$
 \psi_i= a_i(H_0 y_i+y_i^2/2),
$$
where $H_0$ is a sufficiently large fixed integer to be specified. The function
$$
 V(t)=\frac{F(t)}{|F(t)|}
      \exp\left(i\sum_i b_i(t)\sin(L\psi_i(t))\right)
$$
has modulus one and is within $C\sqrt\delta$ of $F$. A local term is understood as zero outside its arc. Expanding the exponential into its three Fourier series yields
$$
 V=F+\sum_{0<|k|_1\le7} A_k e^{iL\phi_k}+O(\delta^4),
 \quad
 A_k=\frac{F}{|F|}\prod_{i=0}^2 J_{k_i}(b_i),\qquad
 \phi_k=\sum_{i:k_i\ne0}k_i\psi_i .
 \tag{6}
$$
Here $k\in\mathbb Z^3$ and the error is uniform. Indeed, the zero mode is exactly $F$; a Fourier index with $|k|_1\ge8$ needs total Taylor order at least eight, and the Fourier $\ell^1$ norm of the combined order-$r$ term in the three angle variables is at most $(\sum_i |b_i|)^r/r!$. The nonconstant amplitudes are supported compactly inside the indicated intersection of arcs. Omit empty intersections. Their $C^2$ norms after lifting and extending by zero are at most $C\sqrt\delta M^2$, since one factor with $k_i\ne0$ contributes $O(\sqrt\delta M^r)$ through derivative order $r=2$, with the other factors and $F/|F|$ bounded by $C M^r$. Also
$$
 A_{-k}=(-1)^{\sum k_i}A_k,\qquad \phi_{-k}=-\phi_k
 \tag{7}
$$
using identical lifts.

On each lift the phase $\phi_k$ is quadratic of curvature $\gamma_k=\sum_i k_i a_i$. For $|k|_1\le7$ these integers are distinct: the difference digits have absolute value at most 14 and reduction successively modulo 20 forces them all to vanish if the weighted sum is zero. In particular $\gamma_k\ne0$ for $k\ne0$. The derivatives lie in
$$
 [H_0\gamma_k-D,H_0\gamma_k+D],\qquad D=7\cdot20^2\cdot2\pi/5 .
$$
Choose $H_0>2D+10$. After scaling by $L$ these bands are pairwise disjoint, and for $L\ge M+1$ they miss $[-M,M]$ when $k\ne0$. All are inside $[-C_0L,C_0L]$ for an absolute $C_0$.

Replace each wave in (6) by the finite polynomial (1), leaving the old term $F$ unchanged and omitting the error. Because of (7) and the band separation, the resulting $P$ is exactly balanced. The sum of the approximation errors is bounded by $C\sqrt\delta M^2/L$ by (2). This proves (5).

## 3. An initial balanced loop of nonzero winding

Let $m$ be a large integer. On the $2m$ consecutive half-periods of $\sin(mt)$, choose signs $\sigma_j$ summing to two. With $\sigma(t)$ the corresponding step function, the continuous map
$$
 W(t)=\cos(mt)+i\sigma(t)\sin(mt)
$$
has modulus one, Lipschitz constant at most $m$, and winding number one: each half-period contributes $\sigma_j\pi$ to the continuous change of argument. The frequency-$m$ portion of the real function $\sigma(t)\sin(mt)$ is precisely $m^{-1}\sin(mt)$, by integrating the sine and cosine products on each half-period. Thus
$$
 W_*(t)=W(t)-i m^{-1}\sin(mt)
$$
has real and imaginary parts with disjoint Fourier supports. They are real functions, so the moduli of the coefficients of $W_*$ are symmetric. Convolution by any real trigonometric polynomial preserves this property.

Use the nonnegative integral-one multiple $K_R$ of $(\sin(Rt/2)/\sin(t/2))^4$, $R=\lceil m^{7/4}\rceil$. It has degree $2(R-1)$ and $\int_{-\pi}^\pi t^2 K_R(t)\,dt/(2\pi)\le C/R^2$, by bounding the unnormalized kernel by $C\min(R^4,|t|^{-4})$ and its integral below by $cR^3$. Write $P_0=K_R*W_*$. The map $K_R*W$ is within $C m/R$ of $W$ and its modulus is at most one and at least $1-Cm^2/R^2$ by taking its real projection onto $W(t)$ and using $\operatorname{Re}(\overline{W(t)}W(t-y))=1-|W(t-y)-W(t)|^2/2$. Consequently $P_0$ has winding one by uniform closeness, and
$$
 \big\|\,|P_0|-1\,\big\|_\infty\le m^{-1}+C m^2/R^2 .
$$
With $\delta_0=20/m$, taking $m$ sufficiently large makes this at most $\delta_0/10$. Thus $F_0=(1-\delta_0)P_0$ satisfies (4) with $\delta_0$. For *any* fixed $\eta>0$ we may take $m$ so large that its degree is at most $\eta\delta_0^{-2}$.

## 4. Iteration

Choose $\eta>0$ small and require at a stage
$$
 M\le\eta\delta^{-2}.
$$
Set $\delta'=\delta^{7/2}$ and $L=\eta\delta^{-7}/(2C_0)$. For $\delta$ small this exceeds $M+1$. By (5) the new degree is at most $\eta(\delta')^{-2}$ and
$$
 \big\|\,|P|-1\,\big\|_\infty
 \le C\delta^4+2CC_0\eta\,\delta^{7/2}\le\delta'/10
$$
by fixing $\eta$ small enough and then $\delta_0$ small enough. Thus $F_{\rm new}=(1-\delta')P$ satisfies (4) with parameter $\delta'$: the modulus lies between $1-1.1\delta'$ and $1-0.9\delta'$. The change from $F$ is at most $C\sqrt\delta$, so the winding number is preserved by straight-line homotopy. The scaling preserves balance.

Starting with §3 gives $\delta_{j+1}=\delta_j^{7/2}$ and uniformly convergent balanced polynomials $F_j$ with limit $f$ of modulus one and winding one. Each coefficient converges, giving the asserted exact symmetry. For $X_j=\delta_j^{-7}$ the increment $F_{j+1}-F_j$ has sup norm at most $C X_j^{-1/14}$ and degree at most $C X_j$. Its oscillation over distance $u$ is bounded by
$$
 C X_j^{-1/14}\min(1,X_j u)
$$
by Bernstein. Since $X_{j+1}\ge2 X_j$, summing separately above and below $1/u$ proves the $C^{0,1/14}$ estimate, including the smooth initial term. $\square$
