# Power laws below exponent one for anisotropic Ornstein constants

Research draft. Proposed argument, not externally reviewed.

## Result and provenance

For positive integers $a,b,p,q$ with $p/a+q/b=1$, let
$$
 K_N=\sup_f
 \frac{\|\partial_x^p\partial_y^q f\|_1}
      {\|\partial_x^a f\|_1+\|\partial_y^b f\|_1}
$$
on the probability torus $\mathbb T^2=(\mathbb R/\mathbb Z)^2$, for trigonometric polynomials of degree at most $N$ in each variable and nonzero denominator. Constants may depend on the four orders. Any of the usual degree conventions gives the same order of growth.

**Theorem.** If at least one of $a,b$ is odd, then
$$
 \boxed{ K_N\asymp (\log N)^{\max(p/a,q/b)}. }
\tag{1}
$$
The same conclusion holds if all four orders are even and $p/a\ne q/b$. For example $(a,b;p,q)=(3,9;2,3)$ gives order $(\log N)^{2/3}$, and so does $(3,3;2,1)$. The theorem allows real or complex inputs, since the upper bounds apply separately to real and imaginary parts and the examples are real.

For the qualitative anisotropic non-inequality see [Kazaniecki–Stolyarov–Wojciechowski (2017)](https://msp.org/apde/2017/10-2/apde-v10-n2-p04-p.pdf). The frequency-cutoff problem here is a subfamily of [Kazaniecki and Wojciechowski, *Rev. Mat. Iberoam.* 40 (2024), 901–912, Theorem 2.1](https://ems.press/content/serial-article-files/47547#page=3), [preprint (2022)](https://arxiv.org/abs/2206.13666). Use weights $(b,a)$ and order the two endpoints by any positive integer weight vector not parallel to $(b,a)$. Their exponent, optimized between the two orders of the endpoints, is $\frac12\max(p/a,q/b)$. In the [discussion after Corollary 1.1](https://ems.press/content/serial-article-files/47547#page=2) they conjecture optimal exponent one. If taken for their general estimates, this fails even as a supremal exponent, unlike the basic $(2,2;1,1)$ problem, which is **outside** this theorem. The distinction is that here either the two denominator symbols have a nonreal ratio or their ratio determines the mixed symbol relative to the first denominator. Neither property holds in the basic mixed-second-derivative example.

We first prove the upper bound. Normalize derivatives by $(2\pi)^{-1}$ for convenience, so their Fourier symbols are $i\xi_j$; this changes constants only. Denote the normalized derivatives in denominator order and then numerator order by $A,B,W$; thus $A$ is the normalized $a$th derivative of $f$ in $x$, and similarly for $B,W$. Assume $f$ real and $\|A\|_1+\|B\|_1=1$. Put $\beta=q/b$. Away from the frequency axes,
$$
 c(\xi)=\frac{(i\xi_y)^b}{(i\xi_x)^a},\qquad
 w(\xi)=\frac{(i\xi_y)^q}{(i\xi_x)^{a-p}},\qquad
 \widehat B=c\,\widehat A,\quad \widehat W=w\,\widehat A,\quad |w|=|c|^\beta .
$$

## 1. An anisotropic smoothing kernel

Here are details on the positive semigroup used below. On $\mathbb R^2$ put
$$
 D_s(x,y)=(s^b x,s^a y),\qquad
 Q=a+b,\qquad d(x,y)=(x^{2a}+y^{2b})^{1/(2ab)} .
$$
Thus $d(D_s x)=s\,d(x)$, writing $x$ for a vector as well. Call a multiplier homogeneous if invariant under $D_s$ in frequency. There is a smooth positive function $\rho$ off zero, with $\rho(D_s \xi)=s\rho(\xi)$, such that the inverse Fourier transform $P_t$ of $e^{-t\rho}$ is a probability kernel with
$$
 P_t(x)\asymp t^{-Q}(1+d(x)/t)^{-Q-1}.
\tag{2}
$$
For any homogeneous multiplier $g$ smooth off zero, the inverse transform of
$$
 g(\xi)(e^{-t\rho/4}-e^{-3t\rho/4})
\tag{3}
$$
is bounded in absolute value by $C_g$ times the same expression on the right of (2). The bound is uniform given uniform smooth bounds on a fixed closed annulus about $d=1$.

Indeed set
$$
 \rho(\xi)=\int_{\mathbb R^2}(1-\cos(2\pi x\cdot\xi))d(x)^{-Q-1}\,dx .
$$
The integral converges since $|x|=O(d(x))$ at zero and the volume of a $d$-ball of radius $s$ is a constant times $s^Q$. Change of variables proves homogeneity and $\rho\asymp d$ follows by positivity and compactness. Smoothness off zero follows by splitting the integral with a smooth cutoff at $d=1$. Near zero the cosine difference and its derivatives are integrable (the first derivative also has second-order vanishing in $x$). Away from zero, the Fourier transform of the cut-off density is smooth off zero by repeated integrations by parts: each derivative in a coordinate gains a power at least one of $d(x)^{-1}$, whereas multiplication by coordinates costs fixed powers. This argument may equivalently be made distributionally.

It suffices to prove the kernel bounds for $t=1$. At high frequency the symbols and their derivatives decrease rapidly. At low frequency subtract a smooth compact cutoff equal to one near zero from $e^{-\rho}$, and subtract nothing from (3). On dyadic annuli $d(\xi)\asymp s\le1$ the remaining symbols after rescaling by $D_s$ are $O(s)$ with every fixed number of derivatives. The inverse annular kernels therefore have bound
$C_M s^{Q+1}(1+|D_s x|)^{-M}$ by integration by parts. Since $|D_s x|\gtrsim s\,d(x)$ when $s\,d(x)\ge1$, summation gives the required upper bounds.

For positivity, truncating the symmetric density $d(x)^{-Q-1}$ away from zero gives a finite measure $\nu$, and
$e^{-\nu(\mathbb R^2)}\sum_{j\ge0}\nu^{*j}/j!$
is a probability measure with the corresponding exponential Fourier transform. Passing to the limit by continuity at zero gives a probability measure, with density $P_1$ by Fourier inversion. For the lower bound split off from the original density the integrable density $v=(1+d)^{-Q-1}$. The remainder gives a probability measure $\pi$ in the same way, and the term $j=1$ for $v$ gives $P_1\ge e^{-\int v}\pi*v$. On a fixed compact set carrying positive $\pi$ mass, $1+d(x-y)\le C(1+d(x))$ for all translation vectors $y$ in that set, proving the lower bound. Dilation yields (2)–(3).

For a fixed $0<r\le1$ we will replace $\xi$ by $\zeta=(\xi_x,\xi_y/r^{1/b})$ in all these multipliers and periodize the corresponding kernels on the torus. By the same linear change of variables in numerator and majorant, then positive periodization, we have a positive probability convolution semigroup $P_t^r$ on the torus with symbol $e^{-t\rho(\zeta)}$, and
$$
 P_{t/4}^r\le C P_{3t/4}^r,\qquad
 \left|\mathcal F^{-1}_{\mathbb T^2}
 [g(\zeta)(e^{-t\rho(\zeta)/4}-e^{-3t\rho(\zeta)/4})]\right|
 \le C_g P_{3t/4}^r .
\tag{4}
$$
The symbol in the second estimate is set to zero at zero. Periodization is justified by integrability and the Fourier coefficient formula.

## 2. One angular cone

Let $\chi\in C_c^\infty(1/2,2)$ give a partition $\sum_{r\in2^{\mathbb Z}}\chi(t/r)=1$ on $t>0$. For dyadic $0<r\le1$ define the cone operator
$$
 T_r:\quad m_r(\xi)=r^{-\beta}w(\xi)\chi(|c(\xi)|/r),
$$
with multiplier zero on the axes. This is a fixed smooth homogeneous multiplier in $\zeta$ since $c(\xi)=r c(\zeta)$ and $w(\xi)=r^\beta w(\zeta)$. We show, writing $L=\log(2N)$, that
$$
 \|T_r A\|_1\le C\min\{L,\sqrt{L/r}\}.
\tag{5}
$$
We need only $r\ge N^{-a}/2$, as smaller cones do not meet the spectrum off the axes.

We use the following elementary structure. If $a,b$ are both odd, $p+q$ is odd by $bp+aq=ab$, so $w$ is real with sign determined by $c$: the parity of $a-p$ equals that of $q$, and the sign of $\xi_y/\xi_x$ is determined by $c$. If all four are even the signs are fixed. In both situations
$$
 m_r(\xi)=M(c(\xi)/r)
$$
for a fixed smooth real function $M$ supported in $1/2<|v|<2$. In contrast, if $a,b$ have opposite parity, $c$ is purely imaginary. In this last case set $M=0$; no scalar representation is asserted. For real vectors $U=(X,Y)$ put
$$
 \Phi_r(U)=X M(Y/(r X)),\qquad \Phi_r(0,Y)=0.
$$
Write $P_t=P_t^r$ for the rest of the estimate, $U=(A,B)$ and $U_t=P_t U$.

For a **fixed** real vector $U_*=(X_*,Y_*)$ define $c_*=Y_*/X_*$, taking it infinite if $X_*=0\ne Y_*$ and zero for the zero vector. Choose a dyadic $s\in[r,1]$ as follows:
- if $|c_*|\le4r$, use $s=r$;
- otherwise if $|c_*|\le1$, use $s\le |c_*|<2s$;
- in the remaining case use $s=1$.

Write $U^s=(X,Y/s)$ for rescaling in the second coordinate. There is a unit vector $\ell$ perpendicular to $U_*^s$ such that with $\lambda=M(c_*/r)$ (zero at infinity)
$$
 \begin{split}
 |\Phi_r(U)-\lambda X|&\le C|\ell\cdot U^s| \quad\text{for all real }U=(X,Y),\\
 (T_r-\lambda I)A&=g(\zeta)(D)\big[\ell\cdot(A,B/s)\big],
 \end{split}
\tag{6}
$$
where the notation on the right denotes the multiplier with symbol $g(\zeta)$, with uniform smooth bounds as in (4). Here the second identity uses the Fourier relation between the two derivatives. In addition
$$
 |U_*^s|\le C(|X_*|+|Y_*|).
\tag{7}
$$

To check (6), if $|c_*|\le4r$, take $\ell$ proportional to $(-c_*/r,1)$. The first inequality is the Lipschitz bound for $M$. In the real-ratio case divide $M(c(\zeta))-M(c_*/r)$ by $c(\zeta)-c_*/r$, including the bounded normalization factor of $\ell$. This divided difference is uniformly smooth on compact ratio sets; near $\zeta_x=0$ use the smooth reciprocal $1/c(\zeta)$ to extend it by zero. In the imaginary-ratio case divide $m_r$ by the same denominator on its support, where the modulus of that denominator is at least $1/2$, and use zero off the support. If $|c_*|>4r$, $\lambda=0$ and take $\ell$ proportional to $(1,-s/c_*)$, allowing $1/c_*=0$. On the active cone $|c/c_*|\le1/2$ and the division is by $1-c/c_*$ up to the bounded normalization. This proves both inequalities there; the scalar one uses $|Y/(X c_*)|\le1/2$ wherever $\Phi_r(U)\ne0$. At an axis the multiplier identity follows by the indicated extensions and the vanishing of the appropriate pure derivative symbol. The origin contributes nothing. Formula (7) follows from the cases defining $s$.

## 3. Telescoping the angular error

At each $x$ and time $t$ use (6) with $U_*=U_t(x)$, freezing $\lambda,\ell,s$ at that point. With $U^s_\tau=P_\tau(A,B/s)$ put
$$
 \Delta_{t,s}(x)=P_{3t/4}|U^s_{t/4}|(x)-|U^s_t(x)|\ge0 .
$$
For any fixed $s$ this is a nonnegative difference by Jensen and the semigroup law. Equations (4), (6) give
$$
 \begin{aligned}
 &\left|(P_{t/2}-P_t)T_r A(x)-
    \big[\Phi_r(U_{t/2}(x))-\Phi_r(U_t(x))\big]\right|\\
 &\hspace{22mm}\le C P_{3t/4}|\ell\cdot U^s_{t/4}|(x)\\
 &\hspace{22mm}\le C\left(\sqrt{(|A_t(x)|+|B_t(x)|)\Delta_{t,s}(x)}
                         +\Delta_{t,s}(x)\right).
 \end{aligned}
\tag{8}
$$
For the first inequality subtract $\lambda(P_{t/2}-P_t)A(x)$ from both differences. The linear part uses (3) after factoring out $P_{t/4}$, and the nonlinear part vanishes at the parent and is bounded at the child by (6) and $P_{t/4}\le C P_{3t/4}$. For the second inequality average with the probability kernel $P_{3t/4}$. If a random vector $Z$ has mean $D$ perpendicular to the unit vector $\ell$, choose a unit vector $e\perp\ell$ with $e\cdot D=|D|$. Then
$$
 (\mathbb E|\ell\cdot Z|)^2
 \le 2\mathbb E|Z|\,(\mathbb E|Z|-|D|)
$$
by $|\ell\cdot Z|^2\le2|Z|(|Z|-e\cdot Z)$ and Cauchy–Schwarz. Here $D=U^s_t(x)$; use (7).

Take dyadic $t_j=2^{-j}$, $0\le j\le J$, where $J=O(L)$ is large enough that
$\|T_r A-P_{t_J}T_r A\|_1\le C$.
Indeed all active coefficients of $T_r A$ are bounded by a constant, there are $O(N^2)$ of them, and $\sup\rho(\zeta)$ there is bounded by a fixed power of $2N$ since $r\ge N^{-a}/2$. At the coarse end $\|P_1 T_r A\|_1\le C$ by summing $C e^{-c d(\xi)}$ on the nonzero lattice. The crude estimate $O(L)$ in (5) follows now from (4) applied to each band and $\|A\|_1\le1$.

For the other estimate note that for each fixed $s$,
$$
 \sum_{j=0}^{J-1}\int \Delta_{t_j,s}
  =\sum_{j=0}^{J-1}(\|U^s_{t_{j+2}}\|_1-\|U^s_{t_j}\|_1)
  \le 2/s .
$$
Even with $s$ depending on $j,x$, the total cost is therefore at most $C/r$, by nonnegativity and summation over the dyadic $s\in[r,1]$. Sum (8), applying Cauchy–Schwarz in space and time, and telescope the $\Phi_r$ terms, whose endpoints have bounded $L^1$ norm since $|\Phi_r(X,Y)|\le C|X|$. This gives
$\|T_r A\|_1\le C(1+\sqrt{L/r}+1/r)$.
For $r\ge1/L$ this proves (5); otherwise use the crude estimate.

## 4. Summing the cones

The part of $W$ with dyadic $r\le1$ is $\sum_{r\le1}r^\beta T_r A$, of norm at most
$$
 C\left(\sum_{r<1/L} L r^\beta+
         \sum_{1/L\le r\le1}\sqrt L\, r^{\beta-1/2}\right).
$$
This is $O(L^{1-\beta})$ for $\beta<1/2$ and $O(\sqrt L)$ for $\beta>1/2$. For dyadic $r>1$ exchange $x,y$ and their derivative orders, use the cutoff $\chi(1/t)$ and replace $\beta$ by $1-\beta$. The axes have zero mixed symbol. The two bounds give the upper estimate in (1). The balanced case would require $a,b$ both even; at equality of fractions this summation alone has a logarithmic loss.

## 5. Lower bound with fixed geometric frequency gaps

We give details because simply allowing the gaps to grow polynomially with the number of stages would lose a power of $\log\log N$. Swap coordinates to assume $\beta=q/b<1/2$.

Let $P$ be a fixed nonconstant nonnegative trigonometric polynomial of mean one on the circle such that $\sqrt P$ is also a trigonometric polynomial. For example take a normalized $(1+\cos 2\pi x)^2$. Write $\lambda=\int\sqrt P<1$. Put $h=P-1$ and let $g$ be the nonzero real trigonometric polynomial with Fourier coefficients
$$
 \widehat g(l)=(il)^{q-(a-p)}\widehat h(l)\quad(l\ne0),
 \qquad \widehat g(0)=0.
$$
Take $m$ stages, $M=\lceil m^{1/a}\rceil$, and integer constants $K,R$ to be chosen large, independently of $m$. Let
$$
 X_j=M R^{bj},\qquad Y_j= R^{aj},\qquad
 \epsilon_j=1_{K\mid j},\qquad
 w_j=X_j x+\epsilon_j Y_j y,\qquad
 P_j=\prod_{i=1}^j P(w_i),\quad P_0=1 .
$$
For any fixed bounded degree in the individual $w_i$, products of functions of those variables integrate as if independent once $R$ is large enough: expand the product in Fourier series and compare the largest nonzero $x$ frequency $l_j X_j$ to the sum of all earlier ones. We use this only for trigonometric polynomials from the fixed family above, including their indicated products. In particular $\int P_j=1$ and
$$
 \int\sqrt{P_{i-1}P_{j-1}}=\lambda^{j-i}\quad(i<j).
\tag{9}
$$

Prescribe $A=P_m-1=\sum_{j=1}^m h(w_j)P_{j-1}$. Its Fourier support avoids $\xi_x=0$ by the same frequency separation, so we can take the real polynomial $f$ obtained by division by $(i\xi_x)^a$ there. Thus $\|A\|_1\le2$. We verify
$$
 \|B\|_1\le C m M^{-a},\qquad
 \left\|W-M^{-(a-p)}\sum_{\epsilon_j=1}g(w_j)P_{j-1}\right\|_1
 \le C m M^{-(a-p)} R^{-1}.
\tag{10}
$$
Here $C$ may depend on the fixed $P$ and orders but not on $R,K,m$ for sufficiently large $R$.

For a nonzero frequency $l$ of $h$, demodulate $e^{2\pi i l w_j}P_{j-1}$. On the remaining frequencies $(u,v)$ of $P_{j-1}$ we have
$$
 |u|\le C X_j R^{-b},\qquad |v|\le C Y_j R^{-a}.
$$
The multiplier for $W$ on this term, in variables $s=u/X_j$, $t=v/Y_j$, is
$$
 M^{-(a-p)}\frac{(i(l\epsilon_j+t))^q}{(i(l+s))^{a-p}},
$$
because $aq=b(a-p)$. Its value at $s=t=0$ is precisely the carrier multiplier of (10), zero when $\epsilon_j=0$. The error acts on $P_{j-1}$ with $L^1$ norm at most $C M^{-(a-p)}R^{-1}$: after putting $s=R^{-b}s'$, $t=R^{-a}t'$ and cutting off smoothly on a fixed box containing the rescaled spectrum, the symbol difference is $O(R^{-1})$ in every fixed smooth norm apart from the prefactor. Its Euclidean inverse transform has $L^1$ norm of the same order by integration by parts, unchanged under independent positive dilations, and periodization gives the torus operator bound. Use $\|P_{j-1}\|_1=1$. The argument for $B$ uses the powers $b,a$ in place of $q,a-p$, with prefactor $M^{-a}$; even without subtracting its constant term its norm per stage is $O(M^{-a})$. Summing the finitely many $l$ and all $j$ proves (10).

Finally put $Z_j=g(w_j)P_{j-1}$ on active stages. We have
$$
 \|Z_j\|_1\ge \frac{\int g^2}{\|g\|_\infty}=:c_0>0,\qquad
 \int\sqrt{|Z_i Z_j|}\le \|g\|_\infty\lambda^{j-i}\quad(i<j),
$$
using finite-degree separation and (9). Pointwise,
$$
 \left|\sum_j Z_j\right|
 \ge\sum_j|Z_j|-2\sum_{i<j}\sqrt{|Z_i Z_j|},
$$
for example by separating positive and negative entries. Choose $K$ so that $2\|g\|_\infty\lambda^K/(1-\lambda^K)<c_0/2$. The norm of the sum is then at least $(c_0/2)\lfloor m/K\rfloor$. Next take $R$ sufficiently large in terms of these fixed data to absorb the error in (10). For large $m$ the mixed norm is at least
$c m M^{-(a-p)}\gtrsim m^{1-\beta}$,
whereas the two pure norms are bounded above by a constant. The degree is at most $C M R^{\max(a,b)m}$, so for $m=\lfloor c'\log N\rfloor$ with small $c'>0$ these are admissible examples. This proves (1). $\square$
