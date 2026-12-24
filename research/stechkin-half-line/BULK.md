# The bulk equivalent for the half-line Landau–Kolmogorov constants

Research draft, 14 December 2026. Companion to [the uniform order theorem](PROOF.md); equation numbers prefixed by M refer to that note.

## 1. Statement

For real bounded $f$ on $[0,\infty)$ with $f^{(n-1)}$ Lipschitz, write
$$
 C_{n,k}=\sup\{|f^{(k)}(0)|:\ \|f\|_\infty,\|f^{(n)}\|_\infty\le1\},
 \qquad 1\le k<n.
$$
This is the optimal constant in (M1), as explained in §2 there. Stechkin's order questions are treated in the main note. Here we go beyond order bounds to a ratio asymptotic when $k/n$ stays in a compact subinterval of $(0,1)$.

Put
$$
 J(x)=\int_0^x\log\cot(\pi t/2)\,dt,\qquad
 \rho(u)=\frac{1}{\pi u}\log\left|\frac{1+u}{1-u}\right|,
$$
$$
 B(u)=\sqrt{2\pi|\rho'(u)|}
 \begin{cases}
  2/\pi,&0<|u|<1,\\
  1/2,&|u|>1 .
 \end{cases}
$$
For $0<\alpha<1$ let $L=\cot(\pi\alpha/2)$, $d\mu_L(u)=L\,du/(\pi(L^2+u^2))$ and define
$$
 D(\alpha)=\frac{L}{\sqrt{2\sin(\pi\alpha)}}
 \exp\left(\int_{\mathbb R}\log B(u)\,d\mu_L(u)\right).
$$
The values at $u=0,\pm1$ are immaterial, and the logarithm of $B$ is absolutely integrable against this measure.

**Theorem.** If $n\to\infty$ and $k/n\to\alpha\in(0,1)$, then
$$
 C_{n,k}\sim D(\alpha)e^{nJ(k/n)}.
 \tag{1}
$$
Equivalently one can use $D(k/n)$ with a relative error tending to zero uniformly on compact subintervals. Also, with $\mathcal G$ Catalan's constant,
$$
 \max_{1\le k<n}C_{n,k}\sim D(1/2)e^{2\mathcal G n/\pi}.
$$
Indeed $D$ is continuous, and by the uniform order theorem (M2) every maximizing index has $k/n\to1/2$. Rounding $n/2$ to a nearest integer costs $o(1)$ in the exponent.

The two constants $2/\pi$ and $1/2$ in $B$ have different origins. One comes from the first Fourier coefficient of a square wave. The other is the coefficient of a cosine: on that branch the higher harmonics are ruled out by the support of an inverse Fourier transform. In the reverse direction we have to realize the extra harmonics on the square-wave branch while respecting exactly the constraint that the two bounded functions be related by $n$ differentiations.

## 2. The endpoint jet and its boundary values

Retain $p,b_j,\lambda=b_{k+1}/b_k,q=n-1-k$ and $\phi$ of (M3)–(M6), all depending on $n$. Thus $\lambda\to L$, $b_q=b_{k+1}$, and $p(iu)=\sqrt{1+u^{2n}}\,e^{i\phi(u)}$. The product in §2 of the main note gives
$$
 b_k\sim\frac{1}{\sqrt{2n\sin(\pi\alpha)}}e^{nJ(k/n)} .
 \tag{2}
$$
In detail, set $x=k/n$ and $E(t)=\log(t\cot(\pi t/2))$, smooth up to $0$ on any $[0,b]$ with $b<1$. In $\log(b_k\cos(\pi x/2))$, the sum of $E(j/n)$ over $1\le j\le k$ differs from $n\int_0^x E$ by $(E(x)-E(0))/2+o(1)$, and the sum of $-\log(j/n)$ differs from its corresponding integral by $-\frac12\log(2\pi k)+o(1)$. This proves (2).

Let $f_n$ be any admissible real functions and $g_n=f_n^{(n)}$. We also allow a common fixed norm bound, with both norms $\le1+o(1)$ when applying the sharp bounds below. Put
$$
 P_n(s)=\sum_{j=0}^{n-1}f_n^{(j)}(0)s^{n-1-j},\qquad
 A_n(z)=\frac{P_n(-z)}{\sqrt n\,p(z)} .
$$
These rational functions are analytic on the closed right half-plane, decay at infinity for fixed $n$, and are locally uniformly bounded in the **open** right half-plane by (M11). We claim
$$
 \frac{(-1)^q f_n^{(k)}(0)}{\sqrt n\, b_q}=A_n(L)+o(1).
 \tag{3}
$$
To extract $[z^q]P_n(-z)$ on $|z|=\lambda$, the part $|\operatorname{Re}z|<\lambda/2$ is negligible by the small-circle sub-mean bound in §5 of the main note: here $m\asymp n$, $\Psi(\lambda)\asymp\sqrt n$, so its exponential decay beats every polynomial loss. On $\operatorname{Re}z\le-\lambda/2$, the Laplace identity in that section directly gives $|P_n(-z)|\lesssim 1+\lambda^n$, exponentially small relative to $p(\lambda)$ by the positive quadratic factors (a positive fraction have middle coefficient at least one, and $\lambda$ stays in a compact positive interval). On the right arc $\operatorname{Re}z\ge\lambda/2$, replace $A_n(z)$ by $A_n(\lambda)$ in $P_n(-z)=\sqrt n\,p(z)A_n(z)$. Bounded first derivatives on a compact set give an error in the normalized coefficient at most
$$
 C\frac{p(\lambda)}{b_q\lambda^q}
 \int_{-\pi/3}^{\pi/3}|\gamma|e^{-cn\gamma^2}\,d\gamma=O(n^{-1/2})
$$
by (M12). The remaining arcs for $p$ itself are exponentially negligible by the same estimate. Replacing $A_n(\lambda)$ by $A_n(L)$ costs $o(1)$, proving (3).

Extend $f_n,g_n$ by zero to the negative half-line. With $\widehat v(u)=\int e^{-iut}v(t)\,dt$, in tempered distributions we have
$$
 A_n(iu)=\frac{(-iu)^n\widehat f_n(-u)-\widehat g_n(-u)}{\sqrt n\,p(iu)} .
 \tag{4}
$$
This follows by distributional differentiation of the zero extension, with the endpoint terms giving $P_n$. Below test-function pairings are bilinear, with measure $du$.

Here are bounds ensuring that local weak limits of (4) determine $A_n$ inside as well. A test $\chi$ supported on a piece of length $O(h)$ with $|\chi|+h|\chi'|\le M$ has pairing bounded by $C/\sqrt n$ times the sum of the inverse-transform $L^1$ norms of $\chi(u)(iu)^a/p(iu)$ for $a=0,n$. Thus (M6), (M9) and the amplitude bounds following (M9) give the following estimates:
* On $U\le |u|\le2U$, $U\ge 2$, use $h=U$ and oscillation of $\phi'$ at most $Cn/U^2$. The bound is $CM(n^{-1/2}+U^{-1/2})$.
* On $|u|\le\epsilon\le1/4$ use $h=\epsilon$ and oscillation $O(n\epsilon^2)$, getting $CM(n^{-1/2}+\epsilon^{3/2})$.
* On $||u|-1|\le\epsilon\le1/4$ use $h=\epsilon$ in the test hypothesis. For $n\ge1/\epsilon$ split at dyadic distances $d$ down to $1/n$, including a final piece of that width, as in §4 of the main note. On each piece the oscillation is $O(n)$ and after cutting off we have the same amplitude bound with scale $d$ up to a fixed factor. This costs $CM\sum_d\sqrt d\lesssim M\sqrt\epsilon$.

On fixed compact intervals away from the exceptional points the pairings are uniformly bounded by the test $C^1$ norm, also by (M9). In particular $A_n(i\cdot)$ are uniformly tempered: use a fixed central region with the preceding splits and dyadic shells out to infinity, so e.g. the seminorm $\sup (1+|u|)^3(|\chi|+|\chi'|)$ suffices, enlarging constants for finitely many $n$.

If along a subsequence the boundary values tend weakly on smooth compact tests away from $0,\pm1$ to $h(u)$ with $|h|\le B$, these estimates pass the convergence to tests $(z-iu)^{-1}$ for every $\operatorname{Re}z\ne0$. Indeed insert smooth cutoffs and let their exceptional widths go to zero and exterior radius to infinity; the shell bounds use $M=O_z(1/U)$ there. For each $n$ the full pairing converges absolutely by rational decay. The same tail conclusions hold for $h$ since $B\in L^1(\mathbb R)$, as also verified below. By Cauchy's formula the pairing divided by $2\pi$ is $A_n(z)$ for $\operatorname{Re}z>0$ and zero for $\operatorname{Re}z<0$. Subtract the formula at $-\bar z$ to obtain the analytic limit
$$
 A(x+iy)=\lim A_n(x+iy)
 =\frac1\pi\int_{\mathbb R}\frac{x h(u)}{x^2+(y-u)^2}\,du,\qquad x>0 .
 \tag{5}
$$
Analyticity follows also from the limiting Cauchy integral.

## 3. Stationary phase and the sharp upper bound

Define the odd phase
$$
 \Phi(u)=\frac1\pi\int_{-\pi/2}^{\pi/2}\arg(iu+e^{iv})\,dv
$$
using the right half-plane argument on the open interval. Away from $\pm1$, differentiation and the substitution $x=\sin v$ give $\Phi'(u)=\rho(u)$, with $\rho(0)=2/\pi$. The midpoint rule in the product defining $p$ gives
$$
 \phi(u)=n\Phi(u)+O_{C^j}(n^{-1})
 \tag{6}
$$
on each fixed compact set off $\pm1$ for every fixed $j$: the arguments and all required derivatives are smooth there up to the integration endpoints. On each of the two positive branches
$$
 I_-=(0,1),\qquad I_+=(1,\infty)
$$
the function $\rho$ is strictly monotone, increasing on $I_-$ and decreasing on $I_+$, with $\rho'$ nonzero. This follows from the power series for the logarithm in $u$ or $1/u$. Also $|\rho'(u)|$ is comparable to $u$ at $0^+$, $|u-1|^{-1}$ at $1$ and $u^{-3}$ at infinity, proving the integrability assertions for $B$ and $\log B$. On either branch set
$$
 S=\rho(I),\qquad u=u(s)=\rho^{-1}(s)\ \text{on }I,\qquad
 \tau(s)=su(s)-\Phi(u(s)),\quad s\in S.
$$
We use branch indices when needed. In particular $\tau'(s)=u(s)>0$.

We spell out the version of stationary phase used here. For a smooth phase $F$ on an interval with $F''$ nowhere zero, and smooth amplitude $a$ supported on a compact subset of the interval,
$$
 \sqrt n\int e^{in(sv-F(v))}a(v)\,dv
 =
 \sqrt{2\pi}\,e^{in(sv_s-F(v_s))-i\pi\operatorname{sgn}F''/4}
 \frac{a(v_s)}{\sqrt{|F''(v_s)|}}+o(1),
 \qquad F'(v_s)=s .
 \tag{7}
$$
The leading term is zero in the absence of $v_s$. The error tends to zero both uniformly and in $L^1(ds)$, also for amplitudes converging smoothly on a common compact support (using the limit amplitude on the right). Indeed, outside a slightly larger compact range of stationary parameters, integration by parts repeatedly gives $O_N(\sqrt n\,[n(1+|s|)]^{-N})$. For stationary points in a fixed compact neighborhood of the support the change of variable
$$
 w=\operatorname{sgn}(v-v_s)
 \sqrt{2|F(v)-F(v_s)-s(v-v_s)|}
$$
reduces the phase to a signed quadratic, with derivative of the change at $v_s$ equal to $\sqrt{|F''(v_s)|}$ and uniformly smooth compact amplitudes. For such an amplitude $b$ the quadratic integral with factor $\sqrt n$ equals $\sqrt{2\pi}e^{\pm i\pi/4} b(0)+O(n^{-1})$: Fourier invert $b$, use the Gaussian integral with a vanishing damping, and bound $|e^{\mp i\xi^2/(2n)}-1|\le\xi^2/(2n)$. This proves (7).

Pass to a subsequence with fixed $n\bmod4$ and, on each $S$, simultaneous weak-star limits in $L^\infty(S)$
$$
 a_j(s)=\mathop{\rm w^*\!-\!lim} F_n(ns)e^{ijn\tau(s)},\qquad j\in\mathbb Z,\qquad
 F_n=
 \begin{cases}
 g_n,& I_-,\\
 f_n,& I_+ .
 \end{cases}
$$
Such extraction is possible by separability of $L^1$; the two branches have their own $a_j$. Reality gives $a_{-j}=\overline{a_j}$. For a smooth compact test $\chi$ on one branch, (4), (6) and (7) imply
$$
 \int A_n(iv)\chi(v)\,dv
 =
 \kappa_I\sqrt{2\pi}\,e^{-i\pi\operatorname{sgn}\rho'/4}
 \int_S F_n(ns)e^{in\tau(s)}
       \frac{\chi(u(s))}{\sqrt{|\rho'(u(s))|}}\,ds+o(1),
 \quad \kappa_-=-1,\quad \kappa_+=(-i)^n.
 \tag{8}
$$
In fact after writing the Fourier pairing with $t=ns$, the phase is $n(sv-\Phi(v))$. The phase error in (6) goes into the amplitude, as do the two absolute envelopes in (4), converging smoothly on the test support to $1$ for the indicated function and $0$ for the other. The $L^1$ error in (7) permits arbitrary bounded $F_n$. Thus after changing variables, the weak limit on this branch is
$$
 h(u)=\kappa_I\sqrt{2\pi|\rho'(u)|}\,e^{-i\pi\operatorname{sgn}\rho'/4}a_1(\rho(u)).
 \tag{9}
$$
On the negative branches it is given by conjugate reflection.

On the low branch $|a_1|\le 2/\pi$ a.e.: for fixed $\theta$ bound the real part after multiplication by $e^{i\theta}$ by $(1+o(1))|\cos(n\tau+\theta)|$, whose weak-star limit is the mean $2/\pi$ by $\tau'>0$ and periodic averaging. Use a countable dense set of $\theta$. Here and below periodic averaging against $L^1$ tests follows by changing variable to $\tau$ and using the Riemann–Lebesgue lemma for trigonometric polynomials, followed by uniform approximation.

**On the high branch, $a_j=0$ for every $j\ge2$.** Fix such a $j$, take $\chi\in C_c^\infty((j,\infty))$, and test $A_n(iv)$ against
$$
 \chi_n(v)=\chi(v)e^{in[\Phi(v)-j\Phi(v/j)]}.
$$
The derivative $\rho(v)-\rho(v/j)$ is strictly negative, uniformly on the test support. Hence the Fourier transform $\widehat\chi_n(t)$ and each of its fixed derivatives are $O_N((n+|t|)^{-N})$ on $t\ge-1$ for all large $n$, by repeated integration by parts. The inverse transform of $A_n(i\cdot)$ is supported in $[0,\infty)$ by partial fractions. In the pairing with that inverse transform one may therefore cut $\widehat\chi_n$ off smoothly to zero on $t\le-1$, keeping it on a neighborhood of $[0,\infty)$. The result tends to zero in every Schwartz seminorm. By the uniform tempered bound from §2 the pairing tends to zero.

On the other hand applying (4) and (7) now uses phase $sv-j\Phi(v/j)$, stationary point $v=j u(s)$ and second derivative there $-\rho'(u(s))/j$. Consequently the right side of (8) now has $e^{ijn\tau(s)}$ and $\sqrt j\,\chi(j u(s))$ in place of $e^{in\tau(s)}$ and $\chi(u(s))$. Since $\chi$ is arbitrary this proves the assertion, independently for each $j$.

To deduce $|a_1|\le1/2$ on that branch, multiply $|F_n(ns)|\le1+o(1)$ by the nonnegative Fejér kernel
$$
 K_J(n\tau(s)+\theta)=
 \sum_{|j|\le J}\left(1-\frac{|j|}{J+1}\right)e^{ij(n\tau(s)+\theta)} .
$$
The two signed inequalities give in the weak limit
$$
 |a_0(s)+2(1-1/(J+1))\operatorname{Re}(e^{i\theta}a_1(s))|\le1 .
$$
Again use countably many angles and let $J\to\infty$. This proves the improved bound, so (9) yields $|h|\le B$ on the full line.

Finally (5) gives
$$
 |A(L)|\le\exp\int\log B\,d\mu_L.
 \tag{10}
$$
To see this, compose with the Cayley map $\zeta\mapsto L(1-\zeta)/(1+\zeta)$. The Poisson integral becomes the disc Poisson integral of the pulled-back boundary function (by substitution); its boundary $L^1$ norm with normalized arclength is $\int|h|\,d\mu_L$. The resulting analytic function has uniformly bounded radial $L^1$ means and radial limits a.e. equal to the boundary function. Apply Jensen's inequality for the subharmonic logarithm on circles and let radii increase to one: the positive logarithmic parts are uniformly integrable by the $L^1$ bound, and Fatou applies to the negative parts. This gives (10), including the trivial case $A(L)=0$. By (3), extraction along arbitrary subsequences proves
$$
 \limsup_{n\to\infty}\frac{C_{n,k}}{\sqrt n\,b_q}
 \le\exp\int\log B\,d\mu_L .
 \tag{11}
$$

## 4. An analytic filter with room for harmonics

Fix $\eta>0$. Let $T_J(\vartheta)=\sum_{|j|\le J}d_j e^{ij\vartheta}$ be the Fejér mean of $\operatorname{sgn}(\cos\vartheta)$, i.e. its convolution with $K_J$ using normalized arclength. Thus
$$
 |T_J|\le1,\qquad d_{-j}=d_j\in\mathbb R,\qquad d_0=0,\qquad
 d_1=\left(1-\frac1{J+1}\right)\frac2\pi.
$$
Choose $J$ large enough that $d_1>1/2$ and $|\log(1-1/(J+1))|<\eta/4$.

We construct
$$
 W(z)=W_0(z)\exp Q\left(\frac{1-z}{1+z}\right),
 \qquad W_0(z)=\frac{z(1+z^2)}{(1+z)^7},
 \tag{12}
$$
with a real-coefficient polynomial $Q$, such that
$$
 \log W(L)>\int \log B\,d\mu_L-\eta .
 \tag{13}
$$
For $u>0$, $u\ne1$ we impose
$$
 M(u):=\frac{|W(iu)|}{\sqrt{2\pi|\rho'(u)|}}
 \le
 \begin{cases}d_1,&u<1,\\1/2,&u>1,\end{cases}
 \tag{14}
$$
and require $\{u\in(0,1):M(u)\ge1/2\}$ to be a compact subset of
$$
 \mathcal O=(0,1)\setminus\{1/j:2\le j\le J\}.
$$
The filter has real symmetry $W(-iu)=\overline{W(iu)}$.

Here are details. Modify $B$ to an even upper envelope for $|W|$ by replacing $2/\pi$ by $d_1$ on the low branch, and further decreasing this constant smoothly to $1/2$ near the finitely many excluded reciprocal points and their negatives. Make the last neighborhoods so small that the additional integral loss in the logarithm is less than $\eta/4$. Call the resulting envelope $B_*$. The ratio $B_*/|W_0(iu)|$ tends to infinity at $0,\pm1$ and at infinity, and has absolutely integrable logarithm against $\mu_L$. Clip this ratio from above at a large constant, losing less than $\eta/4$ in integrated logarithm. Its logarithm is now continuous and even on the compactified line. Approximate it strictly from below with uniform error less than $\eta/4$ by the real part of $Q((1-iu)/(1+iu))$, by cosine-polynomial approximation on the circle. This proves (14) and the compactness requirement since $M$ tends to zero at both low endpoints. Also
$$
 \log W(L)=\int\log |W(iu)|\,d\mu_L .
$$
Indeed the exponential part is immediate by harmonicity, and $W_0$ in the disc coordinate $(1-z)/(1+z)$ is a polynomial up to a constant with all zeros on the circle. For each boundary linear factor the Poisson formula for its logarithm follows by moving the zero slightly outside and passing to the limit (the logarithmic singularity is integrable). This proves (13).

Use a smooth $0\le\beta\le1$ compactly supported in $\mathcal O$, equal to one on the low set $M\ge1/2$. For $0<u<1$ write
$$
 c(u)=\frac{e^{-i\pi/4}W(-iu)}{\sqrt{2\pi\rho'(u)}},\qquad
 c_j(u)=\beta(u)|c(u)|\frac{d_j}{d_1}
          \left(\frac{c(u)}{|c(u)|}\right)^j
 \quad(2\le j\le J).
 \tag{15}
$$
These $c_j$ are smooth and compactly supported in $\mathcal O$, since $c$ never vanishes inside $(0,1)$. For every $\vartheta$,
$$
 \left|2\operatorname{Re}\left(
 c(u)e^{i\vartheta}+\sum_{j=2}^J c_j(u)e^{ij\vartheta}\right)\right|\le1.
 \tag{16}
$$
Indeed the expression inside the absolute value is a convex combination, with weights $1-\beta,\beta$, of $2\operatorname{Re}(c e^{i\vartheta})$ and $|c|T_J(\vartheta+\arg c)/d_1$. The first is needed only when $|c|\le1/2$ and the second obeys the bound by (14).

## 5. Realization of the first harmonic

Use the decaying exponential sums $G,H$ of (M15). For a real integrable weight $w$ supported in $[0,\infty)$, continuous and zero at zero, define on $t\ge0$
$$
 f[w] (t)=(-1)^{n+1}\sqrt n\int w(y)H(t+y)\,dy,\qquad
 g[w] (t)=\sqrt n\int w(y)G(t+y)\,dy .
$$
Then $f[w]^{(n)}=g[w]$. For the weights below $\widehat w$ is integrable, so, exactly as in (M19),
$$
 \begin{aligned}
 g[w] (t)&=\frac{\sqrt n}{2\pi}\int e^{ivt}\frac{\widehat w(-v)}{p(iv)}\,dv,\\
 f[w] (t)&=(-1)^{n+1}\frac{\sqrt n}{2\pi}\int e^{ivt}\frac{(iv)^n\widehat w(-v)}{p(iv)}\,dv .
 \end{aligned}
 \tag{17}
$$
The constant subtracted in the transform of $H$ contributes $w(-t)=0$ even at $t=0$.

For the base pair $f^0,g^0$ use $\widehat w(v)=W(iv)$. The inverse transform is real, continuous, supported in $[0,\infty)$ and exponentially decreasing there: shift the inversion line right for negative times and to real part $-1/2$ for positive times, using $W(z)=O((1+|z|)^{-4})$ for $\operatorname{Re}z\ge-1/2$. In particular $w(0)=0$.

Uniformly for $s\ge0$ as $n\to\infty$ we have
$$
 \begin{aligned}
 g^0(ns)&=2\operatorname{Re}\left[c(u_-(s))e^{in\tau_-(s)}\right]+o(1),\\
 f^0(ns)&=2\operatorname{Re}\left[c_+(u_+(s))e^{in\tau_+(s)}\right]+o(1),\\
 c_+(u)&=\frac{(-1)^{n+1}i^n e^{i\pi/4}W(-iu)}
                    {\sqrt{2\pi|\rho'(u)|}},\quad u>1,
 \end{aligned}
 \tag{18}
$$
where each leading term is set to zero outside its branch image. In particular $\|f^0\|_\infty\le1+o(1)$. To justify uniformity, first insert smooth cutoffs to compact subsets of the two branches and their reflections. Formulas (6), (7) give (18) with those cutoffs in the leading terms; the other envelope on each branch tends to zero smoothly. The omitted ends cost arbitrarily little, as follows. On a dyadic interval of scale $U$ near zero, $W(-iv)$ has sup norm plus variation $O(U)$, and near infinity this is $O(U^{-4})$. Using monotonicity of the absolute envelopes and the second-derivative estimate from §6 of the main note with (M7), the costs after the $\sqrt n$ factor are $O(U^{1/2})$ and $O(U^{-5/2})$, respectively. Within $\epsilon$ of $|v|=1$ the amplitude has sup norm plus variation $O(\epsilon)$ because $W$ vanishes at $\pm i$. Where (M7) applies this costs $O(\epsilon)$, and the transition intervals of length $O(n^{-1/2})$ cost the same by length. These estimates allow smooth cutoffs of bounded variation, and the corresponding omitted leading terms are uniformly small by the estimates for $|\rho'|$. This proves (18).

## 6. Higher harmonics without changing the high branch

For each $2\le j\le J$ set, for $v>0$,
$$
 R_j(v)=e^{i\pi/4}\sqrt{\frac{2\pi\rho'(v/j)}{j}}\,c_j(v/j)
 \quad(0<v<j),
$$
zero elsewhere on the positive axis, and extend by conjugate reflection. This smooth amplitude has compact support away from $0,\pm1,\pm j$. By (7),
$$
 \frac{\sqrt n}{2\pi}\int e^{ivt-inj\Phi(v/j)}R_j(v)\,dv
 =
 2\operatorname{Re}\left[c_j(u_-(s))e^{ijn\tau_-(s)}\right]+o(1),
 \quad t=ns ,
 \tag{19}
$$
uniformly in $s\ge0$ with the same zero convention. We will realize the left side, up to uniform $o(1)$, as a last derivative, with the function itself uniformly $o(1)$.

Split $R_j$ into the portions supported on $|v|>1$ and $|v|<1$. The first portion is immediate: insert $(iv)^{-n}$ into the integral on that portion to define the function. It is real, smooth, exponentially small in sup norm since the support is separated from $|v|=1$, and its $n$th derivative is exactly the desired portion.

For the other portion $R_j^{\mathrm{lo}}$ put
$$
 w_{j,n}^*(y)=\frac1{2\pi}\int e^{-ivy+in[\Phi(v)-j\Phi(v/j)]} R_j^{\mathrm{lo}}(v)\,dv.
$$
Here $\rho(v)-\rho(v/j)>0$ uniformly on the support, including its negative part by evenness. Therefore on $y\le1$ the function and each of its fixed derivatives are $O_N((n+|y|)^{-N})$ for all large $n$, by integration by parts. Multiply by a fixed smooth cutoff equal to zero on $y\le0$ and one on $y\ge1$, obtaining a real Schwartz weight $w_{j,n}$. The discarded part is $O_N(n^{-N})$ in every fixed Schwartz seminorm for every $N$. Hence
$$
 \widehat w_{j,n}(-v)=e^{in[\Phi(v)-j\Phi(v/j)]}R_j^{\mathrm{lo}}(v)
                   +O_N(n^{-N})
$$
with error in particular in $L^1(dv)$. In (17) this error costs $o(1)$ uniformly for both functions, because both multipliers are bounded by one. The main term gives $f[w_{j,n}]=o(1)$ uniformly by the strict support gap $|v|<1$. In the formula for $g[w_{j,n}]$, use
$$
 e^{in\Phi(v)}/p(iv)=1+O(n^{-1})
$$
on that compact support by (6). After the $\sqrt n$ factor the error is still $o(1)$, yielding the desired low portion of (19). The cutoff in the translation variable was made **before** using the identity between the function and its last derivative.

Add all the resulting functions to $f^0$, calling the sum $f_n$ and its $n$th derivative $g_n$. All terms are smooth on the half-line, with bounded derivatives for each fixed $n$. The number of harmonics is fixed as $n\to\infty$. By (16), (18) and (19) both norms are at most $1+o(1)$.

It remains to check the jet size. Along any subsequence of fixed $n\bmod4$, (18)–(19) and periodic averaging show that the $a_1$ of §3 are $\overline{c(u_-(s))}$ on the low branch and $\overline{c_+(u_+(s))}$ on the high branch. In particular none of the added harmonics contributes to these limits. Formula (9) gives
$$
 h(u)=-W(iu)
$$
on both branches: on the high one the phase product includes $(-1)^{n+1}(-i)^{2n}=-1$. Thus (5) gives $A_n(L)\to-W(L)$, since $W$ is analytic and decays on the closed right half-plane; all residue classes give the same answer. By (3) and (13), after harmless common normalization,
$$
 \liminf_{n\to\infty}\frac{C_{n,k}}{\sqrt n\,b_q}
 \ge W(L)>\exp\left(\int\log B\,d\mu_L-\eta\right).
$$
Letting $\eta\downarrow0$ matches (11). Together with (2) and $b_q/b_k\to L$ this proves (1).
