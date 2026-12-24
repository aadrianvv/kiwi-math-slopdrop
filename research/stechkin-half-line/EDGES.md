# Edge equivalents and the Airy transition for the half-line Landau–Kolmogorov constants

Research draft, 14 December 2026. Equation references M and B are to the [uniform order theorem](PROOF.md) and [bulk equivalent](BULK.md), respectively. In combination, these notes give ratio asymptotics whenever both $k$ and $n-k$ tend to infinity. The transition factor below is given by an independent one-parameter variational problem, not an elementary formula.

## 1. Statement

Write $C_{n,k}$ for the optimal constant in (M1), or equivalently the supremum of $|f^{(k)}(0)|$ on the half-line with $\|f\|_\infty,\|f^{(n)}\|_\infty\le1$ and $f^{(n-1)}$ Lipschitz. Put
$$
 r=n-k,\qquad
 \theta=\frac{\pi}{2n},\quad
 \lambda=\frac{\cos(k\theta)}{\sin((k+1)\theta)},\quad
 J(x)=\int_0^x\log\cot(\pi t/2)\,dt,\quad
 b_k=\frac{\prod_{j=1}^k\cot(j\theta)}{\cos(k\theta)} .
$$
Use the Fourier transform $\widehat w(v)=\int e^{-ivy}w(y)\,dy$, and let
$$
 a=\frac2\pi,\qquad b=\frac{2}{9\pi},\qquad
 \widehat{\mathcal U_T w}(v)=e^{-ibTv^3}\widehat w(-v)\quad(T\ge0).
$$
This reflected Airy evolution is a real involution on Schwartz functions and on tempered distributions. Define
$$
 \mathcal A(T)=
 \sup\left\{
 \int_0^\infty e^{-y}w(y)\,dy:
 w\in C_c^\infty((0,\infty);\mathbb R),\
 \|\mathcal U_T w\|_\infty\le1\right\}.
 \tag{1}
$$

**Theorem.** Assume $k,r\to\infty$.
* If $k/n\to0$, then
$$
 C_{n,k}\sim \frac1{\sqrt2}\,e^{nJ(k/n)} .
 \tag{2}
$$
* If $r/n\to0$, then
$$
 C_{n,k}\sim b_k\,\mathcal A(n\lambda^3).
 \tag{3}
$$
Here $\mathcal A$ is finite, strictly positive and continuous on $[0,\infty)$, with
$$
 \mathcal A(0)=1,\qquad
 \mathcal A(T)\sim\frac2\pi\sqrt{\frac{8T}{3}}\quad(T\to\infty).
 \tag{4}
$$
Thus the second edge has its transition at $r\asymp n^{2/3}$: for $r=o(n^{2/3})$ we have $C_{n,k}\sim b_k$, whereas for $n^{2/3}=o(r)$ and $r=o(n)$,
$$
 C_{n,k}\sim \sqrt{2/3}\,(r/n)e^{nJ(k/n)}.
 \tag{5}
$$
Indeed $\lambda\sim \pi r/(2n)$ at this edge. Also $b_k=b_r$ and, for $j=\min(k,r)\to\infty$ with $j=o(n)$,
$$
 b_k\sim\frac{e^{nJ(k/n)}}{\sqrt{2\pi j}} .
 \tag{6}
$$
This follows exactly as in (B2) by summing the smooth function $\log(t\cot(\pi t/2))$ and using Stirling for the logarithmic singularity at zero.

## 2. The common scaling

The edge $r/n\to0$ will be called low ($\lambda\to0$) and $k/n\to0$ high ($\lambda\to\infty$), referring to the Fourier frequencies. Put
$$
 a_n=\csc\theta,\qquad
 (N,d)=
 \begin{cases}
 (n\lambda^3,a_n\lambda),&\text{low},\\
 (n/\lambda,0),&\text{high}.
 \end{cases}
$$
We work along sequences either with $N\to T<\infty$ (necessarily low) or with $N\to\infty$. Write $M=1$ in the first case and $M=\sqrt N$ in the second. Both cases have $m=\min(k+1,r)\to\infty$.

Retain $p,\phi,q=n-1-k$ from (M3)–(M6). For real admissible $f_n$ write $g_n=f_n^{(n)}$, $P_n(s)=\sum_{j=0}^{n-1}f_n^{(j)}(0)s^{n-1-j}$ and
$$
 A_n(z)=\frac{\lambda P_n(-\lambda z)}{M p(\lambda z)} .
$$
We allow norms bounded by a fixed constant in the estimates, requiring both $\le1+o(1)$ in the sharp upper bounds. We have
$$
 \frac{(-1)^q f_n^{(k)}(0)}{M b_k}= A_n(1)+o(1).
 \tag{7}
$$
Indeed $\lambda\Psi(\lambda l)/M$ is bounded on compact positive $l$-intervals with $\Psi$ from (M4). Thus (M11) gives local uniform boundedness of $A_n$ on the open right half-plane. Extract the coefficient of degree $q$ in $\lambda P_n(-\lambda z)/M$ on $|z|=1$ and divide by $b_q\lambda^q$, noting $b_q=\lambda b_k$. The proof of (B3) applies with $m$ in place of the Gaussian parameter $n$: on $\operatorname{Re}z\ge1/2$ the bounded first derivatives and (M12) give error $O(m^{-1/2})$ on replacing $A_n(z)$ by $A_n(1)$. On $|\operatorname{Re}z|<1/2$ the sub-mean bound of §5 of M costs $O(m^{7/2}e^{-cm})$ after normalization. On $\operatorname{Re}z\le-1/2$, the Laplace estimate gives $|\lambda P_n(-\lambda z)|\le C(1+\lambda^n)$, while
$$
 p(\lambda)\gtrsim(1+\lambda^n)e^{cm}
$$
by the positive proportion of quadratic factors with middle coefficient at least one, factoring out $\lambda^n$ if $\lambda>1$. This and (M12) make the left-arc error negligible, and the omitted arcs for $p(\lambda z)$ itself are exponentially small by (M12). This proves (7).

As in (B4), extend $f_n,g_n$ by zero to negative arguments and write
$$
 A_n(iv)=\frac{\lambda}{M}\,
 \frac{(-i\lambda v)^n\widehat f_n(-\lambda v)
               -\widehat g_n(-\lambda v)}{p(i\lambda v)} .
 \tag{8}
$$
The inverse transform of $A_n(i\cdot)$ is supported on $[0,\infty)$ by partial fractions. For a smooth test supported on $V\le |v|\le2V$ with $|\chi|+V|\chi'|\le D$, its pairing with (8) is bounded by
$$
 CD\begin{cases}
 1+V^{3/2},&\text{low},\\
 1+V^{-1/2},&\text{high}.
 \end{cases}
 \tag{9}
$$
In fact, after the time rescaling, the inverse Fourier $L^1$ estimates of §4 of M are multiplied by $1/M$. Setting $U=\lambda V$, (M6) and (M9) cost at most
$$
 \frac{CD}{M}
 \begin{cases}
  1+\sqrt{nU^3},&U\le1/4,\\
  \sqrt n,&1/4<U<2,\\
  1+\sqrt{n/U},&U\ge2.
 \end{cases}
$$
For the middle range use the dyadic split about $|\lambda v|=1$ of §4 of M, costing $O(\sqrt n)$ in sum before the common factors. This proves (9). On the low edge $|v|\le1$ is also handled in one piece with the bound $C\|\chi\|_{C^1}$, since the phase derivative oscillation on that scale is $O(n\lambda^3)$ and the envelopes have bounded first derivatives.

Consequently on the low edge $A_n(i\cdot)$ are uniformly tempered. On either edge the functions
$$
 R(iv)A_n(iv),\qquad R(z)=z/(1+z)^4,
 \tag{10}
$$
are uniformly tempered with inverse transform supported on $[0,\infty)$. Indeed $R$ gives an additional dyadic factor $O(\min(V,V^{-3}))$, so the estimates are summable at both ends even on tests constant there with bounded scaled first derivative. In summing towards zero one may first use a cutoff and then remove it for each fixed $n$, since the rational functions have no pole at zero. Thus distributional convergence on compact tests away from zero for (10) determines the limit against $(z-iv)^{-1}$, $\operatorname{Re}z\ne0$, without any extra distribution at zero or infinity.

On the low edge set
$$
 \Theta_n(v)=\frac{\phi(\lambda v)-dv}{N},\qquad
 \Theta(v)=b v^3.
$$
Then $\Theta_n\to\Theta$ smoothly on compact sets. Indeed $\phi(u)=a_n u+\frac13\csc(3\theta)u^3+O(nu^5)$ near zero by §3 of M, with the corresponding differentiated Taylor estimates (the analytic series there is uniformly bounded after division by $n$ on smaller discs). On the high edge set
$$
 \Theta_n(v)=-\frac{\phi(1/(\lambda v))}{N},\qquad
 \Theta(v)=-a/v .
$$
Again convergence is smooth on compact sets off zero. Here we used
$p(i\lambda v)=(i\lambda v)^n p(-i/(\lambda v))$.
Thus locally on each relevant frequency range the dominant phase after taking the multiplier in (8) is $-dv-N\Theta_n(v)$. Its constant prefactor is $-1$ for $g_n$ on the low edge and $(-1)^n$ for $f_n$ on the high edge; the dominant envelope tends smoothly to one and the other to zero, after that same phase is removed.

## 3. Compactness and density for the Airy transition

We first identify the correct closure of (1). For every $T\ge0$ the same supremum is obtained over real tempered distributions $w$ supported on $[0,\infty)$ with $\|\mathcal U_T w\|_\infty\le1$. The objective is the pairing with any fixed Schwartz function equal to $e^{-y}$ on a neighborhood of $[0,\infty)$, independent of the extension.

To prove this, write $h=\mathcal U_T w$, so $w=\mathcal U_T h$. Convolve $w$ with a nonnegative smooth approximate identity $\psi$ of mass one supported compactly in $(0,\infty)$. Then $w_\psi=w*\psi$ is supported a positive distance to the right of zero, and $\mathcal U_T w_\psi$ is $h$ convolved with the reflection of $\psi$, hence bounded by one. The function $w_\psi$ is smooth with bounded derivatives since its multiplier on $\widehat h(-v)$ is Schwartz. For fixed $\psi$, multiply $w_\psi(y)$ by $\chi(y/K)$, $K\to\infty$, with $\chi$ smooth compactly supported, $0\le\chi\le1$, equal to one near zero. We claim
$$
 \left\|\mathcal U_T[\chi(\cdot/K)w_\psi] (x)
 -\chi(-x/K)(\mathcal U_T w_\psi)(x)\right\|_\infty
 =O_{\psi,T,\chi}(K^{-1}) .
 \tag{11}
$$
For a modulation $e^{i\xi y}$ in place of the cutoff, after factoring out $e^{-i\xi x}$ the difference has Fourier multiplier on $\widehat h(v)$
$$
 \left(e^{-ibT(v-\xi)^3+ibTv^3}-1\right)\widehat\psi(-v).
$$
The inverse-transform $L^1$ norm is bounded by $C_{\psi,T}|\xi|(1+|\xi|)^2$, by bounding the $L^2$ norms of the multiplier and its first derivative and applying weighted Cauchy–Schwarz. Integrate with $\xi=t/K$ against $\widehat\chi(t)\,dt/(2\pi)$ to get (11); this superposition is valid in tempered distributions, with the difference absolutely bounded in $L^\infty$. The objective converges first on removing the cutoff and then on shrinking the approximate identity, by distributional convergence. Scaling by $1+o(1)$ proves the closure assertion.

It follows that $\mathcal A$ is finite and continuous. Indeed for $T_\ell\to T$ the operators act continuously on each fixed Schwartz test in the Schwartz topology, by differentiation and the rapid decay. For the upper bound take a weak-star convergent subsequence of $h_\ell=\mathcal U_{T_\ell}w_\ell$ with norms bounded by one. Then $w_\ell=\mathcal U_{T_\ell}h_\ell$ converge distributionally to $\mathcal U_T h$, preserving support and the objective. Here and below convergence on Schwartz tests is intended; the transposed operators also act continuously on such tests. This gives the upper semicontinuity by the closure assertion and a uniform bound on the objective for $T_\ell$ in compact sets. For the lower bound use fixed smooth compact test inputs in (1) and continuity of their output sup norms. Strict positivity follows by scaling a nonnegative nonzero input, and at $T=0$ reflection gives $\mathcal A(0)=1$ by smooth approximation.

For the actual transition $N\to T<\infty$, the low-edge delay $d\sim r$ tends to infinity. Write $h_n(x)=g_n((d+x)/\lambda)$ with the zero extension. Along a subsequence let $h_n$ tend weak-star to $h$ with $\|h\|_\infty\le1$. By (8) and the phase convergence in §2 we have on compact tests
$$
 A_n(iv)\longrightarrow -e^{-ibTv^3}\widehat h(-v).
$$
Indeed $\lambda\widehat g_n(-\lambda v)=e^{idv}\widehat h_n(-v)$ and the analogous shifted $f_n$ are bounded too, while the suppressed multiplier is smoothly negligible. The uniform tempered bounds in §2 pass this convergence to Schwartz tests. The inverse limit $-w$ has $w=\mathcal U_T h$ supported on $[0,\infty)$. Pair the inverse transforms with the Schwartz extension of $e^{-y}$: for each $n$ this gives $A_n(1)$ by partial fractions. Thus (7) and the closure assertion imply
$$
 \limsup \frac{C_{n,k}}{b_k}\le\mathcal A(T).
 \tag{12}
$$

We record a common realization used both here and later. For a real integrable weight $w$ supported in $[0,\infty)$, continuous and zero at zero with $\widehat w$ integrable, use $G,H$ from (M15) and set
$$
 f[w] (t)=(-1)^{n+1}\frac{M}{\lambda}\int w(y)H(t+y/\lambda)\,dy,
 \quad
 g[w] (t)=\frac{M}{\lambda}\int w(y)G(t+y/\lambda)\,dy .
$$
As in (B17), $f[w]^{(n)}=g[w]$ and, for $t\ge0$,
$$
 \begin{aligned}
 g[w] (t)&=\frac M{2\pi}\int e^{iv\lambda t}
                  \frac{\widehat w(-v)}{p(i\lambda v)}\,dv,\\
 f[w] (t)&=(-1)^{n+1}\frac M{2\pi}\int e^{iv\lambda t}
                  \frac{(i\lambda v)^n\widehat w(-v)}{p(i\lambda v)}\,dv .
 \end{aligned}
 \tag{13}
$$
The missing constant from the transform of $H$ contributes zero by $w(-\lambda t)=0$.

For fixed $w$ in (1), dominated convergence on the Fourier side when $N\to T$ gives, uniformly on $t\ge0$,
$$
 f[w] (t)=o(1),\qquad
 g[w] (t)=(\mathcal U_T w)(\lambda t-d)+o(1).
$$
The two multipliers before $\widehat w(-v)$ in (13) have modulus at most one. Thus the shifted weak limit is exactly $\mathcal U_T w$, since $d\to\infty$. The preceding argument now gives $A_n(1)\to-\int_0^\infty e^{-y}w(y)\,dy$. By (7) and normalization this proves the matching lower bound in (12).

## 4. The two oscillatory limits

Now assume $N\to\infty$. We show
$$
 \lim\frac{C_{n,k}}{\sqrt N\,b_k}=K,\qquad
 K=
 \begin{cases}
 \dfrac2\pi\sqrt{8/3},&\text{low},\\
 \sqrt2,&\text{high}.
 \end{cases}
 \tag{14}
$$
Here the rescaling reduces the estimates in B to a single branch. We give the details of this reduction, including the small and large frequencies.

Write $\rho=\Theta'$, so on $(0,\infty)$ we have $\rho(v)=3b v^2$ or $a/v^2$, respectively. Each maps onto $(0,\infty)$ with nonzero derivative. For $s>0$ write $v(s)=\rho^{-1}(s)$ and $\tau(s)=sv(s)-\Theta(v(s))$. On any compact subinterval of $s>0$ we likewise have, for all sufficiently large $n$,
$$
 \Theta_n'(v_n(s))=s,\qquad
 \tau_n(s)=sv_n(s)-\Theta_n(v_n(s)),\qquad \tau_n'(s)=v_n(s).
$$
Use the inverse close to $v(s)$, well defined by smooth convergence; the local choices agree on overlaps for large $n$. Equivalently one may work on a slowly increasing exhaustion by compact intervals and extend the phases arbitrarily outside. We have smooth convergence on compact subsets but need not have $N(\tau_n-\tau)\to0$. In particular we retain $\tau_n$ in the oscillations.

With $t=(d+Ns)/\lambda$ and the zero extensions, put
$$
 F_n(s)=
 \begin{cases}g_n(t),&\text{low},\\ f_n(t),&\text{high}.\end{cases}
$$
Take a subsequence of fixed parity and weak-star limits on $s>0$ of
$F_n(s)e^{ijN\tau_n(s)}$ for all integers $j$, denoting them by $a_j(s)$. The test argument of (B8)–(B9) gives the weak limit of $A_n(iv)$ on compact tests in $v>0$:
$$
 h(v)=\kappa\sqrt{2\pi|\rho'(v)|}\,
       e^{-i\pi\operatorname{sgn}\rho'/4} a_1(\rho(v)),
 \qquad
 \kappa=
 \begin{cases}-1,&\text{low},\\(-1)^n,&\text{high}.\end{cases}
 \tag{15}
$$
For clarity, in (8) change time variable to $s$, giving the factor $N/M=\sqrt N$, with phase $N(sv-\Theta_n(v))$ and dominant envelope tending smoothly to one on the test support. The stationary phase estimate (B7) applies uniformly to these varying phases, since all derivatives are bounded on each test interval, the second derivative is bounded away from zero there, and the limiting stationary parameters are in a compact subset of $s>0$. Its proof by a quadratic change of variable and integration by parts therefore gives the same uniform and $L^1(ds)$ error, even on including $s\le0$. The test amplitude on the stationary side converges uniformly on a common compact set to $\chi(v(s))/\sqrt{|\rho'(v(s))|}$ apart from the constant phase and normalization. Changing variables in the resulting limit proves (15). The other half-axis follows by conjugation.

As in §3 of B, $|a_1|\le2/\pi$ by comparison with the mean of $|\cos|$; periodic averaging still holds by integration by parts for nonzero harmonics on compact $s$-intervals since $\tau_n'$ stays positive there, followed by approximation. On the high edge we have the stronger $|a_1|\le1/2$. To check the uniform harmonic cancellation, for $j\ge2$ use
$$
 \chi(v)\exp\{iN[\Theta_n(v)-j\Theta_n(v/j)]\},
 \qquad \chi\in C_c^\infty((0,\infty)).
$$
The bracket has strictly negative derivative uniformly on the test support for large $n$, by the decreasing limiting $\rho$. Pairing with $A_n(iv)$ tends to zero: first divide this test by $R(iv)$, smooth and nonzero on the support, and pair instead with (10). The Fourier transform of the divided test and its fixed derivatives are $O_m((N+|t|)^{-m})$ for $t\ge-1$ for every $m$, by integration by parts. The inverse transforms of (10) are uniformly tempered and supported on $[0,\infty)$, so a cutoff to the indicated range suffices. But the same stationary phase calculation now uses $j\Theta_n(v/j)$ and stationary point $jv_n(s)$, hence tests $a_j$ against arbitrary $\chi(jv(s))$ times a smooth nonvanishing factor. This forces $a_j=0$. The Fejér-kernel argument in §3 of B now gives $|a_1|\le1/2$.

Thus
$$
 |h(v)|\le B_e(v):=
 \begin{cases}
 K |v|^{1/2},&\text{low},\\
 K |v|^{-3/2},&\text{high},
 \end{cases}
 \tag{16}
$$
using $\sqrt{2\pi|\rho'|}$ from (15). We apply (B5) and (B10) to $R A_n$: by (9)–(10) the limiting Cauchy integrals are legitimate, and $|R(iv)|B_e(v)$ is integrable. At $z=1$ we obtain
$$
 \limsup |A_n(1)|\le \frac1{R(1)}
 \exp\left(\int_{\mathbb R}\log\big(|R(iv)|B_e(v)\big)
                         \frac{dv}{\pi(1+v^2)}\right)=K .
$$
Indeed $\log|v|$ has zero mean here by inversion and $\log R(1)$ is the mean of $\log|R(iv)|$ by the boundary-factor argument of §4 of B. This proves the upper bound in (14) by (7).

## 5. Matching oscillatory lower bounds

Fix $\eta>0$ and take a filter
$$
 W(z)=\frac{z}{(1+z)^5}\exp Q((1-z)/(1+z))
$$
with real-coefficient polynomial $Q$ and $W(1)>K e^{-\eta}$, such that on $v>0$
$$
 \frac{|W(iv)|}{\sqrt{2\pi|\rho'(v)|}}\le
 \begin{cases}
 d_1=(1-1/(J_0+1))\,2/\pi,&\text{low},\\
 1/2,&\text{high}.
 \end{cases}
 \tag{17}
$$
Here $J_0$ is a fixed sufficiently large integer with $d_1>1/2$. This is exactly the clipping and cosine-polynomial construction of §4 of B, now with $B_e$ in place of $B$ and no interior exclusions: reduce the low envelope by $1-1/(J_0+1)$, then clip its ratio to the base modulus and approximate the logarithm strictly from below. On either edge the ratio before clipping tends to infinity at zero and infinity, its logarithm is integrable against $dv/(\pi(1+v^2))$, and the base in disc coordinates has all zeros on the circle. Thus all three losses can be made to sum to less than $\eta$. The inverse transform of $W(iv)$ is a valid real weight $w$ in (13) by the contour shift of §5 of B.

For the pair (13), uniformly over $s=(\lambda t-d)/N$ with $t\ge0$, the dominant member ($g[w]$ low, $f[w]$ high) equals
$$
 2\operatorname{Re}\left[c(v(s))e^{iN\tau_n(s)}\right]+o(1),\qquad
 c(v)=\frac{-\kappa e^{-i\pi\operatorname{sgn}\rho'/4} W(-iv)}
                 {\sqrt{2\pi|\rho'(v)|}},
 \tag{18}
$$
with zero leading term for $s\le0$; the other member is uniformly $o(1)$. Indeed compact frequency cutoffs give this by (B7) as in (15). Amplitudes may be evaluated at $v(s)$ instead of $v_n(s)$ by smooth convergence on compact sets. The tails of the leading amplitudes vanish at both ends, so the arbitrary phase extension beyond the compact exhaustion does not matter.

For uniform control before stationary phase, on $|v|\asymp V$ the sup norm plus variation of $W(-iv)$ is $O(\min(V,V^{-4}))$. The absolute envelopes are monotone on each half-axis. Write $U=\lambda V$ as before and use (M7) in the original frequency variable $\lambda v$. Away from the transition intervals in (M7) the second-derivative bound of §6 of M gives cost at most
$$
 C\frac{M}{\lambda\sqrt n}
 (U^{-1/2}+U^{3/2})\min(V,V^{-4})
 \ \lesssim\ (V^{-1/2}+V^{3/2})\min(V,V^{-4}).
$$
Indeed $M/(\lambda\sqrt n)$ is $\lambda^{1/2}$ or $\lambda^{-3/2}$ on the respective edges. The transition intervals cost $O((M/(\lambda\sqrt n))\min(1/\lambda,\lambda^4))=o(1)$ by length. These summable dyadic bounds prove the uniformity in (18).

On the high edge (17) already suffices for both norm bounds. On the low edge add the finitely many harmonics of (B15)–(B16) using the Fejér mean of degree $J_0$, amplitude $c(v)$ from (18) and a smooth cutoff compactly supported in $v>0$, equal to one on $\{|c|\ge1/2\}$, a compact set. Denote the corresponding amplitudes by $c_j$, $2\le j\le J_0$. All correction frequencies eventually lie strictly below $1$ in the original variable $\lambda v$. To see the realization explicitly, put
$$
 Q_j(v)=e^{i\pi/4}\sqrt{2\pi\rho'(v/j)/j}\,c_j(v/j)
 \quad(v>0)
$$
and extend by conjugate reflection. Start with the inverse weight
$$
 w_{j,n}^*(y)=\frac1{2\pi}\int e^{-ivy+iN[\Theta_n(v)-j\Theta_n(v/j)]}Q_j(v)\,dv .
$$
For large $n$ the derivative of the bracket is uniformly positive on the support since the limiting low $\rho$ increases on the positive axis and is even. Cutting the weight off to zero on $y\le0$ and keeping it on $y\ge1$, smoothly, changes it by $O_m(N^{-m})$ in all fixed Schwartz seminorms, as in §6 of B. For the resulting weight, the $f$ member of (13) is uniformly $o(1)$ since on the compact support $|\lambda v|\le1/2$ eventually and $N\le n$; the cutoff error after multiplication by $\sqrt N$ is negligible for both members. The $g$ member has phase $N(sv-j\Theta_n(v/j))$ and envelope tending smoothly to one before $Q_j$. By (B7) this realizes
$$
 2\operatorname{Re}\left[c_j(v(s))e^{ijN\tau_n(s)}\right]+o(1)
$$
uniformly, again with zero leading term for $s\le0$. Thus (B16) gives both required norm bounds after addition, since the last derivatives are exact in (13).

By (18), periodic averaging and the orthogonality of the added harmonics to the first, $a_1(s)=\overline{c(v(s))}$ for the final pair on each fixed parity subsequence. Formula (15) gives $h(v)=-W(iv)$. The limiting Cauchy formula for $R A_n$ therefore gives $A_n(1)\to-W(1)$. By (7) this proves the lower bound in (14) on letting $\eta\downarrow0$.

## 6. Joining the limits

The high case of (14) gives (2) by (6) since $N\sim\pi k/2$. The low case gives (5) by the same calculation. To see the matching at the upper end of the Airy range without any exchange of nonuniform limits, let $T_j\to\infty$ be arbitrary positive reals. For each **fixed** $T_j$, take $n\to\infty$ with $r$ a nearest integer to $(2/\pi)T_j^{1/3}n^{2/3}$. Then $N\to T_j$, and §3 gives $C_{n,k}/b_k\to\mathcal A(T_j)$. Choose one pair from each sequence with $r,k\ge j$, $r/n\le1/j$ and both errors less than $1/j$. Along this diagonal (14) applies with $N\to\infty$, so $\mathcal A(T_j)/\sqrt{T_j}\to(2/\pi)\sqrt{8/3}$. This proves (4). Finally, from every subsequence of a low-edge sequence one can extract a further subsequence with $N$ tending either to a finite value or to infinity. The finite case follows from §3 and continuity and strict positivity of $\mathcal A$; the infinite case follows from (14) and (4). This proves (3).
