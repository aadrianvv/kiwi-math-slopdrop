# The uniform order of the half-line Landau–Kolmogorov constants

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r444.md). This is not peer review or formal verification.

Research draft, 14 December 2026.

## 1. Statement and history

Let $C_{n,k}$ be the least constant in
$$
\|f^{(k)}\|_{\infty}\le C_{n,k}
\|f\|_\infty^{1-k/n}\|f^{(n)}\|_\infty^{k/n},
\qquad 1\le k<n ,
\tag{1}
$$
on $[0,\infty)$, where $f$ is bounded and $f^{(n-1)}$ is Lipschitz. The last norm is an essential supremum. The functions can be taken real: a phased real part recovers the absolute value at any given point.

Write
$$
J(x)=\int_0^x\log\cot(\pi t/2)\,dt,\qquad r=n-k .
$$

**Theorem.** Uniformly in $n,k$, with absolute comparison constants,
$$
\boxed{\displaystyle
 C_{n,k}\asymp e^{nJ(k/n)}
 \begin{cases}
 1,& k\le n/2,\\[2mm]
 r^{-1/2}+r/n,& k>n/2 .
 \end{cases}}
\tag{2}
$$
In particular $\log C_{n,k}=nJ(k/n)+O(1)$ for $k/n$ in any compact subinterval of $(0,1)$, with the error constant allowed to depend on that subinterval. Moreover
$$
\max_{1\le k<n} C_{n,k}\asymp \exp(2\mathcal G n/\pi)
$$
where $\mathcal G=\int_0^{\pi/4}\log\cot u\,du$ is Catalan's constant. Indeed $J(1-x)=J(x)$, and its maximum is at $1/2$ where rounding $k$ to a nearest integer costs $O(1/n)$ in the exponent. On the side $k>n/2$ the two terms in (2) balance at $r\asymp n^{2/3}$.

These are the two growth questions of S. B. Stechkin, [*Inequalities between the upper bounds of the derivatives of an arbitrary function on the half-line*](https://doi.org/10.1007/BF01093072), Mat. Zametki **1** (1967), 665–674. See the [original, p. 673, final paragraph before the references](https://www.mathnet.ru/php/getFT.phtml?jrnid=mzm&paperid=5449&what=fullt#page=9), following (33). He asks for logarithmic asymptotics when $\min(k,n-k)$ is comparable to $n$, and more strongly for the order of the constants when this minimum tends to infinity. Formula (2) gives the latter up to absolute multiplicative constants, not a ratio asymptotic. Stechkin's (33) bounds the maximum between constant multiples of $(\sqrt2)^n$ and $2^n$.

The characterization by extremal splines is an earlier, different achievement of I. J. Schoenberg and A. Cavaretta; see their [Varna paper](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-1970/files_CTF-1970/CTF-1970-297-308.pdf), and the historical account in [V. G. Timofeev (2019), p. 221](https://journal.imm.uran.ru/sites/default/files/content/25_2/TrIMMUrORAN_2019_2_p220_L.pdf#page=2), which distinguishes the two-sided estimates of Stechkin. A close precedent is the **Hilbert input** problem of V. N. Gabushin and G. A. Kalyabin. Kalyabin gave an exact cosecant/cotangent product involving the same exponential scale for the endpoint trace on the half-line with norm $(\|f\|_2^2+\|f^{(n)}\|_2^2)^{1/2}$; see [Kalyabin (2004)](https://www.mathnet.ru/eng/faa115) and [his 2006 survey, Theorem 3.1 and Remark 3.1](https://doi.org/10.1134/S0081543806040122). The decaying exponential modes are classical in that setting. Neither replacing the two input norms by suprema nor the scale change in (2) follows from an equivalence of these norms.

Our proof uses the polynomial of initial derivatives under the Laplace transform. A spectral factor controls its coefficients, but the precise order also requires bounds for two Fourier kernels. In one direction we use a Cauchy formula with a second, reflected pole; in the other we filter the decaying modes by averaging over future translations.

## 2. The polynomial scale

The constant in (1) equals the supremum of $|f^{(k)}(0)|$ subject to $\|f\|_\infty,\|f^{(n)}\|_\infty\le1$: use translation to the right, dilation of the argument and scalar multiplication. Functions with zero last norm are constant. Under the hypotheses all lower derivatives are bounded for each fixed $n$; e.g., use the integral Taylor formula with $n$ fixed distinct offsets in $[0,1]$ at every point and invert the fixed Vandermonde matrix.

Put $\theta=\pi/(2n)$, $\omega_j=e^{i(2j-1-n)\theta}$, $1\le j\le n$, and define
$$
p(z)=\prod_{j=1}^n(z+\omega_j)=\prod_{j=1}^n(1+\omega_j z)
=\sum_{j=0}^n b_j z^j .
$$
The roots are strictly in the left half-plane. Directly,
$$
p(z)p(-z)=1+(-1)^nz^{2n},\qquad b_j=b_{n-j},\qquad
\frac{b_{j+1}}{b_j}=\frac{\cos(j\theta)}{\sin((j+1)\theta)}
\quad(0\le j<n).
\tag{3}
$$
For the ratio, compare the coefficients in $(1-iz)p(e^{i\theta}z)=(1+iz)p(e^{-i\theta}z)$, a telescoping product. Thus all $b_j$ are positive and their successive ratios decrease.

Set
$$
\lambda=\frac{b_{k+1}}{b_k}\asymp\frac{n-k}{k+1},\quad
q=n-1-k,\quad m=\min(k+1,n-k),\quad
\Psi(l)=
\begin{cases}
l^{-1}+\sqrt{nl},&0<l\le1,\\
l^{-1}+\sqrt n\,l^{-3/2},&l\ge1 .
\end{cases}
\tag{4}
$$
We will prove
$$
 C_{n,k}\asymp b_q\Psi(\lambda).
\tag{5}
$$
To see that this gives (2), let $j=\min(k,n-k)$. By (3)
$$
 b_k=b_j=\frac1{\cos(j\theta)}\prod_{s=1}^j\cot(s\theta)
 \asymp j^{-1/2}e^{nJ(j/n)}.
$$
Indeed $\log\cot(\pi t/2)+\log t$ extends smoothly to $[0,1/2]$, so its sum and $n$ times its integral differ by $O(1)$, and the $-\log t$ part uses Stirling's formula. Now $b_q=\lambda b_k$. For $\lambda\ge1$ we have $\lambda\Psi(\lambda)\asymp\sqrt{k+1}$, and for $\lambda\le1$ we have $\lambda\Psi(\lambda)\asymp 1+r^{3/2}/n$. The possible middle index is harmless.

## 3. Spectral phase estimates

Use $\widehat v(u)=\int_{\mathbb R}e^{-iut} v(t)\,dt$ and the corresponding inverse transform with factor $1/(2\pi)$. Write
$$
p(iu)=(1+u^{2n})^{1/2}e^{i\phi(u)},\qquad \phi(0)=0
$$
with continuous phase. We need the following estimates for $u\ge0$, and their reflections. The upper bounds are
$$
|\phi''(u)|\lesssim
\begin{cases}
nu,&0\le u\le 1/2,\\
n/(|u-1|+1/n),&1/4\le u\le4,\\
n/u^3,&u\ge2 .
\end{cases}
\tag{6}
$$
For all sufficiently large $n$, the lower bounds away from a transition interval are
$$
\phi''(u)\gtrsim nu\quad(0\le u\le1-n^{-1/2}),\qquad
-\phi''(u)\gtrsim n/u^3\quad(u\ge1+2n^{-1/2}).
\tag{7}
$$

Indeed
$$
\phi'(u)=\operatorname{Re}\sum_j\frac1{iu+\omega_j}
=\sum_j\frac{\operatorname{Re}\omega_j}{|iu+\omega_j|^2}.
$$
For $u\le1/2$, $\phi''$ vanishes at zero by symmetry and $|\phi'''|\lesssim n$. For $u\ge2$ differentiate the last expression. In the middle use $|\phi''|\le\sum_j |iu+\omega_j|^{-2}$, with
$$
|iu+\omega_j|^2=(u-1)^2+2u(1-\cos((2j-1)\theta))
\gtrsim (u-1)^2+(j/n)^2,
$$
and sum by comparison with an integral. This proves (6).

For $0\le u<1$, a geometric series gives
$$
\phi'(u)=\frac{\sum_{j=0}^{n-1}u^{2j}\csc((2j+1)\theta)}{1+u^{2n}}.
$$
In fact $\sum_\ell\omega_\ell^{-(2j+1)}=(-1)^j\csc((2j+1)\theta)$, and the series coefficients change sign on increasing $j$ by $n$. The numerator has derivative at least $2u\csc(3\theta)\gtrsim nu$, and is $O(n^2)$. The negative term on differentiating the quotient is $O(n^3u^{2n-1})=o(nu)$ uniformly up to $1-n^{-1/2}$. Finally $\phi'(u)=u^{-2}\phi'(1/u)$ by the sum of fractions, and $\phi'(v)\gtrsim n$ for $0\le v\le1$ by that same sum. This proves (7).

## 4. A Cauchy kernel estimate

For $\operatorname{Re}z>0$ let $l=|z|$, $\delta=\operatorname{Re}z/l$. On the imaginary axis put
$$
R_z(u)=
\begin{cases}
(z-iu)^{-1}+(z+iu)^{-1},&l\le1,\\
(z-iu)^{-1}-(z+iu)^{-1},&l>1.
\end{cases}
$$
For $a=0,n$ we claim
$$
\left\|\mathcal F^{-1}\left[R_z(u)\frac{(iu)^a}{p(iu)}\right]\right\|_1
 \lesssim \delta^{-3}\Psi(l).
\tag{8}
$$

We give the dyadic details. If an amplitude $A$ is supported on an interval of length $h$ with $|A|+h|A'|\le B$, and the oscillation of $\phi'$ there is at most $V$, then
$$
\|\mathcal F^{-1}[A e^{-i\phi}]\|_1\lesssim B\sqrt{1+h V}.
\tag{9}
$$
Indeed subtract a linear phase so the new phase derivative is bounded by $V$. This only translates the inverse transform. Its $L^2$ norm is $O(B\sqrt h)$, and the $L^2$ norm after multiplying by the time variable is $O(B\sqrt h(h^{-1}+V))$ by Plancherel. Apply Cauchy–Schwarz with weight $1+(t/(h^{-1}+V))^2$.

The absolute envelopes $1/\sqrt{1+u^{2n}}$ and $|u|^n/\sqrt{1+u^{2n}}$ are bounded by one. For the signed or complex amplitudes $(iu)^a/\sqrt{1+u^{2n}}$, their derivatives are $O(1/U)$ on $|u|\asymp U$ outside $[1/2,2]$ in $|u|$, and $O(1/(||u|-1|+1/n))$ for $1/4\le |u|\le4$. Both assertions follow by differentiation: on compact positive scales the derivatives are bounded by $Cn e^{-c n ||u|-1|}$. Also
$$
 |R_z(u)|+U |R_z'(u)|
 \lesssim\delta^{-3}
 \begin{cases}
 l/(l+U)^2,&l\le1,\\
 U/(l+U)^2,&l>1
 \end{cases}
 \quad (|u|\asymp U)
\tag{10}
$$
using $|z\pm iu|\gtrsim\delta(l+|u|)$ in the combined fractions. At least one of the two denominators is also bounded below by a constant times $l+|u|$, since the sum of their squared moduli is $2(l^2+u^2)$.

Split with smooth cutoffs between the three overlapping regions in (6), using smooth dyadic partitions in the indicated distances, with cutoff derivatives bounded by a constant over the piece length. Such partitions are obtained by differences of dilations of one smooth cutoff which equals one near zero. We suppress the common factor $\delta^{-3}$ in the following sums.

* In $1/4\le |u|\le4$ split about $|u|=1$ into distances $\asymp h$ for dyadic $h$ from a constant down to $1/n$, with a last piece of width $O(1/n)$. On each, the amplitude in (9) has bound $B\lesssim \min(l,l^{-2})$ by (10), and (6) gives $V\lesssim n$. The sum is $O(\sqrt n\min(l,l^{-2}))$ since $\sum_h\sqrt{1+nh}\lesssim\sqrt n$.
* For $|u|\le1/2$, a dyadic scale $U$ contributes the bound from (10) times $O(1+\sqrt{nU^3})$, by (6) and (9). For $l>1$ the sum is $O((1+\sqrt n)/l^2)$. For $l\le1$ put $|u|\lesssim l$ into a single piece, of length $O(l)$ in this region: the same amplitude bound $B\lesssim1/l$ with derivative $O(l^{-2})$ holds even across zero, by the low-frequency formulas. This costs $O(l^{-1}+\sqrt{nl})$. The remaining scales cost at most
$$
 C\sum_{l\lesssim U\lesssim1}\frac{l}{U^2}(1+\sqrt{nU^3})
 \lesssim l^{-1}+\sqrt{nl}.
$$
* For $|u|\ge2$ a dyadic scale $U$ costs the bound from (10) times $O(1+\sqrt{n/U})$. For $l\le1$ the sum is $O(l(1+\sqrt n))$. For $l>1$ the sum is
$$
 O\left(\sum_{U\gtrsim1}\frac{U}{(l+U)^2}(1+\sqrt{n/U})\right)
 =O(l^{-1}+\sqrt n\,l^{-3/2})
$$
by splitting at $l$.

All sums are over powers of two. This proves (8); the series converges in inverse-transform $L^1$ by these bounds and represents the claimed multiplier, as is also seen by $L^2$ convergence.

## 5. Upper bound for the jet coefficients

First take a function with $f,f^{(n)}$ integrable and square integrable, and $\|f\|_\infty,\|f^{(n)}\|_\infty\le1$, with lower derivatives decaying at infinity. Write $\mathcal L$ for the half-line Laplace transform. The polynomial of initial derivatives is
$$
P(s)=\sum_{j=0}^{n-1} f^{(j)}(0)s^{n-1-j}
=s^n\mathcal L f(s)-\mathcal L f^{(n)}(s)
\quad(\operatorname{Re}s\ge0).
$$
For $\operatorname{Re}z>0$ and either sign,
$$
\frac{P(\pm z)}{p(z)}
=\frac1{2\pi}\int_{\mathbb R}\frac{P(\pm iu)}{p(iu)}R_z(u)\,du .
$$
This is Cauchy's formula in the right half-plane: the added or subtracted fraction has its pole at $-z$ and its integral is zero, since $P(\pm s)/p(s)=O(1/s)$ at infinity. Substituting the transform identity for $P(\pm iu)$ and pairing the Fourier multipliers with the zero extensions of $f,f^{(n)}$ gives by (8)
$$
|P(\pm z)|\lesssim |p(z)|\,\delta^{-3}\Psi(|z|).
\tag{11}
$$
The pairing is justified by Plancherel and the inverse-transform $L^1$ bounds. The sign changes at most a reflection of the time variable and a constant phase. For general normalized $f$, apply this to $e^{-\varepsilon t}f(t)$ divided by $1+o(1)$ as $\varepsilon\downarrow0$ for each fixed $n,f$. Boundedness of the lower derivatives gives the norm bounds by Leibniz's formula, and all jet coefficients converge. Thus (11) holds in the full class.

To extract a coefficient at radius $\lambda$, the following two facts are useful:
$$
p(\lambda)\lesssim \sqrt m\, b_q\lambda^q,\qquad
|p(l e^{i\gamma})|\le p(l)\exp(-c m\sin^2(\gamma/2))
\quad(\lambda/2\le l\le2\lambda)
\tag{12}
$$
for an absolute $c>0$.

For the first, view $b_j\lambda^j/p(\lambda)$ as the probability of $j$. It is a convolution from the real factors of $p$: each quadratic $1+2\operatorname{Re}\omega_i\,z+z^2$ from a conjugate pair yields a variable in $\{0,1,2\}$ with probabilities proportional to $1,2\operatorname{Re}\omega_i\,\lambda,\lambda^2$, and a possible linear factor is analogous. The total variance is $O(n\min(\lambda,\lambda^{-1}))=O(m)$, by bounding second moments about the left or right endpoint according to $\lambda\le1$ or $\lambda>1$. Chebyshev's probability inequality then gives an atom of mass $\gtrsim1/\sqrt m$, and $q$ is a mode by (3) since $b_q/b_{q+1}=\lambda$.

For the second, on an absolute positive fraction of the conjugate pairs $\operatorname{Re}\omega_i\ge1/2$. For each, the characteristic function at $\gamma$ has squared modulus at most $1-4P_1(P_0+P_2)\sin^2(\gamma/2)$, with $P_j$ the probabilities at scale $l$ and $P_1(P_0+P_2)\gtrsim\min(l,1/l)$. This proves (12), allowing throughout the proof omission of finitely many small $n$ by adjusting constants. We also have
$$
 \frac{p(l)}{l^q}\lesssim\frac{p(\lambda)}{\lambda^q}
 \quad\text{if } |l/\lambda-1|\le1/(20m).
\tag{13}
$$
In fact the logarithmic derivative with respect to $\log l$ of the left-hand side is the mean of the same sum at scale $l$ minus $q$. For $\lambda\le1$ both the mean and $q$ are $O(m)$; for $\lambda\ge1$ the same holds for their distances to $n$. This proves (13).

On the circle $|z|=\lambda$ where $|\operatorname{Re}z|\ge\lambda/2$, (11)–(12) give
$$
|P(z)|\lesssim \Psi(\lambda)p(\lambda)\exp(-c' m\gamma^2),
$$
where $\gamma$ is angular distance to the nearer real semiaxis. The integral of this bound with respect to angle is $O(\Psi(\lambda)p(\lambda)/\sqrt m)$.

For $|\operatorname{Re}z|<\lambda/2$, use the sub-mean inequality for $\log |P(w)/w^q|$ on the circle $w=z+\rho e^{it}$, $\rho=\lambda/(20m)$. This avoids integrating a power singularity at the imaginary axis. On the small circle $\Psi(|w|)\asymp\Psi(\lambda)$, and either $w$ or $-w$ is in the right half-plane apart from at most two points. Its angular distance from the real axis is bounded below by a positive absolute constant. Thus (11)–(13) give
$$
|P(w)/w^q|\lesssim \Psi(\lambda)\frac{p(\lambda)}{\lambda^q}e^{-c''m}
\left(\frac{|w|}{|\operatorname{Re} w|}\right)^3 .
$$
The mean logarithm of the last factor is at most $3\log(Cm)$, since for any real $a$ the mean of $\log|a+\cos t|$ is at least $-\log 2$ by factoring $z^2+2az+1$ on the unit circle and applying Jensen's formula. Hence $|P(z)|\lesssim\Psi(\lambda)p(\lambda)m^3 e^{-c'' m}$ there. Cauchy's coefficient formula on $|z|=\lambda$ and (12) now give
$$
 |f^{(k)}(0)|=|[z^q]P|\lesssim
 \frac{\Psi(\lambda)p(\lambda)}{\lambda^q\sqrt m}
 \lesssim b_q\Psi(\lambda).
\tag{14}
$$

## 6. Matching lower bound: filtered decaying modes

Let $G$ be the real sum of decaying exponentials on $[0,\infty)$ with Laplace transform $1/p(s)$, obtained by partial fractions, and put $H=G^{(n)}$ on the half-line. These functions extend as entire exponential sums. The roots of $p$ and the expansion at infinity
$$
 \frac1{p(s)}=\frac{p(-s)}{1+(-1)^n s^{2n}}
 =\sum_{j\ge0}G^{(j)}(0)s^{-j-1}
$$
give
$$
\begin{aligned}
 &G^{(j)}(0)=0\quad (0\le j<n-1),\qquad G^{(n-1)}(0)=1,\\
 &H^{(j)}(0)=(-1)^{j+1}b_{j+1}\quad(0\le j<n),\\
 &H^{(j)}(0)=0\quad(n\le j<2n-1),\qquad
 H^{(n)}=(-1)^{n+1}G .
\end{aligned}
\tag{15}
$$
All derivatives of $H$ at zero have magnitude at most $2^n$ since order $2n$ differentiation only changes a sign and each $b_j\le\binom nj$.

Choose a nonnegative smooth bump $v$ supported inside $(0,\varepsilon)$ with integral one, by dilation of a fixed bump on $(0,1)$. The small absolute $\varepsilon$ will be fixed below. Set
$$
w=\begin{cases}
 v,&\lambda\le1,\quad n\lambda^3\le1,\\
 v',&\text{otherwise},
\end{cases}
\qquad
 f(t)=\int w(y)H(t+y/\lambda)\,dy\quad(t\ge0).
$$
We work with sufficiently large $n$, so that $k=n-1$ is always in the first case.

First,
$$
|f^{(k)}(0)|\gtrsim b_{k+1}=b_q .
\tag{16}
$$
In fact uniformly for $0\le y\le\varepsilon$,
$$
H^{(k)}(y/\lambda)
=H^{(k)}(0)+(y/\lambda)H^{(k+1)}(0)+O(y^2 b_{k+1}).
\tag{17}
$$
For the Taylor terms of index $j\ge2$ with $k+j<n$, use $b_{k+j+1}\le b_{k+1}\lambda^j$ by (3). Subsequent nonzero terms can start only at $j=2n-1-k\ge n$. Since $\lambda\gtrsim1/n$ and $j!\ge(j/e)^j$, their sum in magnitude is bounded by $\sum_{j\ge n}(C y)^j=O(y^2)$, absorbing $2^n$ into the absolute $C$; also $b_{k+1}\ge1$. This proves (17) with an absolute error constant for all small enough $\varepsilon$. For $w=v$ the constant term suffices, since $|H^{(k+1)}(0)|\le\lambda b_{k+1}$. For $w=v'$ the constant term disappears and $\int yv'(y)\,dy=-1$. Here $k\le n-2$, and
$$
 |H^{(k+1)}(0)|/\lambda=b_{k+2}/\lambda\asymp b_{k+1}
$$
by (3)–(4), since consecutive ratios are comparable when both are defined. As $\int |v'|=O(\varepsilon^{-1})$, fixing $\varepsilon$ small proves (16).

It remains to prove
$$
\|f\|_\infty+\|f^{(n)}\|_\infty\lesssim 1/\Psi(\lambda).
\tag{18}
$$
With $W(\xi)=\int e^{i\xi y}w(y)\,dy$, the required bounds are, up to constants, bounds on
$$
 I_a(t)=\int_{\mathbb R}
 e^{itu}\frac{(iu)^a}{p(iu)} W(u/\lambda)\,du,\qquad a=0,n .
\tag{19}
$$
Indeed (15) treats the last derivative, while the Fourier transform of $H$ extended by zero is $(iu)^n/p(iu)-1$. The omitted constant in frequency gives zero after filtering for $t\ge0$ because $w$ is supported strictly in the positive half-line. Equivalently the inverse transform of $W(u/\lambda)$ is $\lambda w(-\lambda t)$. All integrals in (19) converge absolutely.

For $w=v$ absolute integration gives $O(\lambda)$, as desired since $n\lambda^3\le1$. Now let $w=v'$, so $W(0)=0$ and $W$ is rapidly decreasing. On each dyadic interval $U\le |u|\le 2U$ the sup norm plus total variation of
$$
\frac{(iu)^a}{\sqrt{1+u^{2n}}} W(u/\lambda)
$$
is $O(\min(U/\lambda,(\lambda/U)^3))$, since the absolute envelope before $W$ is monotone on each half-axis and the phase of $(iu)^a$ is constant there.

Use the second derivative van der Corput bound for phase $tu-\phi(u)$: if the absolute second derivative is at least $D>0$ on an interval, the bound is $O(D^{-1/2})$ times the amplitude sup norm plus variation, uniformly in $t$. This follows by discarding where the absolute first derivative is less than $\sqrt D$ (length at most $2/\sqrt D$) and integrating by parts on the remaining at most two intervals using monotonicity of the first derivative.

On $|u|\le 1-n^{-1/2}$, (7) bounds the contribution by
$$
 Cn^{-1/2}\sum_{U\le1} U^{-1/2}
   \min(U/\lambda,(\lambda/U)^3)
 \lesssim n^{-1/2}
 \begin{cases}
 \lambda^{-1/2},&\lambda\le1,\\
 \lambda^{-1},&\lambda\ge1.
 \end{cases}
$$
On $|u|\ge1+2n^{-1/2}$ the corresponding bound is
$$
 Cn^{-1/2}\sum_{U\ge1} U^{3/2}
   \min(U/\lambda,(\lambda/U)^3)
 \lesssim n^{-1/2}
 \begin{cases}
 \lambda^3,&\lambda\le1,\\
 \lambda^{3/2},&\lambda\ge1 .
 \end{cases}
$$
The omitted transition intervals cost $O(n^{-1/2}\min(\lambda^3,\lambda^{-1}))$ by their length. Thus in the present case the bound is $O((n\lambda)^{-1/2})$ for $\lambda\le1$ and $O(\lambda^{3/2}/\sqrt n)$ for $\lambda\ge1$. These are $O(1/\Psi(\lambda))$ since respectively $n\lambda^3>1$ or $\lambda\lesssim n$. This proves (18).

By (16) and (18) a common amplitude scaling proves the lower bound in (5), and (14) gives the upper bound. Finitely many omitted small orders are absorbed into the absolute constants, since each $C_{n,k}$ is finite by the fixed-order Taylor bound and positive by the exponential $e^{-t}$. This completes the proof.
