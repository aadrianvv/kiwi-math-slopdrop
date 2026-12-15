# Uniform finite-size expansion for the circular log-gas structure function

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

## 1. The result and its scope

The main extension is the uniform all-orders expansion in **Theorem 2**, including the first differential correction in the low-frequency band. We also derive the previously stated reciprocal polynomial pattern, without claiming priority for that pattern.

Consider the one-dimensional one-component log-gas at inverse temperature $\beta>0$ and density $\rho>0$. Use the bulk limit of the circular ensemble and write $S(k;\beta)$ for its structure function, i.e. the Fourier transform of the connected density covariance including the diagonal. Our convention is $\widehat f(k)=\int_{\mathbb R}f(x)e^{-ikx}\,dx$, so a test supported spectrally in the band below has variance $\int |\widehat f(k)|^2 S(k;\beta)\,dk/(2\pi)$.

**Theorem 1.** There are monic polynomials $p_j(x)\in\mathbb Q[x]$ of degree $j$, $p_0=1$, satisfying
$$
 p_j(1/x)=(-1)^j x^{-j}p_j(x),
$$
such that, for every $\beta>0$,
$$
 \boxed{\displaystyle \frac{\pi\beta}{|k|}S(k;\beta)
 =\sum_{j\ge0}p_j(\beta/2)\left(\frac{|k|}{\pi\beta\rho}\right)^j,\qquad
 0<|k|<\min(2\pi\rho,\pi\beta\rho).} \tag{1}
$$
The series converges absolutely and locally uniformly. This is the polynomial form originally conjectured in [Forrester–Jancovici–McAnally (FJM), (1.8)–(1.9)](https://arxiv.org/pdf/cond-mat/0002060#page=3). The band in (1) follows FJM's displayed (1.6) and (1.8), not the different factor of two in the arXiv abstract. The computation below is a recursion valid at every order. We make no claim about the unit-circle zero pattern noted for the first polynomials in FJM §8.

**Theorem 2.** Let $n$ points $z_i=e^{i\theta_i}$ have joint density proportional to $\prod_{i<j}|z_i-z_j|^\beta$, set $P_m=\sum_i z_i^m$, and put
$$
 \alpha=2/\beta,\quad t=m/n,\quad
 \mathcal S(t)=S(2\pi\rho t;\beta)/\rho \quad(t>0).
$$
Uniformly for integers $m\ge1$ with $t\le t_0<1$, there is an asymptotic expansion to every order in even powers of $n^{-1}$, beginning with
$$
 \frac1n\mathbb E|P_m|^2
 =\mathcal S(t)-\frac{1}{6\beta n^2}\,t^2\mathcal S''(t)
      + O_{\beta,t_0}(n^{-4}). \tag{2}
$$
Each coefficient is analytic along $0\le t<1$ (using the positive-frequency branch at zero), with remainder $O_{\beta,t_0,H}(n^{-2H-2})$ after the $n^{-2H}$ term.

### Prior results

* FJM derive the duality at rational coupling using the Calogero–Sutherland formula and compute through $j=9$. [Witte–Forrester, §§1, 3–4](https://arxiv.org/pdf/1409.6038#page=3) develop the loop equations systematically, give global moment expansions and state finite-moment duality in Proposition 4.7. [Forrester, (1.14)–(1.17)](https://arxiv.org/pdf/2006.00668#page=4) gives the next polynomial. We use a closed sector of the loop equations, and the finite Jack norm to justify the simultaneous limit and convergence to all orders. The point is not a new claim of duality or of the previously calculated coefficients.
* [Forrester–Shen (2023), (1.21)–(1.24)](https://arxiv.org/pdf/2306.00525#page=5) already describe the all-orders reciprocal form as known, citing the preceding works. We include an argument for convergence and identification with the bulk covariance.
* [Forrester–Shen, §3.3, (3.28)–(3.32)](https://arxiv.org/pdf/2505.09865#page=15) give the even expansion for $\beta=1,4$ on this band, and small-frequency evidence at general $\beta$ for the correction in (2). At $\beta=2$ the leading expression is exact by their (3.19). The first correction is the spectral counterpart on $0<t<1$ of [Forrester–Shen, (4.16) and Remark 4.1(2)](https://arxiv.org/pdf/2505.09865#page=23): the Fourier image of $-\partial_x^2(x^2\cdot)/(6\beta)$ is $-t^2\partial_t^2/(6\beta)$. We prove the stated low-frequency result only. It does not prove the full real-space pair-correlation or spacing-distribution assertions.

## 2. An exact triangular recursion in the expansion order

For a nonempty list $\nu=(a,\tau)$ of positive integers of sum $d$, write $P_\nu=\prod_{b\in\nu}P_b$ and
$$
 G_\nu=\frac{\mathbb E(P_\nu\overline{P_d})}{\alpha d}.
$$
If $\tau=(b_1,\ldots,b_q)$ and $\tau^{\hat i}$ deletes $b_i$, the relation we need is
$$
 \begin{split}
 G_{a,\tau}&=\mathbf1_{q=0}+\frac1n(\mathcal L G)(a,\tau),\\
 (\mathcal L G)(a,\tau)&=(1-\alpha)aG_{a,\tau}
 -\sum_{b=1}^{a-1}G_{b,a-b,\tau}
 +\alpha\sum_{i=1}^q b_i\big(G_\tau-G_{a+b_i,\tau^{\hat i}}\big).
 \end{split}\tag{3}
$$
In the last sum $G_\tau$ is needed only for nonempty $\tau$. To see (3), integrate the angular divergence of the vector with $i$th component $z_i^a P_\tau\overline{P_d}$ against the density, including its logarithmic derivative. The drift after dividing by $\mathrm i$ is
$$
 \alpha^{-1}\sum_{i<j}\frac{z_i+z_j}{z_i-z_j}(z_i^a-z_j^a)
 =\alpha^{-1}\left((n-a)P_a+\sum_{b=1}^{a-1}P_bP_{a-b}\right).
$$
Derivatives on the other positive traces merge two indices. The derivative on the negative trace gives $-d P_\tau \overline{P_{d-a}}$ with $P_0=n$. This yields (3); integration by parts is legitimate for every $\beta>0$ since the pair factors are bounded absolutely continuous in each angle with integrable derivative, and the drift displayed after pairing is polynomial.

For fixed maximum sum there are only finitely many lists, and the linear system has invertible constant term at $1/n=0$. Its convergent expansion for large $n$ is therefore
$$
 G_\nu=\sum_{j\ge0}n^{-j}G_j(\nu),\qquad
 G_0(\nu)=\mathbf1_{\ell(\nu)=1},\qquad G_{j+1}=\mathcal L G_j. \tag{4}
$$
One may take ordered lists and distinguish the first entry. The coefficients are symmetric in all entries since this is true at every integer $n$ for the actual moments.

**Polynomial and parity facts.** For each length, $G_j$ is a polynomial in the entries of total degree at most $j$, with powers of total degree congruent to $j$ modulo two. Its coefficients are polynomials in $\alpha$ of degree at most $j$ with rational coefficients. Except for $G_0$ at length one, it vanishes if any entry is zero.

Here and below statements at zero entries refer to polynomial continuation. The degree bounds follow by induction using Faulhaber summation in (3). Vanishing follows by setting $a=0$: the continued split sum is then $-G_j(0,0,\tau)=0$ by induction, and each merge cancels its deletion because the coefficients are symmetric. The first term vanishes. For parity, the split integrand $G_j(b,a-b,\tau)$ vanishes at both endpoints, so the continued sum from $1$ to $-a-1$ at negated arguments is minus the reversed sum with endpoints included, and has parity $j+1$. Equivalently, Euler–Maclaurin on polynomials contributes just the integral and the odd-derivative differences. Every other operation visibly flips parity. Polynomial identities used here extend from positive integer entries since that grid is Zariski dense.

In particular
$$
 G_j(m)=\sum_{0\le h\le j/2} c_{j,h}(\alpha)\,m^{j-2h},
 \qquad c_j(\alpha):=c_{j,0}(\alpha), \tag{5}
$$
for the one-entry list. At $\alpha=0$, all higher-length polynomials are zero by (3), and $G_j(m)=m^j$. Thus $c_j(0)=1$.

## 3. The analytic bound and reciprocity

For each $m\ge1$ the analytic germ of $G_{(m)}$ in $t=m/n$ has the representation
$$
 F_m^\alpha(t)=
 \sum_{\lambda\vdash m}\pi_m^\alpha(\lambda)
 \prod_{b\in\lambda}
   \frac{1+c(b)t/m}{1+(c(b)+\alpha-1)t/m},\quad
 \pi_m^\alpha(\lambda)=
 \frac{\alpha m\prod_{b\ne(1,1)}c(b)^2}{J_\alpha(\lambda)},\tag{6}
$$
where for a box $b=(i,j)$, $c(b)=\alpha(j-1)-(i-1)$, and
$J_\alpha(\lambda)=\prod_b(\alpha a_b+l_b+1)(\alpha a_b+l_b+\alpha)$
for arm and leg lengths $a_b,l_b$. This is the finite Jack moment formula of [Jiang–Matsumoto, §§4–5](https://arxiv.org/pdf/1102.4123#page=11), initially for integers $n\ge m$. In their normalization the infinite squared norms of the integral-form Jacks are $J_\alpha$ and the coefficient of $P_m$ in degree $m$ is the noninitial content product. The latter follows also by taking the coefficient of $u$ in [Stanley's specialization at all power sums $u$, Theorem 5.4](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=18). Parseval for $P_m$ of squared infinite norm $\alpha m$ gives $\sum\pi_m^\alpha=1$; the product in (6) is the circular-to-infinite norm ratio. Equality at large integer $n$ identifies the germ from (4), by analyticity at zero.

All numbers $(c(b)+\alpha-1)/m$ lie in $[-1,\alpha]$. On every compact subset of
$$
 \Omega_\alpha=\mathbb C\setminus\big((-\infty,-1/\alpha]\cup[1,\infty)\big)
$$
the denominators in (6) are uniformly bounded away from zero. Each factor has modulus at most $1+C/m$, so the family is locally uniformly bounded there. By (4)–(5),
$$
 [t^j]F_m^\alpha(t)=\sum_h c_{j,h}(\alpha)m^{-2h}\longrightarrow c_j(\alpha).
$$
Normal families and uniqueness by Taylor series give locally uniform convergence on the slit domain to $F^\alpha(t)$ with these Taylor coefficients. In particular its series converges in $|t|<\min(1,1/\alpha)$.

Transposing the diagram and replacing $\alpha$ by $1/\alpha$ replaces $c$ by $-c/\alpha$, $J_\alpha$ by $\alpha^{-2m}J_\alpha$, and keeps the probability weight unchanged. Thus
$$
 F_m^\alpha(t)=F_m^{1/\alpha}(-\alpha t),\qquad
 c_j(\alpha)=(-\alpha)^j c_j(1/\alpha).
$$
Putting $p_j(x)=x^j c_j(1/x)$ gives monic polynomials by §2, satisfying the asserted reciprocity. For example the first three after $p_0$ are $x-1$, $(x-1)^2$, $(x-1)^3+x(x-1)/6$.

## 4. Identification with the physical structure function

Use the [Killip–Stoiciu bulk convergence theorem, Definition 1.6 and Theorem 1.7(ii)](https://arxiv.org/pdf/math-ph/0608002#page=4) in the density-$\rho$ normalization. Namely, unfold the circular sample periodically onto $\mathbb R$ with period $L=n/\rho$, mapping $\theta$ to $L\theta/(2\pi)$; its local weak limit is the bulk log-gas. We justify passage of variances, to avoid assuming convergence of a Fourier transform at a point from local weak convergence.

The counts in intervals of length one have uniformly bounded fourth moments. Indeed choose a fixed small $c>0$ depending on $\rho$ and let $M=\lfloor cn\rfloor$. For $n$ sufficiently large, a translated normalized Fejér kernel
$$
 M^{-2}\left|\sum_{j=0}^{M-1}e^{ij\theta}\right|^2
$$
is bounded below by a positive constant on the angle interval in question, provided $c\rho<1/4$. Its sum over the points, up to the translation phases, is $n/M$ plus twice the real part of
$Y=M^{-1}\sum_{j=1}^{M-1}(1-j/M)P_j$.
Take also $c<1/8$. The circular squared norm of $Y^2$ is at most a constant times its infinite Jack squared norm: every degree $d\le 2M$ has norm ratios bounded by a constant by the product in (6) with $m=d$ and $t=d/n$, and degrees are orthogonal. The infinite squared norm is the fourth absolute moment of $Y$ with $P_j$ replaced by independent circular complex Gaussians of variances $\alpha j$, hence bounded. This proves the count estimate, with small $n$ absorbed by a constant. It holds also for the limiting process by lower semicontinuity on open intervals (or by continuous cutoff majorants on slightly larger intervals). Consequently statistics of Schwartz tests converge with their second moments: use continuous compact cutoffs and uniform fourth moments first, then sum the $L^2$ tail bounds over unit intervals with the rapidly decaying test envelope.

Take a Schwartz function $f$ with smooth Fourier transform compactly supported in $|k|<2\pi\rho$. The variance of its unfolded statistic is, by the Fourier series of the periodization and rotation invariance,
$$
 \frac1{L^2}\sum_{m\ne0} |\widehat f(2\pi m/L)|^2\,\mathbb E|P_{|m|}|^2 .
$$
For $1\le m<n$ the last factor equals $\alpha m F_m^\alpha(m/n)$ by (6). The Riemann sum converges by local uniform convergence of $F_m^\alpha$, with any bounded set of indices negligible. Thus on this band the covariance spectral measure has continuous density, in our convention,
$$
 S(k;\beta)=\rho\,\alpha t F^\alpha(t),\qquad t=|k|/(2\pi\rho).
 \tag{7}
$$
Indeed the limiting variance identifies it by polarization. Inserting the series of §3 gives (1). For $1/\alpha<1$, (7) also gives the analytic continuation along the positive real branch beyond that disk, up to $t=1$.

## 5. All-orders finite-size bounds

The formal parity in (5) does not by itself justify (2) for growing $m$. We give the uniformity argument. Choose a conformal map $\psi$ of the open unit disk onto $\Omega_\alpha$ with $\psi(0)=0$; this slit domain is simply connected, for example by applying the Möbius transformation $(1+\alpha t)/(1-t)$ followed by the principal square root. Write
$$
 [w^j]F_m^\alpha(\psi(w))=Q_j(1/m).
$$
By (5), $Q_j$ is an even polynomial of degree at most $j$, independent of $m$. For each $0<R<1$, Cauchy's estimate and (6) give
$$
 \sup_{m\ge1}|Q_j(1/m)|\le C_R R^{-j}.
$$
We claim that for every fixed $H\ge0$, $j\ge1$,
$$
 \left|Q_j(1/m)-\sum_{h=0}^H [x^{2h}]Q_j(x)\,m^{-2h}\right|
 \le C_{H,R}R^{-j}(j^4/m)^{2H+2}. \tag{8}
$$
Take $M=\lceil 8j^2\rceil$. On $[0,1/M]$ the mesh $\{0\}\cup\{1/l:l\ge M\}$ has gaps at most $M^{-2}$. Markov's polynomial inequality bounds the derivative by $2j^2 M$ times the supremum on this interval. Hence that supremum is at most twice the mesh supremum, which is bounded by $C_R R^{-j}$ including the limit at zero. Iteration bounds the $q$th derivative there by $2C_R R^{-j}(2j^2M)^q$. For $m\ge M$ Taylor's formula through $2H+1$ gives (8); for $m<M$ the original mesh bound on $Q_j(1/m)$ and the derivative bounds at zero give the same conclusion since $j^4/m$ is bounded below by a positive constant.

Summing (8) on $|w|\le R_0<R$ yields analytic functions $B_h(t)$ on the slit domain defined by
$$
 B_h(\psi(w))=\sum_{j\ge2h}[x^{2h}]Q_j(x)\,w^j .
$$
The fixed-order coefficient bounds above ensure local uniform convergence. Their Taylor expansions near $t=0$ are $\sum_{j\ge 2h}c_{j,h}(\alpha)t^j$ by formal substitution, so $B_0=F^\alpha$. The summed remainder is
$O_{H,R_0,R}(m^{-2H-2}|w|^{2H+2})$
because it vanishes termwise at degrees $j<2H+2$. For $0\le t=m/n\le t_0<1$, the inverse images satisfy $|w|\le R_0<1$ and $|w|\le C t$. Therefore
$$
 F_m^\alpha(m/n)=\sum_{h=0}^H n^{-2h}\frac{B_h(t)}{t^{2h}}+O_{\alpha,t_0,H}(n^{-2H-2}),
 \tag{9}
$$
with removable singularities at zero. This proves the even expansion.

## 6. The universal first correction

Let $g_j$ and $h_j$ be the homogeneous parts of $G_j$ of degrees $j$ and $j-2$, respectively, with negative degrees zero. Let $\mathcal A$ be (3)'s operator with the split sum replaced by $\int_0^a db$, and put
$$
 (Dg_j)(\nu)=\partial_x g_j(x,\nu)|_{x=0}.
$$
Taking the two highest possible degrees in (3) gives
$$
 g_{j+1}=\mathcal A g_j,\qquad
 h_{j+1}=\mathcal A h_j+\tfrac16 Dg_j .
$$
Indeed for the split integrand the endpoint values are zero. Its derivative at $b=0$ is $\partial_x g_j(0,a,\tau)$ in first-variable notation, since the second-variable derivative of $g_j(0,a,\tau)$ vanishes. Its derivative at $b=a$ is the negative by symmetry. The Euler–Maclaurin term is their difference divided by $12$, and the split sum occurs with a minus sign.

For every nonempty $\nu$, differentiating $g_{j+1}(x,\nu)$ at $x=0$ gives
$$
 (Dg_{j+1})(\nu)=-\alpha\sum_i\nu_i\partial_{\nu_i}g_j(\nu)
 =-\alpha j\,g_j(\nu).
$$
The self term has zero derivative because $g_j(0,\nu)=0$, and the integral has zero derivative by vanishing at $(0,0,\nu)$. Thus only the mergers contribute. Since $Dg_0=0$, induction gives
$$
 h_j=-\frac{\alpha}{12}(j-1)(j-2)g_{j-2}\quad(j\ge2).
$$
Consequently $B_1(t)=-\alpha t^2 (2t(F^\alpha)'(t)+t^2(F^\alpha)''(t))/12$, first by the Taylor series and then by continuation. Multiplying (9) by $\alpha t$ and using (7) proves (2).
