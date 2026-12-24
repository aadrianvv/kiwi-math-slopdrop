# Simultaneous divergence of Fourier degree sums at the critical Hölder exponent

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r540.md). This is not peer review or formal verification.

We strengthen a known negative answer, not the original priority claim. Put $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ with normalized measure, and
$$
 p_f(n)=|\widehat f(n)|^2,\qquad \widehat f(n)=\int f(x)e^{-inx}\,\frac{dx}{2\pi}.
$$
For circle-valued $f$, $p_f$ is a probability on $\mathbb Z$.

[Brezis, Open Problem 5.6](https://ems.press/content/serial-article-files/40170#page=18) asks about universal summation of the degree at low regularity, with weights $m_\varepsilon(n)=n\sigma_{n,\varepsilon}$ bounded in $n$ for each $\varepsilon>0$ and tending to $n$ at every fixed frequency. [Cieszyński](https://arxiv.org/abs/2607.23598) answered negatively below exponent $1/3$, and [Frank–Ivanisvili, Theorem 1.1](https://arxiv.org/pdf/2607.25862#page=2) already answered negatively at $1/3$. Their Remark 1.2(d) notes the issue of prescribing degree zero. Our point is that one can prescribe *any* degree and force actual **divergence**, even simultaneously for countably many methods. We also allow unbounded rows under an absolute summability condition.

For the single sine-method case \(m_\varepsilon(n)=\sin(n\varepsilon)/\varepsilon\), [Kahane, Proposition P4 (2005)](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2005.05.016.pdf#page=3) already constructed degree-zero critical Hölder examples with any prescribed finite limit; [Kahane (2011), printed p. 77, equations (8)–(9)](https://www.impan.pl/shop/en/publication/transaction/download/product/85999#page=3) also records nonconvergence of this same method at the critical exponent. Here divergence means failure of the Cauchy criterion, not necessarily unboundedness. The retained assertion is for one map against a given countable list of procedures, with arbitrary prescribed degree.

**Theorem.** Let any countable list of sequences of complex multipliers $(m_\ell)_{\ell\ge1}$ be given. In each sequence suppose
$$
 m_\ell(n)\longrightarrow n \quad(n\in\mathbb Z),\qquad
 \sum_{n\in\mathbb Z}|m_\ell(n)|p_f(n)<\infty
 \quad\text{for every fixed }\ell\text{ and every }f\in C^{0,1/3}(\mathbb T;S^1).
 \tag{1}
$$
For every $d\in\mathbb Z$ and $r>0$ there exists a real $h$ of $C^{0,1/3}$ norm below $r$ such that $f(x)=e^{idx+ih(x)}$ has degree $d$ and for **each** sequence in the list,
$$
 \lim_{L\to\infty}\ \sup_{k,\ell\ge L}
 \left|\operatorname{Re}\sum_n (m_k(n)-m_\ell(n))p_f(n)\right|\ge c(r)>0 .
 \tag{2}
$$
In particular one can take any prescribed sequence $\varepsilon_\ell\downarrow0$ for each of countably many Brezis processes. This concerns linear summation, not recovery by arbitrary nonlinear functions of the coefficient moduli (Open Problem 5.5).

The proof uses Baire category and phase averaging, ideas also present in the prior work. In place of an exact autocorrelation synthesis we randomize a three-wave interaction using integer splittings of dyadic frequencies. Averaged third-order terms telescope and all mixed-scale errors converge uniformly in the signs. A sign switch then separates two arbitrarily late summation rows.

## 1. Absolute rows

It suffices to work with real rows by taking real parts. We record that for an individual row $m$, absolute summability as in (1) is equivalent to
$$
 \sum_{N=1,2,4,\ldots} N^{-2/3}\max_{N\le |n|\le 2N}|m(n)|<\infty .
 \tag{3}
$$
Sufficiency follows from Parseval on $f(x+1/N)-f(x)$, since $|e^{in/N}-1|$ is bounded below on this shell. In particular the row functional is continuous for uniform convergence on any bounded $C^{0,1/3}$ family, by uniform summability of the tails.

For necessity, consider products
$$
 \prod_N \exp(i b_N\sin(n_N x+\theta_N)),
 \qquad N\le n_N\le 2N,\quad b_N=aN^{-1/3},\quad \theta_N\in\mathbb T ,
$$
over the same dyadic $N$, with $a>0$ a small absolute constant. The phases have uniformly bounded $C^{0,1/3}$ norm, by summing $C a N^{-1/3}\min(1,N|x-y|)$ for their increments. Use the compact product of the finite frequency choices and phase circles. The maps vary continuously in the uniform norm. The sums with $|m|$ are lower semicontinuous, hence by Baire uniformly bounded on a nonempty open cylinder if finite everywhere. Fix a prefix therein; all remaining frequencies and phases are free. The prefix has spectral mass at zero at least $1/2$, since its phase has sup norm $O(a)$.

For any fixed tail frequencies average over independent uniform tail phases. The expected spectrum is the convolution of the prefix spectrum with the one-factor spectra: a uniform rotation of a factor kills distinct Fourier indices in the squared modulus. This identity passes from finite to infinite products by uniform convergence of the maps; the spectral probabilities converge in $\ell^1$ by Parseval and Cauchy–Schwarz. Each factor has spectral mass $\ge1-Cb_N^2$ at zero and $\ge c b_N^2$ at each of $\pm n_N$, by Taylor expansion. Thus the averaged spectrum dominates a fixed positive multiple of
$\sum_{\rm tail} b_N^2(\delta_{n_N}+\delta_{-n_N})$: retain just the disjoint events of a single nonzero selection with zero prefix, using $\prod_N(1-Cb_N^2)>0$. Tonelli and independent maximizing choices on each shell give (3).

Consequently individual rows are $O_m((1+|n|)^{2/3})$. Moreover if $P$ is a fixed rapidly decreasing probability, the row
$$
 M(t)=\sum_k P(k)m(d+k+t)
 \tag{4}
$$
also satisfies (3). Indeed for $|d+k|\le N/2$ at most a fixed number of neighboring dyadic shells suffice for $N\le|t|\le2N$; the remaining $k$ give a rapidly decreasing contribution by the polynomial bound. The same argument works with $|m|$.

## 2. Compact family and a cylinder

Use dyadic $N=2^j$, $j\ge0$. At each scale independently allow the zero phase, a one-wave phase
$$
 b_N\sin(nx+\theta),\quad N\le n\le 2N,
$$
or a signed triple phase
$$
 \pm b_N\big(\sin(nx+\theta)+\sin(mx+\phi)
               +\sin((n+m)x+\theta+\phi)\big),\qquad N\le n,m\le2N .
 \tag{5}
$$
Here the integer $m$ in (5) denotes a frequency only. Use the compact product $X$ of these choices, with the finite alternatives disjoint and the angles taken on circles. Let $h$ be the sum of phases. As in §1, $\|h\|_{C^{0,1/3}}\le C a$. Fix $a>0$ sufficiently small in absolute terms as below and small enough that $Ca<r$.

We prove (2) with $c(r)=a^3$ by finding, for every single sequence and every $L$, an open dense set in $X$ on which some two rows at indices $\ge L$ differ by more than $a^3$. Openness follows from §1. If density fails there is a nonempty open cylinder on which **all** such differences are at most $a^3$. Fix a prefix through $j_0-1$ in this cylinder, leaving all choices for $j\ge j_0$ free. Write $f_0$ for the exponential of $i$ times this finite phase sum, without the monomial, and $P=p_{f_0}$. Then $P$ decreases rapidly and $P(0)>1/2$ by smallness of $a$.

Let $M_\ell$ be (4) and let $g$ be the exponential of $i$ times any tail phase sum. Translating $g$ in the domain is allowed by the angle parameters in (5). Averaging these translates in $e^{idx}f_0g$ gives the convolution law as before. Accordingly
$$
 \left|\sum_t(M_k(t)-M_\ell(t))p_g(t)\right|\le a^3
 \qquad (k,\ell\ge L).
 \tag{6}
$$
All averages are justified by §1, including for absolute values, since the family has a common Hölder bound.

## 3. A uniform polynomial bound

Set $s=7/6$. We first show
$$
 \sup_{\ell\ge L,t\in\mathbb Z}\frac{|M_\ell(t)|}{(1+|t|)^s}<\infty,
 \qquad M_\ell(t)\longrightarrow d+t.
 \tag{7}
$$

Here are the elementary spectral computations needed. Write $\delta_n^\pm=\delta_n\pm\delta_{-n}$, where $\delta_n$ is unit mass. For a single positive-sign block (5) with independent uniform $\theta,\phi$, the expected spectrum is
$$
 \delta_0+\frac{b_N^2}{4}(\delta_n^++\delta_m^++\delta_{n+m}^+-6\delta_0)
 +\frac{b_N^3}{4}(\delta_{n+m}^--\delta_n^--\delta_m^-)+E.
 \tag{8}
$$
For a negative sign the probability is reflected. The error satisfies
$$
 \sum_t(1+|t|/N)^s|E(t)|\le C b_N^4 .
 \tag{9}
$$
Indeed use two independent variables $z,w$ on the unit circle and the Laurent polynomial
$$
 H=(z-z^{-1}+w-w^{-1}+zw-z^{-1}w^{-1})/2.
$$
Square the moduli of the coefficients of $\exp(b_N H)$ and push the resulting probabilities forward by $(u,v)\mapsto un+vm$. The independent angles kill cross terms even in case of colliding frequencies. In the linear and quadratic terms of the exponential the relevant coefficients of $H$ are $1/2$ at $z,w,zw$ and those of $H^2$ are $-1/2,-1/2,1/2$, respectively. This gives (8), including the reflected signs by parity of $H$, and the constant term by total mass. The Taylor expansion with remainder is valid in the Fourier $\ell^1$ norm with weight $(1+|u|+|v|)^s$ by submultiplicativity; pointwise products of coefficient sequences also respect that bound. This gives (9). For one wave the corresponding expansion is $\delta_0+(b_N^2/4)(\delta_n^+-2\delta_0)$ with error (9), by the same computation.

Take $B=M_\ell-M_L$ for any $\ell\ge L$ and $A=\sup_{|t|\ge1}|B(t)|/|t|^s$, finite for this row by §1. Let $B_e,B_o$ be the even and odd parts. The zero tail gives $|B(0)|\le a^3$. A single wave and (9) give
$$
 |B_e(t)|\le C_a N^{2/3}+ C A b_N^2 N^s
 \quad(N\le t\le2N,\ j\ge j_0).
 \tag{10}
$$
For the triple use the half-difference of (8) and its reflection. Whenever $2N\le t\le4N$, choose $n=\lfloor t/2\rfloor$, $m=t-n$. Then (6), (8), (9) give
$$
 |B_o(t)-B_o(n)-B_o(m)|\le C_a N+C A b_N N^s .
 \tag{11}
$$
The constants multiplying $A$ are absolute. For the finitely many small $t$ these bounds need a uniform starting estimate. We supply it next; one cannot simply assume the averages (4) converge.

Since $P(0)>1/2$, the smooth Fourier series of $P$ never vanishes. Its reciprocal has rapidly decreasing coefficients $Q$, so $Q*P=\delta_0$. Writing $T=m_\ell-m_L$ for the original row difference, we have $T(d+t)=\sum_k Q(k) B(t+k)$ and hence
$$
 |T(d+t)|\le C_P(1+A)(1+|t|)^s .
 \tag{12}
$$
All identities follow by absolute convergence for each row. If $A$ were unbounded along a subsequence, divide (12) by $A$ there. Pointwise convergence of the original rows gives $T(d+t)/A\to0$ for every $t$; (4), (12) and rapid decay of $P$ then give $B(t)/A\to0$ at each fixed $t$. In particular every finite starting range contributes $o(1)$ to the normalized supremum. At larger $t$, (10) and (11) together bound $|B(\pm t)|/(At^s)$ by
$$
 (2/3)^{s-1}+C(a+a^2)+O_a(1/A),
$$
since $n,m\le 2t/3$ and $n+m=t$. Take $a$ so small that this is strictly below one for large $A$, a contradiction to the supremum. Thus $A$ is uniformly bounded. Now (12) and dominated convergence in (4) give $M_\ell(t)\to d+t+\sum_k kP(k)=d+t$, where $\sum kP(k)=0$ by Parseval applied to the smooth degree-zero prefix. This proves (7).

## 4. Randomized dyadic frequencies

For dyadic $N$ let $D_N$ be the probability assigning weight $1/N$ to $N<k<2N$ and $1/(2N)$ to each endpoint $N,2N$. Write $D_N^\pm=D_N\pm \check D_N$ with reflection $\check D_N(t)=D_N(-t)$. Choose the parent $k$ with law $D_{2N}$, then use balanced children $\lfloor k/2\rfloor,\lceil k/2\rceil$ in random order. Both have law $D_N$: an interior child receives the even parent and half of each adjacent odd parent, and endpoint masses are halved.

Use these choices independently at all tail scales, with independent uniform angles, and deterministic signs $\theta_j\in\{-1,1\}$. The averaged spectrum is the convolution of probabilities $p_j=\delta_0+e_j$ where (8) gives
$$
 e_j=\frac{b_N^2}{4}(2D_N^++D_{2N}^+-6\delta_0)
      +\theta_j\frac{a^3}{4N}(D_{2N}^--2D_N^-)+E_j ,
 \tag{13}
$$
with (9) for $E_j$. The infinite convolution converges in $\ell^1$ since $\|e_j\|_1\le C N^{-2/3}$. It is the actual expectation by uniform convergence of the phase series and finite-product independence.

We need the following separation:
$$
 \mathop{*}_{j\ge j_0}p_j
 =\delta_0+\sum_{j\ge j_0}
 \left[\frac{b_N^2}{4}(2D_N^++D_{2N}^+-6\delta_0)
      +\theta_j\frac{a^3}{4N}(D_{2N}^--2D_N^-)\right]+R_\theta ,
 \tag{14}
$$
where the remainders $R_\theta$ form a relatively compact family in $\ell^1((1+|t|)^s)$. In particular
$$
 \sum_t M_\ell(t)R_\theta(t)\quad\text{converges uniformly in }\theta
 \tag{15}
$$
by (7) and finite nets.

To prove this, put $U_j=(*_{j_0\le i<j}p_i)-\delta_0$. It has total mass zero and $\ell^1$ norm at most two. Its absolute moments of orders $v=1,s$ are at most $C_v N^{v-2/3}$: each earlier probability at scale $H$ has $v$th moment at most $C_v H^{v-2/3}$ by (13), and Minkowski's inequality for the sum of the independent increments gives the claim after a geometric sum of their $v$-norms.

For $\tau_k$ denoting translation and $D=D_N,D_{2N}$ or either reflection,
$$
 \|\tau_kD-D\|_{\ell^1((1+|t|)^s)}
 \le C(N^{s-1}|k|+|k|^s).
$$
For $|k|\le N$ use the total variation bound $O(|k|/N)$ in unweighted $\ell^1$ and the support bound $O(N)$; otherwise use both support bounds directly. By the zero mass this implies
$\|D*U_j\|_{\ell^1((1+|t|)^s)}\le C N^{s-2/3}$.
The same estimate for $\delta_0*U_j$ follows from the moment bound. By (9) and $(1+|x+y|)^s\le C_s((1+|x|)^s+|y|^s)$ we therefore have
$$
 \|e_j*U_j\|_{\ell^1((1+|t|)^s)}
   +\|E_j\|_{\ell^1((1+|t|)^s)}
 \le C N^{s-4/3}.
$$
Since $s<4/3$, the series of these terms converges absolutely and uniformly in the signs. Telescoping finite convolution products gives (14) with $R_\theta=\sum_j(E_j+e_j*U_j)$. Each partial sum depends on finitely many signs, proving relative compactness.

## 5. A single moving sign switch

For $N=2^j$ let
$$
 A_\ell(j)=\frac1{2N}\sum_t M_\ell(t)D_N^-(t).
$$
By (7) and the mean $3N/2$ of $D_N$,
$$
 A_\ell(j)\to3/2\quad(\ell\to\infty,\ j\text{ fixed}),\qquad
 A_\ell(j)\to0\quad(j\to\infty,\ \ell\text{ fixed}),
$$
the second assertion by §1. Evaluate (14) against $M_\ell$ and subtract the same expression with every sign reversed, dividing by two; call the result $F_\ell(\theta)$. All series can be paired for each fixed row: (3) handles the even terms, the cubic series is absolutely convergent by the individual $O_\ell((1+|t|)^{2/3})$ bound, and (7) handles the remainder. By (6) and averaging, $|F_\ell(\theta)-F_k(\theta)|\le a^3$ for every $\ell,k\ge L$. But (13)–(15) give
$$
 F_\ell(\theta)=a^3\sum_{j\ge j_0}\theta_j(A_\ell(j+1)-A_\ell(j))
                 +H_\ell(\theta),
$$
where $H_\ell$ converges uniformly in $\theta$. Choose signs positive up to but not including $J$, negative thereafter. The displayed sum without the factor $a^3$ is exactly $2A_\ell(J)-A_\ell(j_0)$. Take $\ell\to\infty$, then for each such $\ell$ choose $J>j_0$ with $|A_\ell(J)|$ arbitrarily small, then $k>\ell$ with $A_k(J)$ arbitrarily close to $3/2$. Along these choices $|F_k-F_\ell|\to3a^3$, a contradiction.

We have proved the required open density. Baire's theorem over all $L$ and all sequences in the countable list gives a common parameter and proves (2). $\square$
