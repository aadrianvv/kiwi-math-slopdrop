# Two-factor representations of continuous functions: uniform versus absolute Fourier convergence

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r457.md). This is not peer review or formal verification.

Proposed proof, not externally reviewed.

All function spaces are complex, on $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ with normalized measure $dm=dt/(2\pi)$. Write $P_I$ for Fourier projection on an integer interval $I$, $S_n=P_{[-n,n]}$, and $U$ for the space of uniformly convergent symmetric Fourier series with $\|f\|_U=\sup_n\|S_n f\|_\infty$. Let $A$ be the Wiener algebra of absolutely convergent Fourier series. Write $V$ for the completion of trigonometric polynomials under
$$
\|v\|_V=\sup_{I\ {\rm finite\ interval}}\|P_I v\|_\infty .
$$
Thus $V\subset U\subset C(\mathbb T)$, and members of $V$ have uniformly convergent Fourier series even with the two endpoints tending independently to infinity. These are genuine spaces of functions: the norm on polynomials dominates the uniform norm and each interval sum passes to a uniform limit, identifying the completion isometrically with its image.

[Olevskiĭ (1987), pp.798–800](https://www.mathnet.ru/eng/dan7877) proved that every continuous $f$ can be written $f=\varphi_1\varphi_2+\varphi_3$ with all three functions in $U$, even with opposite half-line spectra on the two factors. [Lebedev (2018), Remark 1](https://arxiv.org/pdf/1807.03949#page=9) asks whether $\varphi_3$ can be omitted, and whether one can require $\varphi_1\in A$ in the three-function representation. The answers are **yes** and **no**, respectively.

**Theorem 1.** For every $f\in C(\mathbb T)$ and $0<\varepsilon\le1$, there are $a,b\in V$ with
$$
f=ab,\qquad \|a\|_V+\|b\|_V\le C\sqrt{\|f\|_\infty},
\qquad
e^{-\varepsilon}\sqrt{|f|}\ \le\ |a|,\ |b|\ \le\ e^\varepsilon\sqrt{|f|}.
\tag{1}
$$
Here $C$ is absolute. Both factors have exactly the zeros of $f$. We do not retain the half-line restrictions, which in general are impossible for a pure product (§4). We do not assert real factors for a real input.

**Theorem 2.** Even the space of finite sums of products $g h$, $g\in A$, $h\in U$, is meagre in $C(\mathbb T)$. This includes all $g h+u$ with $u\in U$.

The two proofs are independent. For Theorem 1 we change a pair of smooth approximants by fast oscillations whose means are the old pair, but whose product is the new desired product. Different oscillations are used for relative corrections and to start the factors near zeros. For Theorem 2 we use localized Dirichlet kernels with disjoint ranges of problematic modulations.

## 1. An oscillation estimate, uniform in all interval cutoffs

If $W(t,u)=\sum_j W_j(t)e^{iju}$ is smooth on $\mathbb T^2$, put
$$
\|W\|_{\mathcal W}=\sum_j\|W_j\|_\infty .
$$
This norm is submultiplicative. If $W_0=0$, then
$$
\limsup_{N\to\infty}\|W(t,N\sin t)\|_V\le C\|W\|_{\mathcal W}.
\tag{2}
$$
Only the threshold for $N$ depends on higher derivatives.

Here is a proof. For a smooth amplitude $p$ and $T\ge2$, we have
$$
\|p(t)e^{\pm iT\sin t}\|_V
 \le C\big(\|p\|_\infty+ T^{-1/3}\log(2T)\|p'\|_\infty\big).
\tag{3}
$$
Indeed the geometric sum kernel reduces every interval sum, at evaluation point $s$, to two principal values with independent linear modulations. Replacing the periodic denominator by its singular part costs $O(\|p\|_\infty)$ since $1/(1-e^{ih})-i/h$ is bounded on $[-\pi,\pi]$ off zero. We must bound
$$
{\rm pv}\int_{-\pi}^{\pi} p(s+h)e^{i\theta(h)}\,\frac{dh}{h},
\qquad \theta(h)=\pm T\sin(s+h)+\tau h
$$
uniformly over $\tau$. Write $v=|\sin s|$ and $r=\min(T^{-1/3},(Tv)^{-1/2})$, omitting the second term when $v=0$. On $|h|\le r$ replace $p$ by $p(s)$ and the phase by its linearization. The errors after integration are $O(r\|p'\|_\infty)$ and $O(\|p\|_\infty T(vr^2+r^3))$, respectively. The remaining principal value is bounded by the bounded sine integral times $2\|p\|_\infty$.

On an interval where $|\theta''|\ge B>0$ the unweighted oscillatory integral is $O(B^{-1/2})$, uniformly on subintervals, by removing $|\theta'|\le\sqrt B$ and integrating by parts on either side. On any subinterval of $[-\pi,\pi]$ we also have the uniform bound $O(T^{-1/3})$: remove $|\sin(s+h)|\le T^{-1/3}$ at a cost $O(T^{-1/3})$ in length and use the preceding estimate on the bounded number of complementary pieces.

On each dyadic piece $H\le |h|\le2H$, starting at $r$ and clipping the last piece, partial summation costs at most $C(\|p\|_\infty/H+\|p'\|_\infty)$ times the unweighted bound. For $2H\le v/2$ that bound is $O((Tv)^{-1/2})$, and here $r=(Tv)^{-1/2}$. On the other pieces it is $O(T^{-1/3})$ and $H\gtrsim T^{-1/3}$ (if $r<T^{-1/3}$ then $v>T^{-1/3}$). The geometric sums and the $O(\log(2T))$ derivative contributions prove (3). Apply it to $p=W_j$, $T=|j|N$ for $j\ne0$. The derivative error tends to zero after summing since $W$ is smooth, proving (2).

## 2. Balanced factorization, including arbitrary zero sets

Normalize $\|f\|_\infty=1$; the zero function is trivial. On $\Omega=\{t:f(t)\ne0\}$ choose a positive smooth function $G$ with
$$
e^{-\varepsilon/4}\sqrt{|f|}\le G\le e^{\varepsilon/4}\sqrt{|f|},
\qquad B=f/G .
$$
Choose positive numbers $\delta_n<1/100$ with $\sum_{n\ge1}\delta_n\le\varepsilon/16$, for instance $\delta_n=\varepsilon 2^{-n-6}$, and smooth complex functions $B_n$ on $\Omega$ satisfying
$$
|B_n/B-1|\le\delta_n^2/100 .
$$
We use the displayed geometric choice. The smooth relative approximations are available by a locally finite smooth partition of unity on $\Omega$, taking nearby constant values on arcs small enough for the indicated relative errors. Neither $G$ nor $B_n$ needs any smoothness at the boundary of $\Omega$. They are all bounded by $2\sqrt{|f|}$ on $\Omega$.

Let
$$
J(s)=\int e^{is\sin u}\,dm(u),
$$
a real function with a first positive zero $\sigma$; for instance the series $\sum_{j\ge0}(-s^2/4)^j/(j!)^2$ gives $J(3)<0$ by the alternating series bound. Put $s_0=\sigma,\ \rho_0=0$. For $n\ge1$ choose smooth $0\le s_n\le\sigma$ on the circle, zero where $|f|\ge4^{-n}$ and equal to $\sigma$ where $|f|\le 4^{-n}/2$. This is smooth separation of disjoint closed sets. Set $\rho_n=J(s_n)$. Then $0\le\rho_n\le1$, its support is compact in $\Omega$, and
$$
\rho_n\rho_{n-1}=\rho_{n-1}.
\tag{4}
$$
All expressions below multiplied by such cutoffs are extended by zero outside $\Omega$.

We construct smooth nowhere-zero $Z_n$ on $\Omega$, starting at $Z_0=1$. The consecutive pairs have form
$$
a_n=\rho_n G Z_n,\qquad b_n=\rho_n B_n/Z_n ,
\tag{5}
$$
with $(a_0,b_0)=(0,0)$. They are smooth on the whole circle. In particular $a_n b_n=\rho_n^2 G B_n$ regardless of the oscillations. We require the modulus bounds
$$
e^{-4\sum_{k<n}\delta_k}\le |Z_n|\le e^{4\sum_{k<n}\delta_k}
\tag{6}
$$
and summable $V$ norms of the increments. We perform each stage in two steps.

### Relative correction on the old support

Skip this step for $n=1$, putting $\widetilde Z=Z_0$. For $n\ge2$ put $\delta=\delta_{n-1}$, $Q=B_{n-1}/B_n$ and define on $\Omega$
$$
L(t,u)=1+\delta e^{iu}+c(t)e^{-iu},
\qquad c(t)=\frac{1-Q(t)^{-2}}{4\delta}.
$$
The approximation bounds give $|Q-1|\le\delta^2/20$, $|c|\le\delta$. In particular $L$ never vanishes. The averages in $u$ are
$$
\langle L\rangle=1,\qquad
\langle L^{-1}\rangle=\sum_{j\ge0}\binom{2j}{j}(\delta c)^j
=(1-4\delta c)^{-1/2}=Q .
\tag{7}
$$
This follows by expanding at $1$, using the branch near $1$. Also $L-1$ and $L^{-1}-1$ have $\mathcal W$ norms $O(\delta)$ with suprema over $\Omega$, by the same geometric expansion.

Replace $Z_{n-1}$ by $\widetilde Z=Z_{n-1} L(t,N\sin t)$, and the old pair by
$$
\widetilde a=\rho_{n-1}G\widetilde Z,\qquad
\widetilde b=\rho_{n-1}B_n/\widetilde Z .
$$
Before substitution, the differences from the old pair are smooth functions on $\mathbb T^2$ of mean zero in $u$ by (7): their oscillating factors are $L-1$ and $L^{-1}-Q$. Their $\mathcal W$ norms are $O(\delta)$ using (6) and the amplitude bounds. Thus by (2) a sufficiently large $N$ makes the sum of the two increment norms in $V$ at most $C\delta$. Only the choice of $N$ depends on the previously accumulated derivatives. Since $1-2\delta\le |L|\le1+2\delta$, the new modulus of $\widetilde Z$ satisfies (6) with index $n$.

### Extending the support

Use a fresh parameter $N'$ and set
$$
Z_n=\widetilde Z\exp\!\big(i s_{n-1}(t)\sin(N'\sin t)\big).
$$
Its modulus is unchanged. Before substituting $u=N'\sin t$, the new pair (5) has averages in $u$ equal to the intermediate pair, because both $e^{\pm i s_{n-1}(t)\sin u}$ have average $\rho_{n-1}$ and (4) holds. For $n=1$ the intermediate pair is understood as zero. The differences therefore have zero means. Their $\mathcal W$ norms are $O(2^{-(n-1)})$: the two exponentials have norms at most $e^\sigma$ by their power series, and for $n\ge2$ the differences vanish where $|f|\ge4^{-(n-1)}$, because $s_{n-1}=0$ and $\rho_n=\rho_{n-1}=1$ there. On the remaining set each amplitude is $O(\sqrt{|f|})=O(2^{-(n-1)})$; the same bound for $n=1$ follows from normalization. All differences are smooth with support in the first variable compact in $\Omega$. Hence (2) bounds the sum of the two new increment norms in $V$ by $C 2^{-(n-1)}$ after taking $N'$ large enough.

This completes the induction. The resulting pairs converge in $V$ to $(a,b)$ with an absolute norm bound. On $\Omega$, $\rho_n$ is eventually one at each point, $G B_n\to f$, and (6) gives the asserted balance in the limit; off $\Omega$ both factors vanish. Scaling both factors by $\sqrt{\|f\|_\infty}$ yields (1).

## 3. The obstruction to a Wiener factor

For a density $H$ write $\|H\|_{U^*}$ for the norm on $U$ of $v\mapsto\int v H\,dm$. For integers $N\ge2R\ge2$ put
$$
D_k(t)=\sum_{|l|\le k}e^{ilt},\qquad
H_{N,R}(t)=\frac1R\sum_{k=N}^{N+R-1}D_k(t).
$$
We use the bounds
$$
\begin{aligned}
&\int_{|t|\le 1/R}|H_{N,R}(t)|\,dm(t)\ge c\log(N/R)-C,\qquad
\int_{|t|>1/R}|H_{N,R}(t)|\,dm(t)\le C,\\
&\|e^{irt} H_{N,R}\|_{U^*}
 \le\begin{cases}
 C,& |r|\le R\text{ or } |r|\ge4N,\\
 C(1+\log(N/R)),&\text{otherwise},
 \end{cases}
 \qquad r\in\mathbb Z.
\end{aligned}\tag{8}
$$
The physical estimates follow from
$$
|H_{N,R}(t)|\le C\min(N,1/|t|,1/(Rt^2)),\qquad
|H_{N,R}(t)-D_N(t)|\le 2R .
$$
Indeed the first follows from the sine formula for $D_k$ and the geometric sum over $k$. On the central interval use the second and integrate $|\sin((N+1/2)t)|/|t|$, whose integral there is bounded below by $c\log(N/R)-C$ by summing over half-periods. These estimates also give the $L^1$ upper bound in the middle range.

For $|r|\le R$, the integral of $|e^{irt}-1||H_{N,R}|$ is $O(1)$ by the central $1/|t|$ bound and the tail bound. Also $\|D_k\|_{U^*}\le1$ by evaluation at zero. For $r\ge4N$, each $k$ in the average satisfies $k\le r/2$. The spectrum of
$$
D_{r+k}-D_{r-k-1}
$$
consists of the symmetric pair of intervals $[r-k,r+k]$ and $[-r-k,-r+k]$. Retain only the positive interval by convolution with the kernel of symbol $\beta(l/r)$, where $\beta$ is smooth, compactly supported in $(0,\infty)$ and one on $[1/2,3/2]$. This gives exactly $e^{irt}D_k$. The convolution kernel has uniformly bounded $L^1$ norm: its absolute value is $O(r)$ trivially and $O(1/(rt^2))$ by twice taking finite differences of the symbol. Convolution with this kernel is bounded on $U^*$ by translation invariance. Hence $\|e^{irt}D_k\|_{U^*}\le C$, and reflection handles negative $r$. Averaging proves (8).

For an integer $J\ge 3$, choose $R_1=16J$, $N_i=2^J R_i$, $R_{i+1}=8 N_i$ up to $i=J$. Form
$$
H_J(t)=\sum_{i=1}^J H_{N_i,R_i}(t-t_i)
$$
at $J$ equispaced centers. The central arcs in (8) are disjoint. Integrating over their union and subtracting the total tail bound $O(J)$ gives $\|H_J\|_1\gtrsim J^2$ for large $J$. On the other hand
$$
\sup_r \|e^{irt}H_J\|_{U^*}\le C J ,
$$
because at most one index is in the middle range of (8); translating each kernel only introduces a unit scalar besides the translation. Thus for each $g\in A$ and $h\in U$,
$$
\left|\frac1J\int gh H_J\,dm\right|\le C\|g\|_A\|h\|_U
$$
by the absolute Fourier expansion of $g$. Every finite sum of such products therefore belongs to the set of $f$ on which the functionals $f\mapsto J^{-1}\int f H_J\,dm$ are pointwise bounded. Their norms on $C(\mathbb T)$ tend to infinity, so that set is meagre by the uniform boundedness principle (the level sets with a fixed bound are closed with empty interior). This proves Theorem 2.

## 4. Why not keep opposite half-lines?

For a strictly positive continuous $f$, a factorization $f=a\overline b$ with both $a,b$ in the disk algebra would imply that $\log f$ is the real part of a disk-algebra function. Indeed neither factor vanishes on the circle; remove the finitely many interior zeros by finite Blaschke products and take continuous analytic logarithms of the zero-free factors. These logarithms exist since the closed disk is simply connected, and their real parts on the circle sum to $\log f$.

This need not hold. Take a real odd continuous function $h$ supported near zero, with $h(t)=1/\log(1/t)$ for all sufficiently small $t>0$ and $h(t)\ge0$ on $(0,\pi)$. Set $f=e^h$. Its logarithm has unbounded conjugate Poisson integrals at zero: the absolute value there is a constant multiple of
$$
\int_0^\pi h(t)\frac{2r\sin t}{1-2r\cos t+r^2}\,dt
$$
which diverges as $r\uparrow1$ by Fatou's lemma and the nonintegrability of $1/(t\log(1/t))$. Thus no such half-line factorization exists even for this positive example. This does not contradict the opposite-spectrum conclusion with the extra summand in Olevskiĭ's theorem.
