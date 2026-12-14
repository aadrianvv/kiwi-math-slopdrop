# Minimal relative multiplicity witnessed by a singular probability measure

Research draft. A strengthening of the [two-set construction](PROOF.md), called Part I below. Lengths on the circle are measured with normalized Lebesgue measure.

**Theorem.** Given any $\omega(n)\to+\infty$ and $\beta>0$, there are a positive strictly decreasing convex sequence $\epsilon_n\to0$, a compact nowhere dense set $K$ of measure greater than $1-\beta$, and a singular probability measure $\mu$ with support $K$, such that

* $\sum_{n\ge1}n^{-2}\log(1/\epsilon_n)<\infty$ and, for all sufficiently large $n$, $\epsilon_n\le\omega(n)/\sqrt n$;
* $|\widehat\mu(n)|=O(\epsilon_{|n|})$;
* every proper closed subset of $K$ is a $U(\epsilon)$-set: it supports **no** nonzero distribution with this coefficient bound.

Thus the nonuniqueness in the union counterexample can be witnessed by a positive measure, and one may require $\epsilon\in\ell^p$ simultaneously for all $p>2$ by taking $\omega(n)=\log(n+1)$. The ordinary Fourier decay of a singular measure alone is not the novelty; for much stronger classical results for regular decay profiles see [Körner's account of the Ivašev-Musatov theorem](https://www.numdam.org/item/10.5802/aif.662.pdf#page=3). In the complementary direction [Körner, *On the theorem of Ivašev–Musatov II*, Theorem 1.2′ (1978)](https://www.numdam.org/item/10.5802/aif.705.pdf#page=3) constructs convex envelopes for which every nonzero admissible distribution has full-circle support. That result already refutes the literal union conjecture, but cannot provide a proper compact support, let alone one that is minimal. Nor do we claim the result for the envelope $\omega(n)/\sqrt n$ itself. We construct a possibly much smaller, nonmoderate envelope.

We detail the changes to Part I. The polynomials now have *only double zeros*, and the carrier uses a zero-free analytic polynomial of degree **linear** in the large parameter. Constants denoted by $C,c$ may depend on old stage data but not the new parameter $\lambda$ or a tested distribution. We indicate separately the few estimates needing absolute constants.

## 1. Old data

As in Part I §2 let $G$ be the old finite union of open gaps with disjoint closures and total measure below $1/4$, $M$ the old degree bound, $q$ the previous envelope height at $M+1$ and $P$ a real **nonnegative** polynomial of degree at most $M$, with
$$
 0<q\le1,\qquad \int_G P<q/100,\qquad \int P\le2.
$$
The number of endpoints is at most $10(M+1)$, as will hold by induction. Choose $\eta$ satisfying the collar and small-mass conditions in Part I §2 and its (15). We also require a finite list of closed testing arcs of positive length to miss $\overline{G^{2\eta}}$; the choices are specified in §7. Let $h$ be the smooth function from Part I §3, equal to one on $\overline G$, positive on $G^{\eta/4}$ and zero off it, monotone on each collar. Write $H$ for the function holomorphic on the disk and smooth up to its boundary with $H(0)$ real and $\mathrm{Re}\,H(e^{-ix})=h(x)$. Put
$$
 \Phi(x)=\mathrm{Im}\,H(e^{-ix}),\qquad
 \delta=\exp(-\lambda),\quad q'=\lambda\delta.
$$
By the cotangent argument in Part I §3, $\Phi'''$ has one strict sign on the closed zero plateaux of $h$. Hence $\Phi''$ has at most one zero on each such plateau, including endpoints. Denote the finite set of these zeros by $Y$.

## 2. Linear-degree outer approximation

There are polynomials $D_\lambda$ of degree $m=\lceil C_1\lambda\rceil$, with a fixed sufficiently large $C_1$, zero-free on the closed disk, such that
$$
 \log D_\lambda(z)=-\lambda H(z)/2+O(\lambda^{-4})
 \quad\text{in }C^1(\overline{\mathbb D}).
 \tag{1}
$$

Here is a quadrature proof. Write $h(x)=\sum h_j e^{-ijx}$, so $H(z)=h_0+2\sum_{j\ge1}h_j z^j$. Set $B=\lceil\sqrt\lambda\rceil$, $\rho=\exp(-1/B)$ and take the density
$$
 d(y)=m+\lambda\sum_{0<|j|\le B}|j|\rho^{-|j|}h_j e^{-ijy}.
$$
By smoothness $d/m$ has uniformly bounded derivatives of every fixed order and values between $1/2$ and $3/2$ for $C_1$ large. Push uniform probability on the circle to density $d/m$ by the increasing inverse cumulative map $\gamma$ on the circle; its derivatives of every fixed order are uniformly bounded. Use $y_\ell=\gamma(2\pi\ell/m)$, $1\le\ell\le m$, and put
$$
 D_\lambda(z)=\exp(-\lambda h_0/2)
             \prod_{\ell=1}^m(1-\rho e^{iy_\ell}z).
$$
With logarithms vanishing at $z=0$ for the individual factors, the integral of $\log(1-\rho e^{iy}z)$ against $d(y)$ times normalized length is $-\lambda\sum_{j=1}^B h_j z^j$. To replace this integral by the sum over $y_\ell$, the order-$s$ derivative in $u$ of $\log(1-\rho e^{i\gamma(u)}z)$ and of its $z$-derivative are bounded by $C_s B^{s+1}$ for fixed $s\ge1$, since $1-\rho\asymp1/B$. The trapezoid error for the **sum** is $O_s(m^{1-s}B^{s+1})$ by summing the Fourier coefficients at nonzero multiples of $m$ after integration by parts. Use $s=14$ and smooth Fourier tail decay of $h$ to obtain (1).

## 3. Flattening the critical points

Choose $\kappa=q/2000$. For a sufficiently large fixed integer $b$ let
$$
 p_\lambda(x)=(P(x)+\kappa)
     \prod_{y\in Y}\left[1-(1-\lambda^{-1})\cos^{2b}((x-y)/2)\right].
$$
We can choose $b$ such that $\|p_\lambda-P\|_1<q/600$ for all $\lambda\ge1$, by dominated convergence applied to the sum of the dips. This is a positive real trigonometric polynomial of bounded degree independent of $\lambda$. By Fejér–Riesz write
$$
 p_\lambda(x)=|W_\lambda(e^{-ix})|^2
$$
with $W_\lambda$ polynomial and zero-free on the closed disk. Its derivatives of fixed order are bounded by constants of the old data. Since the centers of the dips are distinct, $p_\lambda\ge c/\lambda$, also true when $Y$ is empty. Set
$$
 A=W_\lambda D_\lambda,\qquad a(x)=|A(e^{-ix})|^2.
$$
In particular
$$
 \begin{split}
 a(x)&=p_\lambda(x)\exp(-\lambda h(x)+O(\lambda^{-4})),\\
 a(x)&\ge c\delta/\lambda,\qquad a(x)\ge c/\lambda\ \text{off }G^{\eta/4},\\
 |A'(e^{-ix})/A(e^{-ix})|&\le C\lambda .
 \end{split}                                                     \tag{2}
$$
The error in the exponent is $C^1$ as in (1); the last estimate also uses $|W_\lambda|\ge c/\sqrt\lambda$.

Two Fourier estimates will be used. First,
$$
 \|a-P\|_1<q/50,\qquad
 |\widehat a(n)|\le C_* (M+1)^2/|n|\quad(n\ne0)
 \tag{3}
$$
with an **absolute** $C_*$. For the first use the small mass of $P$ on $G^\eta$ ($<q/80$), the approximation by $p_\lambda$ and (2). For the second, $\|P\|_\infty\le2(2M+1)$ and $\|P'\|_\infty\le M\|P\|_\infty$. Each dip factor lies in $[0,1]$ and has variation at most two, and there are at most $10(M+1)$ dips. The factor $\exp(-\lambda h)$ also has variation $O(M+1)$ with an absolute constant by monotonicity on each collar. Take $\lambda$ large enough so that the exponential of the error in (2) is bounded by two with variation at most one. The product rule for variation gives (3), regardless of the widths of the dips.

Second, writing $A^2(z)=\sum d_j z^j$, we have
$$
 \sup_j|d_j|\le C\lambda^{-1/2},\qquad
 |d_j|\le C\exp(-c\lambda)\quad(0\le j\le c_0\lambda)
 \tag{4}
$$
for some $c_0>0$. The exponential estimate follows from (1) and Cauchy's bound at radius $1/2$, as $\mathrm{Re}\,H$ is uniformly positive there. For the other estimate replace $A^2(e^{-ix})$ by $W_\lambda^2(e^{-ix})\exp(-\lambda H(e^{-ix}))$ with uniform error $O(\lambda^{-4})$. The phase is $-\lambda\Phi(x)$ plus a linear Fourier phase. Near each $y\in Y$, on dyadic pieces $u\le |x-y|\le2u$ with $u\ge\lambda^{-1/2}$ and $u$ small, we have $|\Phi''|\ge c u$. The amplitude $W_\lambda^2(e^{-ix})\exp(-\lambda h(x))$ has supremum plus variation $O(u)$ there: $|W_\lambda^2|\le C(u^2+\lambda^{-1})$ by the dip, its first derivative is bounded and the real exponential has bounded variation. Second derivative van der Corput bounds each piece by $C\lambda^{-1/2}\sqrt u$, summable. The smaller central pieces have total length $O(\lambda^{-1/2})$. On the remaining part of the zero plateaux and a neighborhood use $|\Phi''|\ge c$ on finitely many intervals; elsewhere $h$ is bounded below by a positive constant. This proves (4).

## 4. The spectrum and the envelope

Put $N=\lceil C_2\lambda\rceil$, choosing $C_2$ sufficiently large now, with $C_2\ge2^j$ at induction step $j$. Require $2\deg A\le N/4$, and $2|A'/A|\le N/100$ on the circle, possible by (2). The new polynomial is
$$
 T(x)=a(x)+\mathrm{Re}\left(e^{iNx}A(e^{-ix})^2\right)
     =a(x)(1+\cos\psi(x)),\quad
 \psi(x)=Nx+2\arg A(e^{-ix}).
 \tag{5}
$$
In particular $T\ge0$, it has degree exactly $N$, and the high block lies in $3N/4\le |n|\le N$. The low block has degree at most $N/8$.

For $M+1\le n\le N+1$ let $u=n-M-1$, $D=N-M$, $R=C_3(M+1)^2/q$ with a sufficiently large **absolute** constant $C_3$, and $B_0=C_4/\sqrt N$ with a sufficiently large fixed constant $C_4\ge1$ depending on the stage data and $C_2$. Use the envelope
$$
 \epsilon_n=q'+(1-u/D)
       \left(B_0+\frac{q-q'-B_0}{1+u/R}\right).
 \tag{6}
$$
Take $\lambda$ large so that $q'+B_0\le q/4$. This is decreasing and convex even as a function of a real variable on the segment, joining $q$ to $q'$. At the initial endpoint the slope magnitude is at most $q/D+q/R$, while at the final endpoint it is at least $B_0/D\ge N^{-3/2}$. Convexity at the next join follows by taking the next degree sufficiently large, since the next $q/R$ term is at most $1/(C_3(N+1)^2)$. We take $\epsilon_0=2$ for the initial height $q_0=1$ at $n=1$.

The changes at $|n|\le M$ are less than $q/50$ by (3). For $M<|n|\le N$ we have
$$
 |\widehat T(n)|\le\epsilon_{|n|}/4 .
 \tag{7}
$$
For the low block use (3), giving $\min(q/50,C_*(M+1)^2/|n|)$. Here $1-u/D\ge3/4$ for large $N$. If $u\le R$ use the first bound; if $u>R$ use the second and take $C_3$ large compared with $C_*$. For the high block at $N-i$, the lower bound $B_0(i+1)/D$ for the envelope suffices by (4): if $i\le c_0\lambda$ use exponential decay, and otherwise use $N\asymp C_2\lambda$ and choose $C_4$ large before choosing $\lambda$.

On the segment we have the bound
$$
 \sqrt n\,\epsilon_n\le
 q'\sqrt{N+1}+C_4\sqrt{n/N}+q\sqrt{M+1}+\sqrt{C_3q}\,(M+1),
 \tag{8}
$$
using $\sqrt u/(1+u/R)\le\sqrt R$. The first term can be made below one at every stage, and the last two together below one from stage two onwards by imposing the corresponding condition on the previous output $q',N$. For the term involving $C_4$, choose a fixed threshold beyond which $\omega(n)\ge 4C_4$, then take $\lambda$ so large that the term is below one on every smaller index. This gives the claimed bound eventually across all stages. The logarithmic sum converges: on the segment $\epsilon_n\ge q'$, and on its first half it is at least $q/(4(1+u/R))$. Thus the contribution of the whole segment is at most
$$
 C\frac{\log(4/q)+\log(M+2)}{M+1}+C\frac{\lambda}{N}.
$$
These terms are summable across stages since $C_2\ge2^j$ and we at least double the degrees.

## 5. Deleting neighborhoods of the double roots

Since $A$ is zero-free on the closed disk and $.99N\le\psi'\le1.01N$, the argument $\psi$ increases by $2\pi N$ in a turn. There are precisely $N$ double zeros $x_i$ of $T$, spaced comparably to $1/N$. Set $a_i=a(x_i)$. By (2), $(\log a)'=O(N)$ and
$$
 T(x)\asymp N^2 a_i |x-x_i|^2\qquad (|x-x_i|\le c/N).
 \tag{9}
$$
Use new holes of radii
$$
 r_i=N^{-4}(\delta/a_i)^{1/3}\le C N^{-4}\lambda^{1/3}.
$$
Their union with $G$, denoted by $G'$, adds measure $O(N^{-3}\lambda^{1/3})$. By (2), (5) and (9)
$$
 \int_{G'}T\le C\delta+C\sum_i N^2a_i r_i^3
 \le C\delta(1+N^{-9})<q'/100
$$
for large $\lambda$. As in Part I, new radii may be enlarged by factors between one and two to avoid touching endpoints; merge overlaps. This preserves every needed estimate.

## 6. Testing distributions and the double poles

Let $S$ be a real distribution supported off $G'$ and missing one of the testing arcs of §1, with $|\widehat S(n)|\le1$ and $|\widehat S(n)|\le q'$ for $|n|>N$. The estimate needed is again
$$
 \sup_{x\notin G^{\eta/2}}|S_N(x)|\le C\exp(-c\lambda),
 \tag{10}
$$
where $S_N$ is its symmetric partial sum. Constants may be chosen uniformly over the finite list of testing arcs.

As in Part I §5, an integral-one smooth bump of a fixed shape and width $r$ off $\mathrm{supp}\,S$ gives an average of $S_N$ of absolute value at most $Cq'/r$. On the middle half of the missed testing arc, the derivative bound $O(N^2)$ with $r=\sqrt{q'}/N$ gives $|S_N|\le C N\sqrt{q'}$. The partial fractions are now
$$
 S_N/T=b_0+\sum_i (b_i U_i+d_i' U_i^2),
 \qquad U_i=\cot((x-x_i)/2).
 \tag{11}
$$
Indeed these $N$ double poles exhaust all possible poles of the rational quotient in $z=e^{ix}$, which is regular at zero and infinity. Put $R_*=\max_i(N|b_i|+N^2|d_i'|)$. On a subset of the middle half of the testing arc of length bounded below independently of $\lambda$, $1+\cos\psi\ge1$ and all roots are at distance at least $c/N$. There $T\ge c/\lambda$ by (2). Summing cotangents and their squares using spacing,
$$
 |b_0|\le C(\lambda N\sqrt{q'}+R_*\log N).
 \tag{12}
$$

For each $i$ take two subintervals on the positive side of $x_i$, at offsets $[r_i/4,r_i/3]$ and $[2r_i/3,3r_i/4]$. In each the bump test and real continuity give a point with $|S_N|\le Cq'/r_i$. The two values of $r_i U_i$ are positive, bounded above and below and separated by a fixed constant. Thus the two equations (11) control both $b_i/r_i$ and $d_i'/r_i^2$, since the two-by-two matrix with rows $(r_i U_i,(r_iU_i)^2)$ has bounded inverse. By (9), (12) and root spacing this gives
$$
 \begin{aligned}
 N|b_i|+N^2|d_i'|
 &\le C N r_i\left(\frac{q'}{N^2 a_i r_i^3}+|b_0|+R_*\log N\right)\\
 &\le C \lambda N^7(\delta/a_i)^{1/3}
           +C N r_i(|b_0|+R_*\log N).
 \end{aligned}
$$
By (2) and the radii bound the term involving $R_*$ can be absorbed after maximizing, giving a polynomial bound in $N$ for $R_*+|b_0|$. Substituting back shows exponential smallness of the left side for every root outside $G^{\eta/4}$.

For completeness, retain just the constant and the terms with poles in $G^{\eta/4}$ in (11). This rational function is holomorphic in the disk, exponentially small on the positive-length subset of the testing arc above, with boundary integral of $\log^+$ at most $C\log N$ by the polynomial coefficient bound and at most $N$ double poles (the set within distance $u$ of a pole has length $O(Nu)$). The Poisson inequality for its logarithm, valid by factoring the boundary poles, gives exponential smallness on every fixed smaller disk. For any $x\notin G^{\eta/2}$ use three circles centered at $(1-h_0)e^{ix}$ with radii $h_0/2,h_0,2h_0$ and sufficiently small $h_0$ depending on $\eta$: the largest disk stays a fixed distance from retained poles, so has a polynomial bound, while the smallest is in a fixed smaller disk. This gives exponential smallness at $e^{ix}$. Finally $T U_i$ and $T U_i^2$ are bounded by $C N^2$ everywhere by the double roots and Bernstein's second derivative bound, so multiplying (11) back gives (10).

## 7. Induction, minimality and positivity

Start as in Part I §6 with $P_0=1$, $N_0=0$, $q_0=1$ and two very small gaps about $0$ and $\pi$. At step $j$ use $P=P_{j-1}$, $G=G_{j-1}$, $M=N_{j-1}$, $q=q_{j-1}$. Outputs are $P_j=T$, $G_j=G'$, $N_j=N$, $q_j=q'$.

Enumerate a countable base of open arcs. Among the first $j$, for each meeting the complement of $\overline G$ fix a closed testing subarc of positive length in this open difference. Choose $\eta$ as in §1. Define the endpoint bumps $\chi_w$ and cutoff $\phi$ as in Part I §6, with the sum equal to one near $\mathbb T\setminus G$. Choose the stage constants as above, then $\lambda$ sufficiently large for all stage estimates, including the slope and decay requirements of §4. Also require $q'<q/4$, $N\ge2M+2$, $q'\|\widehat\phi\|_1<2^{-j}$ and bound (10) below $2^{-j}$ for each test. Require the new root mesh below $2^{-j}$. Make the initial gap measure less than $\min(\beta/2,1/100)$ and the increases less than $\min(\beta 2^{-j-1},2^{-j-4})$. The endpoint count bound follows by at least doubling the degrees and adding at most $2N$ endpoints per step. The mass bound in the induction holds by (3) and (5), since the high block has mean zero and $\sum q_j/50<1/10$. The additional finite requirements in §8 can be enforced in the same choice of $\lambda$.

The positive measures with densities $P_j$ converge weakly to a positive measure $\mu_0$ of mass within $1/10$ of one. Indeed the old coefficients change by less than $q/50$, so there is convergence against trigonometric polynomials, and the masses are bounded. By (7), subsequent changes at $N_{j-1}<|n|\le N_j$ total at most $\sum_{\ell\ge j}q_\ell/50<q_j/30\le\epsilon_{|n|}/30$, proving the coefficient bound. The gap estimates show the support is contained in $K=\mathbb T\setminus\bigcup_j G_j$, compact nowhere dense of measure greater than $1-\beta$.

A proper closed subset of $K$ misses a basis arc containing some $x\in K$. At every sufficiently late step this arc is tested, even if $x$ is an endpoint of an old gap, since there are only finitely many old gaps with disjoint closures and thus an open clear interval on at least one side of $x$. The testing subarc need not persist to subsequent stages. For an admissible real distribution supported on the proper subset, rescale so $|\widehat S(n)|\le\min(1,\epsilon_{|n|})$. Then (10) gives $|\widehat{\phi S}(\ell)|\le2^{1-j}$ for each $\ell$ by the cutoff conditions, and exactly as in Part I §7
$$
 \sum_w |\widehat{\chi_w S}(\ell)|
 \le C\#\partial G\,((2M+1)\eta+q)=o(1).
$$
Indeed each bump has Fourier supremum $O(\eta)$ and Fourier $\ell^1$ norm $O(1)$, and $(M+1)q\to0$. This proves $S=0$, also for complex distributions by taking parts. In particular $\mathrm{supp}\,\mu_0=K$.

## 8. Singularity

The variation of $\sqrt a$ is bounded by a stage constant independently of $\lambda$ by (1), the derivative bound on $W_\lambda$, and monotonicity of each real shoulder of $\exp(-\lambda h/2)$. The periodic function $F(u)=\sqrt{1+\cos u}$ has mean $2\sqrt2/\pi$. Since $.99N\le\psi'\le1.01N$ and its total increment is $2\pi N$, changing variables $u=\psi(x)$ gives
$$
 \int\sqrt T \le \frac{1.01}{.99}\frac{2\sqrt2}{\pi}\int\sqrt a + O(C/N).
$$
Indeed bound the Jacobian above by $1/(.99N)$, subtract the mean of $F$ in the resulting integral and use the bounded primitive of the mean-zero part against the amplitude of bounded variation. Change variables back in the mean term using $\psi'\le1.01N$. Require the error below $2^{-j}$. The coefficient is strictly less than one, and (3) gives $\int\sqrt a\le\int\sqrt P+\sqrt{q/50}$. Consequently $\int\sqrt{P_j}\to0$.

To transfer concentration to the limit, set $h_j=\min(1,P_j)$. At every later step $k>j$ require the integral of the new high block against $h_j$ to have absolute value at most $2^{-k}$, simultaneously for all earlier $j$. This is possible by uniform approximation by trigonometric polynomials, the escaping frequencies and the high block's $L^1$ bound by $\int a\le2$. The low-block change has $L^1$ norm at most $q_{k-1}/50$. The total subsequent change against $h_j$ thus tends to zero as $j\to\infty$, as does the change in mass. We have
$$
 \int h_j\,dx\le\int\sqrt{P_j}\,dx\to0,\qquad
 \int(1-h_j)\,d\mu_0\le\int\sqrt{P_j}\,dx+o(1)\to0 .
$$
Selecting a subsequence along which both bounds are summable gives $h_j\to0$ Lebesgue-a.e. and $h_j\to1$ $\mu_0$-a.e. along that subsequence. Thus $\mu_0$ is singular; normalization gives the probability measure required. $\square$
