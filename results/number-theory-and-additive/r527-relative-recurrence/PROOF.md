# Relative recurrence rigidity for multiplicative functions

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r527.md). This is not peer review or formal verification.

## 1. A criterion with no a priori growth assumption

Let $E$ be the shift $Ef(n)=f(n+1)$ and let $P\in\mathbb C[X]$ be nonzero. Throughout, $f:\mathbb N\to\mathbb C$ is multiplicative on coprime arguments with $f(1)=1$; it may vanish and may be unbounded. For $r>0$ and $\theta\in\mathbb R$ write
$$
 A(x)=\sum_{n\le x}\frac{|f(n)|^r}{n^\theta},\qquad
 D(x)=\sum_{n\le x}\frac{|P(E)f(n)|^r}{n^\theta}.
$$

**Theorem 1 (relative error).** The following are equivalent:

1. $A(x)\to\infty$ and $D(x)=o(A(x))$.
2. For some $s\in\mathbb C$ and a periodic multiplicative function $U$,
   $$
   f(n)=n^s U(n),\qquad \Re s\ge(\theta-1)/r,\qquad P(E)U=0
   \quad\text{on all positive integers}.
   $$

Powers use real logarithms. In particular this applies both to ordinary and to harmonic sums, including $0<r<1$. The error may be little-oh of a mass for which no upper estimate has been assumed. For example, with $\theta=0$ and $P=X-1$, the answer is precisely $f(n)=n^s$ with $\Re s\ge-1/r$.

**Theorem 2 (absolute logarithmic error).** Let $\theta=1$. If $D(x)=O(\log(2x))$ but $A(x)\ne O(\log(2x))$, then $f(n)=n^s U(n)$ with $U$ periodic multiplicative and $a=\Re s>0$. Write its finite Fourier expansion as
$$
 U(n)=\sum_{\lambda\in S} c_\lambda\lambda^n,\qquad c_\lambda\ne0
$$
with distinct roots of unity $\lambda$. For such $f$, the condition on $D$ is **equivalent** to
$$
 \prod_{\lambda\in S}(X-\lambda)^{\lceil a\rceil}\ \mid\ P(X).
 \tag{1}
$$
It is also equivalent to $P(E)f=O(1)$ pointwise. In particular $P(E)U=0$ and $a\le\deg P$.

For $P=X-1$, $r=1$, [Klurman, preprint Theorem 1.8](https://arxiv.org/pdf/1603.08453#page=33) proves a closely related ordinary-mean result: error $o(x)$ forces a pure power or absolute mean tending to zero. Our relative criterion applies even when the absolute mean vanishes or the error is not $o(x)$.

Theorem 2 at $r=1$ includes the all-degree extension asked for in [Kátai–Phong (2017), pp.106–107, after Theorem 1](https://ac.inf.elte.hu/Vol_046_2017/doi/105_46.pdf#page=3), where degrees at most three are treated. **Prior scope:** their requested dichotomy at $r=1$ already follows, by a tailored majorant detailed in §7, from the more flexible ordinary-mean theorem of [Indlekofer–Kátai (1991), *Multiplicative functions with small increments III*, pp.121–132](https://real-j.mtak.hu/7455/1/MTA_ActaMathHung_58.pdf#page=127). We do not claim a first independent resolution of that dichotomy. We use their minimal polynomial, root powering and top difference ideas (§§3–5 of that paper). The relative hypothesis here requires control of the *unknown* comparison mass; this is obtained by fixed-block sampling. The proof also gives the low-moment statement without a norm assumption.

The printed auxiliary Theorem 2 of Kátai–Phong is not needed. Its assertion about $|f|$ as written would exclude, for instance, $f(n)=n\mathbf1_{2\nmid n}$, for which the least-degree monic polynomial in their logarithmic condition is $X^2-1$ by (1).

## 2. Sampling forces doubling

We prove both assertions together. In Theorem 1 take $T(x)=1$; for Theorem 2 take $T(x)=\log(2x)$. We need only the assumptions
$$
 A(x)\ne O(T(x)),\qquad D(x)\le O(T(x))+o(A(x)).
 \tag{2}
$$
In particular $A(x)\to\infty$. If $P=X^h R$ with $R(0)\ne0$, then the mass for $R(E)f$ is at most $O(1)+O(D(x))$, by shifting backwards by $h$. If $R$ is constant, (2) is impossible. Write $d=\deg R\ge1$.

Choose a fixed prime $p>2d+2$ such that taking $p$th powers does not identify any two distinct roots of $R$. Only finitely many primes are excluded. On a fixed block of $L=4p(d+1)$ consecutive integers one can find $d$ successive multiples $pj,p(j+1),\ldots,p(j+d-1)$ with none of the cofactors divisible by $p$: there are at least $2d$ consecutive multiples available and at most one bad cofactor among the first $2d$.

These $d$ samples, together with the values of $R(E)f$ on all windows contained in the block, determine the entire block by a fixed linear map for each possible sample position. Indeed the nullspace of the window constraints consists of restrictions of the two-sided recurrence solutions, since both outer coefficients are nonzero. Such solutions have basis $n^i\lambda^n$ over roots $\lambda$ with $0\le i<\operatorname{ord}_\lambda R$. Sampling at stride $p$ maps this basis to a recurrence basis with roots $\lambda^p$ and unchanged multiplicities, by the no-collision choice and invertible triangular changes within each root. Vanishing of $d$ consecutive samples thus forces the solution to vanish. This proves injectivity and hence the fixed bound in finite dimension.

Partition $[1,\lfloor x\rfloor]$ into such blocks, adding the last full block ending at $\lfloor x\rfloor$ to cover any remainder when $x\ge L$. There is at most double coverage. Inside a block weights are comparable with fixed constants; the $r$th power of each fixed linear combination is bounded by a constant times the sum of $r$th powers, even when $r<1$. At each sample $f(pj)=f(p)f(j)$. Therefore
$$
 A(x)\ll 1+|f(p)|^r A(x/p)+D(x).
$$
Absorb the $o(A(x))$ term in (2). For $C(x)=A(x)+T(x)$ this gives $C(x)\ll C(x/p)$, using $T(x)\ll T(x/p)$. Consequently
$$
 C(bx+c)\ll_{b,c}C(x)\qquad(b>0,\ c\text{ fixed}).
 \tag{3}
$$

Reduce now to harmonic weights by replacing $f(n)$ by $n^{(1-\theta)/r}f(n)$ and $\theta$ by $1$. This preserves $A$. In the error after factoring out $n^{(1-\theta)/r}$, the extra terms are $O_P(1/n)$ times fixed shifts of $f$, with constants also depending on $r,\theta$. Their total $r$-mass in the old weights is $o(C(x))$, by first removing a fixed initial segment and then using (3). Since $o(C(x))\le O(T(x))+o(A(x))$, (2) still holds. We use the letters $f,A,D$ for the reduced quantities below.

## 3. The minimal recurrence

Write $u\simeq v$ if for every $\epsilon>0$
$$
 \sum_{n\le x}\frac{|u(n)-v(n)|^r}{n}\le \epsilon C(x)+O_\epsilon(T(x)).
 \tag{4}
$$
This defines equality modulo a vector space, stable under all fixed integral affine substitutions with positive slope by (3), ignoring finitely many initial indices when necessary. For an assertion on some residue classes only, insert their indicator in (4). By (2), taking $\epsilon<1$ for the first assertion, $f\not\simeq0$ and $P(E)f\simeq0$. The polynomials annihilating $f$ modulo (4) form an ideal; its monic generator $Q$ has degree $e\ge1$ and $Q(0)\ne0$ by backward shifting.

We use the following observation repeatedly. If $Q(E)u\simeq0$ and $u\simeq0$ on $e$ consecutive classes modulo a fixed integer, then $u\simeq0$ everywhere. The recurrence propagates to the next class, and finitely many steps suffice.

Only finitely many primes can have a power where $f$ vanishes. Otherwise, with $e$ distinct such primes, prescribe by CRT an exact bad prime-power valuation of each of $n,\ldots,n+e-1$, one prime per term. Multiplicativity makes $f$ zero on $e$ consecutive residue classes, a contradiction.

For a sufficiently large prime $p$ put $Q_p(X)=\prod_\lambda (X-\lambda^p)$ over the roots of $Q$ with multiplicity. As $Q(X)\mid Q_p(X^p)$, we have $(Q_p(E^p)f)(pn)\simeq0$. For $p\nmid\prod_{j=0}^e(n+j)$ the left hand side equals $f(p)(Q_p(E)f)(n)$. Here $f(p)\ne0$, and the good residues contain $e$ consecutive classes. Since $Q_p(E)f$ is itself annihilated by $Q$ modulo (4), the observation gives $Q_p(E)f\simeq0$. Hence $Q_p=Q$. Iterating this permutation of a finite root set shows every root is a root of unity.

Let $B$ be a common multiple of the root orders, enlarged to include every prime at most $2e+2$ and every prime having a power where $f$ vanishes. Put $m=\max_\lambda\operatorname{ord}_\lambda Q$, $\Delta_B=E^B-1$ and $H=\Delta_B^{m-1}f$. Then
$$
 H\not\simeq0,\qquad H(n+B)\simeq H(n),
 \tag{5}
$$
by divisibility by $Q$ for $\Delta_B^m$ and failure of divisibility for $\Delta_B^{m-1}$.

## 4. Magnitudes from the top difference

Fix $p\nmid B$, $q=p^j$, $j\ge1$. The identity $\Delta_{Bq}=(1+E^B+\cdots+E^{(q-1)B})\Delta_B$ and (5) give
$$
 (\Delta_{Bq}^{m-1} f)(qn)\simeq q^{m-1} H(qn).
$$
The left side equals $f(q)H(n)$ whenever $p$ divides none of $n,n+B,\ldots,n+(m-1)B$. There is at least one good residue modulo $p$. Both $H(qn)$ and $H(n)$ are invariant modulo (4) under $n\mapsto n+B$, which cycles all residues modulo $p$. Thus on all inputs
$$
 H(qn)\simeq b(q) H(n),\qquad b(q)=f(q)/q^{m-1}.
 \tag{6}
$$
Iterating the prime case and comparing with the prime-power case, (5) forces $b(p^j)=b(p)^j$ exactly. By multiplicativity $b$ is completely multiplicative on integers coprime to $B$ and (6) holds for every such $q$.

Write $M(x)=\sum_{n\le x}|H(n)|^r/n$. By (3) and the fixed shifts, $M(x)\ll C(x)$. There is a sequence $x\to\infty$ on which $T(x)=o(C(x))$ and $M(x)\gg C(x)$. Indeed $H\not\simeq0$ allows us to make $(M(x)-\epsilon C(x))/T(x)$ arbitrarily large at one fixed $\epsilon$. On it every error in (4) has mass $o(M(x))$.

For fixed $q$ coprime to $B$, on this same sequence,
$$
 \frac{M(qx)}{M(x)}\longrightarrow |b(q)|^r.
 \tag{7}
$$
Indeed $qn+jB$, $0\le j<q$, runs through all residue classes modulo $q$ without repetition, and $H(qn+jB)\simeq b(q)H(n)$. Sum for $n\le x$ with weights $(qn+jB)^{-1}$. The $r$-mass of the errors is $o(M(x))$, so the total is $|b(q)|^r M(x)+o(M(x))$ by the triangle inequality in weighted $\ell^r$ for $r\ge1$, or $\big||v|^r-|w|^r\big|\le|v-w|^r$ for $r<1$. Replacing $(qn+jB)^{-1}$ by $(qn)^{-1}$ in the main term costs $o(M(x))$ by splitting off a fixed initial segment.

This total bounds $M(qx)$ from above up to finitely many missing terms. For the reverse estimate use $n\le x-B$. To see that $M(x)-M(x-B)=o(M(x))$, fix $L$. For $x-B<t\le x$, compare $H(t)$ with $H(t-iB)$ for each $1\le i\le L$. Each difference has $r$th power divided by $t$ at most $o_L(M(x))$ by (5) and the sequence choice. Averaging the $L$ comparisons gives
$$
 |H(t)|^r/t\ll_r M(x)/L+o_L(M(x)).
$$
Send $L$ to infinity. This proves (7).

By monotonicity of $M$, $|b(q)|$ is nondecreasing on the integers coprime to $B$. Since it is completely multiplicative there, $|b(q)|=q^\beta$ with $\beta\ge0$: compare arbitrary positive powers of any two such integers greater than one and approximate their log ratio by rationals from both sides. Hence
$$
 |f(q)|=q^a\quad ((q,B)=1),\qquad a=m-1+\beta\ge0.
 \tag{8}
$$

## 5. Normalization and recovery of every value

Let $W_a(x)=\sum_{n\le x} n^{ar-1}$. We claim
$$
 A(x)\ll W_a(x)+T(x).
 \tag{9}
$$
In fact each $n$ has an offset $h$ from a fixed finite set of nonnegative integers such that
$$
 n+(h+j)B,\qquad 0\le j<m,
$$
all have bounded valuations at every $p\mid B$. For each such $p$ choose $L_p>v_p(B)$ with $p^{L_p-v_p(B)}>m$. Requiring no term to vanish modulo $p^{L_p}$ excludes at most $m$ residues of $h$ modulo $p^{L_p-v_p(B)}$. Use CRT and a bounded representative. At these $m$ samples, $|f|\ll n^a$ by multiplicativity and (8). Solve the recurrence $\Delta_B^m$ backwards over the bounded distance to $n$. This bounds $|f(n)|^r$ by a constant times $n^{ar}$ plus the $r$th powers of boundedly many fixed shifts of $\Delta_B^m f$. Summation and (4) give $A(x)\ll W_a(x)+\epsilon C(x)+O_\epsilon(T(x))$ for each $\epsilon>0$. Absorb the middle term. This proves (9).

For $T(x)=\log(2x)$, (2) and (9) force $a>0$. For $T=1$, $a=0$ is allowed. In both cases $T=o(W_a)$, so $C\ll W_a$ and every error in (4) has mass $o(W_a)$.

Set $F(n)=n^{-a}f(n)$. Under logarithmic sampling of $1\le n\le x$ (probabilities proportional to $1/n$), the values $F(n)$ are tight: their moduli depend only on valuations at the finitely many primes dividing $B$, which are tight. This also holds for each fixed shift. For any polynomial $R$ with $R(E)f\simeq0$,
$$
 (R(E)F)(n)\longrightarrow 0\quad\text{in logarithmic probability}.
 \tag{10}
$$
For $a=0$ this is immediate. For $a>0$, on $y<n\le 2y$ the harmonic $r$-mass of $n^{-a}(R(E)f)(n)$ is at most $y^{-ar}o(W_a(2y))=o(1)$. Sum over dyadic blocks. Moving the factor inside $R$ adds $O(1/n)$ times finitely many tight variables, negligible in probability.

Applying (10) to $(X^B-1)^m$ gives $\Delta_B F\to0$ in logarithmic probability as well. Indeed along every sequence of cutoffs going to infinity extract a joint weak limit of $(F(n+jB))_{j\ge0}$ using tightness. It is stationary, since shifting the harmonic sampling by a fixed amount costs $o(1)$ in total variation. Its $m$th differences vanish almost surely at all nonnegative indices. Each path is thus a polynomial of degree at most $m-1$ in the index. A nonconstant path tends to infinity in modulus, so its probability is at most the common marginal tail beyond any fixed radius by Fatou's lemma. Hence all paths are constant almost surely, proving the assertion.

Put $w(n)=F(n)\mathbf1_{(n,B)=1}$. This is completely multiplicative by §4 and unimodular on the units. The bounded difference $w(n+B)-w(n)$ has logarithmic mean absolute value tending to zero. [Kátai–Phong (2017), Theorem B](https://ac.inf.elte.hu/Vol_046_2017/doi/105_46.pdf#page=3), also justified in the appendix below, gives $F(n)=n^{it}\chi_B(n)$ for $(n,B)=1$, with a Dirichlet character modulo $B$ and $t$ real.

The function $U(n)=n^{-it}F(n)$ is multiplicative and locally constant on progressions through **each** positive integer $N$: at $n=N+BN^2j$, $j\ge0$, its cofactor $1+BNj$ is coprime to $N$ and has $U$-value one. Both $\Delta_B U$ and $P(E)U$ tend to zero in logarithmic probability by the preceding conclusions and (10), since replacing $(n+j)^{-it}$ by $n^{-it}$ at fixed shifts gives negligible error by tightness. Both are locally constant in the same sense by taking common multiples of the progression steps. Every such progression has positive logarithmic density, so both vanish identically.

Thus $f(n)=n^{a+it}U(n)$ in the reduced problem. Undoing the weight reduction gives $\Re s=a+(\theta-1)/r$ in Theorem 1.

## 6. Converses and exact spectral threshold

In Theorem 1, $A(x)\to\infty$ for the given form since $U(1)=1$ and $r\Re s-\theta\ge-1$. Since $P(E)U=0$, expansion at fixed shifts gives $P(E)f(n)=O(n^{\Re s-1})$. Its weighted $r$-mass is $o(A(x))$ by summation and the positive-density progression where $U=1$. This proves the converse.

In Theorem 2, write $P(X)=\sum_j p_jX^j$. In the Taylor expansion after factoring $n^s$, the term of order $\ell$ from a frequency $\lambda$ is
$$
 c_\lambda\lambda^n n^{-\ell}\binom{s}{\ell}
 \sum_j p_j j^\ell\lambda^j.
$$
The last sum is $(X\,d/dX)^\ell P$ at $\lambda$ and first becomes nonzero at $\ell=\operatorname{ord}_\lambda P$, with order zero when $P(\lambda)\ne0$. If (1) holds then every surviving term has $\ell\ge a$, giving $O(1)$ after restoring $n^s$. Otherwise the least such order among all frequencies is $\ell<a$, so $\binom{s}{\ell}\ne0$. The leading Fourier polynomial in $n$ is nonzero by independence of the distinct frequencies. On a progression where it is nonzero, $|P(E)f(n)|\gg n^{a-\ell}$ by the Taylor remainder, contradicting $D(x)=O(\log(2x))$. This proves Theorem 2.

## 7. Why the 2017 dichotomy by itself follows from earlier work

This comparison is independent of the proof above. [Indlekofer–Kátai (1991), pp.121–122](https://real-j.mtak.hu/7455/1/MTA_ActaMathHung_58.pdf#page=127) allow any $\alpha\ge1$ and $\rho:[1,\infty)\to[1,\infty)$ with $\rho(y)/\rho(x)\to1$ uniformly for $x/2\le y\le x$, **without monotonicity**. Their theorem at $\alpha=1$ has hypothesis $\sum_{n\le x}|P(E)f(n)|=O(x\rho(x))$, and concludes the same bound for $f$ or the power-times-recurrence alternative of Kátai–Phong.

The displayed theorem on p.122 prints $0\le\Re s\le k$. The [last paragraph of §6, p.132](https://real-j.mtak.hu/7455/1/MTA_ActaMathHung_58.pdf#page=138) explicitly excludes the zero endpoint when $f$ fails their mean bound: they have $|f|=1$ on the units modulo a fixed integer in that case and apply their Lemma 3. Thus the positive lower endpoint in the 2017 alternative is justified.

Let $e_j,F_j$ be the harmonic masses of $|P(E)f|,|f|$ on $2^j\le n<2^{j+1}$, $j\ge0$. In the nontrivial case of the 2017 question,
$$
 \sum_{j\le J}(1+e_j)\ll J+1,\qquad
 \sum_{j\le J_m}F_j\ge m^2(J_m+1)
$$
for an increasing sequence $J_m\to\infty$. Choose nonincreasing $\delta_j\to0$ with $\delta_j\ge(j+1)^{-1/2}$ and $\delta_{2J_m}\ge1/m$: take the maximum of the first lower bound and $1/m$ for the least $m$ with $j\le2J_m$. Define $h_0=0$, $h_{j+1}=h_j+\delta_j$, and
$$
 g_j=\sup_{i\ge0}(1+e_i)\exp(-|h_i-h_j|).
$$
These are finite, $g_j\ge1+e_j$, and $g_{j+1}/g_j\to1$ by the triangle inequality. Also
$$
 \sum_{j\le J}g_j\ll (J+1)/\delta_{2J}.
$$
Indeed replace the supremum by a sum; for $i\le 2J$ sum over $j$ by geometric decay in $|i-j|\delta_{2J}$. For $i>2J$ use $1+e_i\ll i+1$ and $h_i-h_j\gg\sqrt i$.

Set $\rho(x)=g_{\lfloor\log_2 x\rfloor}$. This meets the slow-variation condition. The ordinary error total through $x$ is $O(x\rho(x))$ by summing $2^{j+1}e_j\le2^{j+1}g_j$ over the blocks and using $g_{j+1}/g_j\to1$. If the ordinary absolute total of $f$ also had this bound, then $F_j\ll g_{j+1}\ll g_j$. At $J_m$ this gives $m^2(J_m+1)\ll m(J_m+1)$, impossible. This leaves precisely the power alternative of their theorem.

The same comparison gives the analogous power-versus-bounded-mean dichotomy for $r\ge1$: use the harmonic masses of the $r$th powers, take $\alpha=r$ in the 1991 theorem and set $\rho(x)=g_{\lfloor\log_2 x\rfloor}^{1/r}$. It does not supply the relative hypothesis of Theorem 1, or this argument when $0<r<1$.

## Appendix. The unit-phase input

For completeness, here is a derivation of the instance of Kátai–Phong Theorem B used above. Suppose $w$ is completely multiplicative, unimodular on the units modulo $B$ and zero off them, with
$$
 \sum_{n\le x}|w(n+B)-w(n)|/n=o(\log x).
$$
Then the logarithmic correlation of $w(n+B)$ with $w(n)$ tends to $\varphi(B)/B>0$. By [Tao, Theorem 1.3](https://arxiv.org/pdf/1509.05422#page=5) with full logarithmic range, for every sufficiently large $x$ there is a bounded-modulus Dirichlet character $\psi_x$ and $|t_x|\ll x$ with
$$
 \sum_{p\le x}|w(p)-\psi_x(p)p^{it_x}|^2/p\ll1.
$$
Comparing $x$ and $x^2$ and raising to a fixed common multiple $l$ of all possible character orders gives $\sum_{p\le x}(1-\Re p^{iv})/p\ll1$ for $v=l(t_x-t_{x^2})$. Only finitely many primes need be excluded, contributing bounded cost.

For $\sigma=1+1/\log x$, the Euler product gives $|\zeta(\sigma+iv)|\gg\log x$, since prime powers above the first contribute boundedly and $\sum_{p>x}p^{-\sigma}=O(1)$ by Chebyshev. The Vinogradov–Korobov estimate $\ll(\log(2+|v|))^{2/3}$ for $|v|\ge3$ is incompatible with this since $|v|\ll x^2$; for instance extend [Ford, Theorem 1](https://www.ford126.web.illinois.edu/wwwpapers/zetabd.pdf#page=1) at real part one to $1\le\Re z\le2$ by the maximum principle on $(z-1)\zeta(z)\exp((z-1-iv)^2)$, using absolute convergence at real part two. For bounded $v$ the simple pole gives $|v|\ll1/\log x$. Along iterated squaring the $t_x$ therefore converge to some $t$. Passing to a subsequence with fixed $\psi_x=\psi$, and taking finite partial sums before the limit, gives
$$
 u(n)=w(n)n^{-it},\qquad \sum_p |u(p)-\psi(p)|^2/p<\infty.
$$

Factor $\psi$ on units into local characters $\psi_p$ of $\mathbb Z_p^\times$, trivial outside its modulus. For nonzero $z\in\mathbb Z_p$ set, with $v=v_p(z)$,
$$
 u_p(z)=\psi_p(p^{-v}z)\,u(p)^v\prod_{q\ne p}\overline{\psi_q(p)}^{\,v}.
$$
At $p\mid B$ we only use units, with the power of exponent zero equal to one. On $(n,B)=1$, $u(n)=\prod_p u_p(n)$ by cancellation of the cross terms.

The ratio $u(n+B)/u(n)$ under harmonic sampling conditioned on $(n,B)=1$ converges in law to
$$
 \prod_p u_p(Z_p+B)/u_p(Z_p)
$$
for independent Haar $Z_p\in\mathbb Z_p$, conditioned to be units at $p\mid B$. Indeed finite primes follow by truncating valuations and using CRT. For all sufficiently large primes $u_p(z)=\exp(i a_p v_p(z))$ with $-\pi<a_p\le\pi$ and $\sum a_p^2/p<\infty$. In the independent model the tail phases in the ratio have mean zero and variances $O(a_p^2/p)$, so the series converges in mean square. In the arithmetic model first sample uniformly through $x$ and omit the conditioning. For primes above $y$ the probability of a square divisor of either argument costs $O_B(\sum_{p>y}p^{-2})$. Outside that event the tail phase is a difference of the strongly additive sums $\sum_{p>y,\,p\mid n}a_p$ at $n+B$ and $n$. The classical Turán–Kubilius inequality with the same center $\sum_{y<p\le x+B}a_p/p$ for both arguments gives mean square $O_B(\sum_{p>y}a_p^2/p)$ for this difference, by bounding both centered second moments through $x+B$. Partial summation and the positive unit density give the required uniform tail control in logarithmic probability.

The limiting product equals one almost surely by the assumption and $(1+B/n)^{-it}\to1$. Each factor is independent of the product of the rest and hence constant almost surely. For $p\nmid B$, condition on $v_p(Z_p)=v$ much larger than the conductor exponent of $\psi_p$. Then $u_p(Z_p+B)$ is fixed, whereas $p^{-v}Z_p$ runs over the units, forcing $\psi_p$ trivial. Comparing successive such $v$ also forces $u(p)\prod_{q\ne p}\overline{\psi_q(p)}=1$. Thus $u$ on the units modulo $B$ is given by a character of modulus supported on primes dividing $B$, so is periodic there. The logarithmic shift condition forces exact period $B$ there by periodicity. Complete multiplicativity on units now gives a character modulo $B$, as required.
