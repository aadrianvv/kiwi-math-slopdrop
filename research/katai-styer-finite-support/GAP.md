# A fixed gap for circle cancellation and finite cluster sets

Research draft. Proposed proof, pending independent review. Uses the [circle cancellation theorem and its finite linear dependence principle](CIRCLE.md).

## 1. Results

Write $\mathbb T=\mathbb R/\mathbb Z$, $\|x\|$ for distance to zero and $e(x)=\exp(2\pi i x)$. All functions in the theorem are **completely additive**: $F(ab)=F(a)+F(b)$ without a coprimality condition. Write $\Delta_h F(n)=F(n+h)-F(n)$, $\Delta=\Delta_1$.

**Gap theorem.** For every $k\ge1$ there exists $\delta_k>0$ such that for any completely additive $F_0,\ldots,F_{k-1}:\mathbb N\to\mathbb T$ and
$$
 U(n)=\sum_{j=0}^{k-1}F_j(n+j),
$$
we have
$$
 \limsup_{n\to\infty}\|\Delta U(n)\|<\delta_k
 \quad\Longrightarrow\quad
 F_j(n)=t_j\log n \quad(t_j\in\mathbb R,\ n\ge1).                       \tag{1}
$$
In particular if all limit points of $U(n)$ as $n\to\infty$ lie in an arc of length $<\delta_k$, then also $\sum t_j=0$ and $U(n)\to0$. Indeed the hypothesis of (1) holds by compactness, and a nonzero real multiple of $\log n$ has the entire circle as its limit set, by unboundedness and vanishing increments.

**Finite cluster sets.** The set of subsequential limits of $U(n)$ as $n\to\infty$ is finite if and only if
$$
 F_j(n)=t_j\log n+H_j(n),\qquad
 \sum_j t_j=0,\qquad mH_j=0\quad\text{for some integer }m\ge1.          \tag{2}
$$
In one direction use simultaneous integer approximation to send the finitely many limits by one positive multiplier $m$ into an arc about zero of length $<\delta_k$. Apply the first result to $mU$. The converse follows immediately. Thus every member of a finite cluster set is torsion. Both assertions allow arbitrary fixed integral shifts by zero padding.

For one difference, [Klurman–Mangerel, Theorem 1.6 and Corollary 1.7](https://arxiv.org/pdf/1707.07817#page=4) give the sharper full-circle or full finite subgroup alternative, in particular covering the one-input instance of (1). We do not deduce such a dichotomy for all tuples. This is also different from estimates on ordinary complex higher differences of multiplicative functions, as in [De Koninck–Kátai–Phong (2021)](https://publi.math.unideb.hu/paper/2430).

The closure of **all values** in [Hao–Kátai–Phong (2014), Conjecture 5.3](https://ac.inf.elte.hu/Vol_043_2014/doi/267_43.pdf#page=7) can include infinite-order values even when the sole subsequential limit is zero: take $F_0=-F_1=t\log$ with $t\log 2$ irrational. This refutes that literal formulation; (2) concerns genuine accumulation at infinity.

## 2. A binary criterion on all residue classes

For completely additive $J$, suppose that for every modulus $M\ge1$ and residue $a$,
$$
 \limsup_{X\to\infty} M\,\mathbb E_{n\le X}^{\log}
  \mathbf1_{n\equiv a\bmod M}|e(\Delta J(n))-1|^2\ \le\ 1/100,          \tag{3}
$$
where logarithmic averages have weights proportional to $1/n$. Then $J(n)=t\log n$ for some real $t$.

Here are details of this use of the binary theory. Put $g=e(J)$. The unrestricted correlation of $g(n+1)$ with $g(n)$ has real part bounded below by $0.99$ for all sufficiently large $X$. As in the [unit-phase appendix](../relative-recurrence/PROOF.md), [Tao, Theorem 1.3](https://arxiv.org/pdf/1509.05422#page=5) with full harmonic range gives a Dirichlet character $\psi_X$ of bounded modulus and $|v_X|\ll X$ with
$$
 \sum_{p\le X}|g(p)-\psi_X(p)p^{iv_X}|^2/p\ll1 .
$$
Comparing $X$ with $X^2$ and raising to a common multiple $l$ of the possible character orders gives $\sum_{p\le X}(1-\Re p^{iw})/p\ll1$, $w=l(v_X-v_{X^2})$. Hence $|\zeta(1+1/\log X+iw)|\gg\log X$ by the Euler product. Vinogradov–Korobov for $|w|\ge3$ and the pole at 1 for bounded $w$ give $w\ll 1/\log X$ in absolute value; see the same appendix for the bounds. Along iterated squaring, $v_X$ thus converges to a fixed $v$ and passing to a subsequence with fixed character yields
$$
 u(n)=g(n)n^{-iv},\qquad \sum_p |u(p)-\psi(p)|^2/p<\infty.
$$

Factor $\psi$ on units into local characters $\psi_p$ on $\mathbb Z_p^\times$, trivial away from its modulus. Put, for $z\in\mathbb Z_p\setminus\{0\}$ and $b=v_p(z)$,
$$
 u_p(z)=\psi_p(p^{-b}z)\,u(p)^b\prod_{\ell\ne p}\overline{\psi_\ell(p)}^{\,b}.
$$
The harmonic limiting law of $u(n+1)/u(n)$ is the independent product of $u_p(Z_p+1)/u_p(Z_p)$ for Haar $Z_p$. The joint law includes the residues of $n$ at any fixed moduli. Indeed $u(n)=\prod_p u_p(n)$ by cancellation, and truncations follow by CRT. For large primes write $u(p)=\exp(i\alpha_p)$ with $|\alpha_p|\le\pi$; then $\sum\alpha_p^2/p<\infty$. The tail of the phase difference has mean zero and vanishing variance in the independent model. In the arithmetic model discard a tail prime square dividing either input at a cost tending to zero, then use Turán–Kubilius on the two strongly additive tails with the same center through $X+1$, and partial summation, exactly as in the appendix. The resulting convergence in probability of the truncation error persists on any **fixed** residue class.

Removing the phase $n^{iv}$ does not affect (3). At a fixed $p$, any two possible values $\rho,\rho'$ of the local ratio with both arguments nonzero can be fixed individually by residue classes modulo powers of $p$. In the two conditional models the remaining product has the same law. By (3) both products are within $1/10$ of 1 in $L^2$, so $|\rho-\rho'|\le1/5$. Taking $v_p(Z_p)$ arbitrarily large fixes $u_p(Z_p+1)$; varying the unit part of $Z_p$ forces $\psi_p$ trivial (no nontrivial subgroup of the circle has this small a diameter). This holds at every $p$. Varying the large valuation now gives the same diameter bound for successive powers of $u(p)$ and all their pairwise differences, so $u(p)=1$. This proves the criterion.

## 3. From small pointwise increments to the unshifted aggregate

We prove that there are $m\ge1$ and $\epsilon_0>0$ depending only on $k$ such that
$$
 \limsup\|\Delta U(n)\|\le\epsilon<\epsilon_0
 \quad\Longrightarrow\quad m\sum_j F_j(n)=t\log n                       \tag{4}
$$
for some real $t$. Put $r=k+1$, $s=r-1$, and
$$
 W_0=-F_0,\qquad W_j=F_{j-1}-F_j\ (1\le j<k),\qquad W_k=F_{k-1}.
$$
Thus $\sum W_j=0$, $\sum jW_j=\sum F_j$, and
$$
 R_d(n)=\sum_{j=0}^{r-1}W_j(n+jd),\qquad R_1(n)=\Delta U(n).
$$

Work on any subsequence on which all harmonic averages used below converge, passing to a diagonal subsequence as needed; there are only countably many functions, shifts and moduli in use. Let
$$
 \mathcal D_M(Y)=\max_{a\bmod M}
 \left(\lim_X M\,\mathbb E_{n\le X}^{\log}
 \mathbf1_{n\equiv a\bmod M}|e(Y(n))-1|^2\right)^{1/2}.
$$
This is invariant under fixed translation of the argument, subadditive by the phase triangle inequality, and $\mathcal D_M(Y(q\,\cdot))\le\mathcal D_{qM}(Y)$ for fixed integer $q\ge1$, by sampling the multiples of $q$. The tail from $X$ to $qX$ has bounded harmonic weight.

### 3.1. Unit steps on every progression

For each $M$ and each $\eta>0$ there is $L$ divisible by $M$ such that
$$
 \mathcal D_M(R_d)\le 2\pi\epsilon+\eta\qquad(d\ge1,\ (d,L)=1).          \tag{5}
$$
To see this, expand each indicator of $a\bmod M$ in a finite linear combination of 1-bounded multiplicative functions $g$ which on units modulo $M$ equal a character $\chi$ and satisfy $g(dn)=\chi(d)g(n)$ for $(d,M)=1$. Locally at $p^v\parallel M$ the zero class is given by 1 minus the multiplicative indicator $v_p(n)<v$. For a nonzero class of valuation $b<v$, use character orthogonality on the unit part modulo $p^{v-b}$; the terms are
$$
 \mathbf1_{v_p(n)=b}\,\xi(n/p^b).
$$
For $b=0$ this is just a character. For $b>0$, write it as the difference of two multiplicative functions equal to $\xi$ on integers coprime to $p$, with values $\mathbf1_{a=b}$ and 0 respectively at positive powers $p^a$. Multiply across the primes.

For each resulting $g$, apply [Tao–Teräväinen, Theorem 1.2(i),(iii)](https://arxiv.org/pdf/1708.02610#page=6) to the correlation of $g(n)e(W_0(n))$ and $e(W_j(n+jd))$ for $j>0$. The product of the underlying multiplicative functions at a common argument is exactly $g$, hence weakly pretends to $\chi$. The correlation
$$
 C_g(d)=\lim_X\mathbb E_{n\le X}^{\log} g(n)e(R_d(n))
$$
is therefore uniformly approximable by periodic $\chi$-isotypic functions, so $C_g(d)$ is arbitrarily close to $\chi(d)C_g(1)$ simultaneously on units of a suitable modulus. A generalized limit along the subsequence agrees with the limits here. Taking a common modulus $L$, the limiting sum with the indicator of $n\equiv a$ and phase $e(R_d(n))$ is arbitrarily close to that with the indicator of $dn\equiv a$ and phase $e(R_1(n))$. The latter has conditional phase error at most $2\pi\epsilon$ on its class. This gives (5) by expanding the square; the approximation error can depend on $M,\eta$.

### 3.2. Mixed differences with arbitrary increments

Uniformly for positive integers $h_1,\ldots,h_s$ and every $j$,
$$
 \mathcal D_M\!\left(\Delta_{h_1}\cdots\Delta_{h_s}W_j\right)
 \ll_k\epsilon .                                                       \tag{6}
$$
Take $Q=r!\prod_{p\le2^s}p$, and index the $s$ steps instead by $i\ne j$, $0\le i<r$. Set $c_i=Qh_i/(j-i)$. With $L$ from (5) for modulus $QM$, choose $d$ so all $d_S=d+\sum_{i\in S}c_i$ are positive and coprime to $L$. Indeed primes up to $2^s$ divide all $c_i$, and at a larger prime at most $2^s$ residues are forbidden. Use CRT. Sum the $R_{d_S}(n-\sum_{i\in S}i c_i)$ with signs $(-1)^{s-|S|}$. Toggling $i$ cancels its contribution; what remains is $\prod_{i\ne j}\Delta_{Qh_i}W_j(n+jd)$. By (5), translation invariance and subadditivity this gives a $\mathcal D_{QM}$ bound $2^s(2\pi\epsilon+\eta)$. Remove the translate and sample $Qn$; complete additivity gives the desired differences of $W_j(n)$ because $s\ge1$. Let $\eta\downarrow0$. The constant in (6) does not depend on the sizes of the steps.

### 3.3. Bounded interpolation at small steps

There exists an integer $b=b(k)\ge1$ such that
$$
 \mathcal D_M(bR_d)\ll_k\epsilon\qquad (0\le d\le s).                 \tag{7}
$$
At $d=0$ this is exact. Fix $1\le d_0\le s$. Interpolate at zero using the $s$ nodes $a_i=1+i r!$, $0\le i<s$, obtaining integer weights $b_i$ after clearing a common denominator $b$. Thus $bP(0)=\sum b_i P(a_i)$ for polynomials of degree $<s$. For $L$ in (5), choose $h>0$ so all $d_0+a_i h$ are coprime to $L$. At primes $\le r$ just one residue is forbidden. At larger primes $d_0$ is a unit, so a coefficient $a_i$ vanishing there causes **no** obstruction, and at most $s$ residues are forbidden.

For $Y_\ell=R_{d_0+\ell h}$, the error $bY_0-\sum b_iY_{a_i}$ is a fixed integer combination of forward $s$-th differences in $\ell$: $b-\sum b_i X^{a_i}$ is divisible by $(X-1)^s$ in $\mathbb Z[X]$. Those differences are sums of translates of $\Delta_{jh}^s W_j$, and hence have $\mathcal D_M$ bounded by $O_k(\epsilon)$ by (6), also trivially for $j=0$. This uses the uniformity in $h$. Apply (5) to the nodes and let $\eta\downarrow0$ to obtain (7).

### 3.4. The first moment

For $s=1$, (6) gives directly the desired small bound for $\mathcal D_M(\Delta\sum jW_j)$. For $s\ge2$, form real polynomials $P_j(y)$ of degree $<s$ representing $W_j(n+y)$ at $y=0,\ldots,s-1$, by choosing arbitrary real lifts there. At every fixed nonnegative integer $y\le (r+1)s$, the error modulo one is a bounded integer combination of translates of $\Delta^s W_j$, by extrapolating with the difference identity. In particular all these errors have $\mathcal D_M\ll_k\epsilon$.

Consider the bivariate polynomial
$$
 K(x,d)=\sum_j P_j(x+jd).
$$
By (7) and translation invariance, $b K(x,d)$ modulo one has $\mathcal D_M\ll_k\epsilon$ at the grid $0\le x,d<s$. But
$$
 \sum_j j\,[P_j(1)-P_j(0)]
   =\sum_{h=1}^{s-1} \frac1h [x^{h-1}d]K(x,d).
$$
Indeed a monomial of degree $h$ acquires coefficient $hj$ at $x^{h-1}d$. The right side is a fixed rational linear combination of grid values by interpolation. Clearing denominators and multiplying by $b$ therefore gives
$$
 \mathcal D_M\!\left(m\Delta\sum_j F_j\right)\ll_k\epsilon
$$
with a positive integer $m=m(k)$. The identity after clearing denominators is independent modulo one of all lift choices. The argument applies to every subsequential limit and the constants are uniform in $M$. Taking $\epsilon_0$ sufficiently small and using §2 proves (4).

## 4. A stable descent by one difference

We need the following quantitative variant of the second implication of [CIRCLE, §4](CIRCLE.md). For $r$ completely additive terms $A_j$ put $V(n)=\sum_{0\le j<r}A_j(n+j)$. There exist $b_r\in\mathbb N$, $C_r<\infty$ and $\eta_r>0$ depending only on $r$ such that
$$
 \limsup\|\Delta^2 V(n)\|\le\eta<\eta_r
 \quad\Longrightarrow\quad
 \limsup\|b_r\Delta V(n)\|\le C_r\eta.                                 \tag{8}
$$

To verify this, fix once and for all the finite relation in [CIRCLE, §3](CIRCLE.md) with $c_{2^i}=[z^i]\prod_{\ell=0}^{r-1}(z-2^\ell)$ for $0\le i\le r$ and the other coefficients zero. Use its $Q$ and a common multiple $L$ of its steps and $Q2^r$ as there. Put $v=\Delta V$, $N=L\lfloor n/L\rfloor$, $x=\lfloor n/Q\rfloor$. With the substitution $x_{j,t}=\Delta_L A_j(N+t)$ in that finite relation, any defining row at step $d$ and translate $a$ becomes
$$
 \Delta_{L/d} V(N/d+a)
   =(L/d)v(\lfloor n/d\rfloor)+O_r(\eta)+o(1)
 \quad\bmod 1.
$$
Indeed the left side is a sum over $L/d$ terms at bounded shifts from $\lfloor n/d\rfloor$, and $\limsup\|\Delta v\|\le\eta$. The constants may use the entire fixed finite relation. Hence with $S v(x)=v(\lfloor x/2\rfloor)$,
$$
 \limsup_{x\to\infty}\| M P(S)v(x)\|\ll_r\eta,\qquad
 P(z)=\prod_{\ell=0}^{r-1}(z-2^{\ell+1}),\qquad M=L/(Q2^r).
$$
Lift $v$ to a real $T$ with $\limsup|\Delta T|\le\eta$ by choosing the shortest increments. The real sequence $M P(S)T$ also has increments with upper absolute limit $O_r(\eta)$, because every floor argument advances by zero or one. For sufficiently small $\eta_r$ its nearest integer is eventually fixed, say $z$, and $\limsup |M P(S)T-z|\ll_r\eta$. The elementary estimate
$$
 \limsup |(S-\rho)u|\le D,\quad \rho>1
 \quad\Longrightarrow\quad \limsup |u|\le D/(\rho-1)
$$
follows by first bounding $u$ inductively, then taking the upper limit in $\rho|u(x)|\le |u(\lfloor x/2\rfloor)|+D+o(1)$. Apply this through the factors to $u=T-z/(M P(1))$. Clearing its fixed denominator by $b_r=M|P(1)|$ proves (8).

## 5. Closing the induction

Assume $\limsup\|\Delta U\|\le\epsilon$ with $\epsilon$ sufficiently small in terms of $k$. By (4), after multiplying every input by $m=m(k)$, their unshifted sum is $t\log n$. Subtract this logarithm from the first multiplied input. The modified tuple has zero sum as functions, and the upper limit for the absolute circle increment of the shifted sum is at most $m\epsilon$.

When $k>1$, the modified shifted sum equals $\Delta V$ with $k-1$ terms whose coefficients are the tail sums $\sum_{j>i}m F_j$ at $i=0,\ldots,k-2$. By (8) and the induction hypothesis on $k-1$, each such coefficient multiplied by $b_{k-1}$ is logarithmic, provided $m\epsilon<\eta_{k-1}$ and $C_{k-1}m\epsilon<\delta_{k-1}$. Taking differences of the tail sums and restoring the removed logarithm shows that $N F_j$ is logarithmic for all $j$ with $N=m b_{k-1}$ depending only on $k$. When $k=1$ this conclusion holds directly by (4), with $N=m$.

Finally subtract these logarithms divided by $N$ from the corresponding original inputs. The residuals are $N$-torsion, and their shifted sum still has upper increment limit at most $\epsilon$. Taking also $\epsilon<1/N$ forces its increments to vanish eventually. Consequently $\Delta U(n)\to0$. Apply the [circle cancellation theorem](CIRCLE.md) to the completely additive coefficients $W_j$ of $\Delta U$: all are logarithmic, and the $F_j$ are recovered by tail sums. These are finitely many positive smallness conditions at each induction stage, proving (1) without any claim about the best gap.
