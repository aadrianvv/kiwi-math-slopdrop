# Periodic asymptotics for Ewens invariant sets

Research draft, 12 December 2026. All numbered citations prefixed GS refer to [Green and Sawhney, arXiv:2604.28116v1](https://arxiv.org/abs/2604.28116v1). We use their deep probabilistic estimates as black boxes.

[Burnette, arXiv:2611.41875v1, §6](https://arxiv.org/abs/2611.41875v1) asks for the asymptotic equivalent at intermediate Ewens parameters and whether periodic factors occur when the permutation size goes to infinity first. His Proposition 4.17 gives the order of magnitude even for finite permutations. GS give the equivalent for the uniform parameter. They conjecture genuine oscillation there. We obtain the equivalent in the iterated limit and prove genuine oscillation outside a locally finite exceptional set. This leaves undecided whether the uniform parameter is exceptional. We also leave monotonicity in Green's Problem 87 open.

## Statement

Let $b=\log 2$, $\lambda=1/b$, and fix $\lambda/2<\theta<\lambda$. Set

$$
q=\theta b,\qquad c=-\log_2 q\in(0,1),\qquad
\delta=\theta-\lambda(1+\log q).
$$

For independent $Z_i\sim\mathrm{Pois}(\theta/i)$ define

$$
I_k=[z^k]\prod_{i\le k}(1+z^i)^{Z_i},\qquad p_\theta(k)=\Pr(I_k>0).
$$

This is the limiting invariant-set count model obtained by letting the size of an Ewens permutation tend to infinity for each fixed $k$ (Burnette (2.6)). Our proposed result is

$$
p_\theta(k)=k^{-\delta}(\log k)^{-3/2}
\left(F_\theta(\log_2 k)+o(1)\right).
$$

Here $F_\theta$ is positive, smooth and one-periodic. **Its first Fourier coefficient is nonzero for all but a locally finite set of parameters** in this open interval. In particular for each of those nonexceptional parameters, no constant leading coefficient works.

The main idea is to keep both path measures independent of $\theta$. It is essential to retain the real sizes of the two random densities before projecting their logarithms onto the circle. Their Mellin transforms then vary holomorphically with the parameter.

The [multiplicity supplement](../../../self-posed/r160-conditional-invariant-set-counts/PROOF.md) treats the conditional law of the number of invariant sets throughout the same interval.

## 1. Two fixed measures

Use independent walks $B,B'$ with increments $\mathrm{Pois}(1)-1$ and $1-\mathrm{Pois}(1)$ respectively, starting at zero. Write $h,h'$ for their survival functions in GS (8.1)–(8.2). The finite measure $\omega_m$ on paths staying above or at $-m$ gives a legal prefix of length $L$ its ordinary probability times $h(m+B_L)$, and likewise for $\omega'_m$ with $h'$. This is GS Lemma 8.2. Define

$$
U=\sum_{m\ge0}\omega_m|_{\{\min_{i\ge0}B_i=-m\}},\qquad
V=\sum_{m\ge0}\omega'_m|_{\{\min_{i\ge0}B'_i=-m\}}.
$$

Include independent auxiliary uniforms under these measures. In bin $i=1,2,\ldots$ sample $1+\Delta B_i$ independent uniform locations $u$ in $(i-1,i]$ on the upper side. On the lower side sample $1-\Delta B'_i$ such locations $v$ and map each to $x=\min\{j:H_j\ge bv\}$, with $H_j$ harmonic numbers. Use all bins through $L$ to define

$$
R_L=2^{-B_L}\#\left\{J:\sum_{j\in J}2^{-u_j}\in[1-2^{-L},1]\right\},
\qquad T_L=2^{B'_L-L}\#\left\{\sum_{j\in J}x_j:J\text{ a subset}\right\}.
$$

Thus $R_L$ counts choices, whereas $T_L$ counts distinct sums. These are precisely the starred statistics of GS Definitions 7.1 and 6.1.

The limits $R,T$ exist almost everywhere. Indeed $T_L$ decreases, and GS (7.16) gives summable $L^2$ norms of successive differences for each upper walk satisfying their positivity condition with some finite threshold. This holds almost everywhere under each $\omega_m$ by GS (8.7) and Lemma 8.15, applied first to finite prefixes, then to increasing prefix lengths and thresholds. The same argument gives the boundedness condition with some finite constant by GS Lemma 8.12.

For $0<a<1$ we have

$$
0<\int R^a\,dU<\infty,\qquad 0<\int T^a\,dV<\infty. \tag{1}
$$

Here are details on domination. On a path first reaching its minimum $-m$ at time $j\le L$ let $r$ be the least positive integer with $|\Delta B_i|\le r i^{1/100}$ for every $i$, and use the analogous convention below. GS (7.5)–(7.6) and Hölder give, conditionally on the path,

$$
\mathbb E R_L^a\ll r^3(1+j)^{1/100}2^{-(1-a)m}.
$$

For $T_L^a$ the bound is $O(r(1+j)^{1/100}2^{-am})$ by GS (6.7). The integrals of the polynomial prefactors on each stratum are polynomially bounded in $m$ by Cauchy–Schwarz, GS (8.16) and Corollary 8.13. For the minimum-time estimate, reverse the first $j$ increments and negate them. The probability of staying above or at $-m$ and ending at $-m$ equals the opposite walk's probability of staying nonnegative and ending at $m$. GS Lemma 8.4 bounds this by $C(1+m)(1+j)^{-3/2}$. Multiply by the harmonic weight at zero for the infinite measure, or by at most $C(N+1-j)^{-1/2}$ for survival through $N$. These bounds prove convergence of the integrals with cutoff $j\le L$, using conditional $L^2$ convergence for fixed upper paths. At $a=-\log_2 b$, GS (15.16), (15.24), Propositions 15.5–15.6 and §§15.4–15.5 show that both limits have positive mass. Positivity at all other $a$ follows immediately.

## 2. A transfer argument

Write $k=2^{n+\xi}$ with $n=\lfloor\log_2 k\rfloor$. Use the GS tilted law $A$ of independent counts of means $n/(iH_k)$ for $1\le i\le k$. Under GS §5 this is sampled using the first $N=\lceil n/2\rceil$ upper bins and $N'=\lfloor n/2\rfloor$ lower bins, mapping locations $n-u$ and $v$, respectively, by $\widetilde\phi(w)=\min\{j:H_j\ge wH_k/n\}$. In particular

$$
D=|A|-n=B_N-B'_{N'}.
$$

Let $E_{d,m,l}$ be the tilted probability of attaining $k$ with $D=d$ and respective walk minima $-m,-l$ through these lengths including time zero. We use two consequences of GS. First, uniformly,

$$
n^{3/2} E_{d,m,l}\ll (1+m+l)^C\min(2^{-m},2^{d-l}). \tag{2}
$$

These are GS (13.11)–(13.12). For clarity about ranges, in the proof one may take the maximum $r$ of the two increment bounds throughout. The sum of numbers below the first $j$ upper bins is at most $Cr(1+j)^{1/100}2^{n-j}$ by geometric summation (indices beyond the midpoint have distance from the upper end at least their lower bin index up to one). For $j$ the upper minimum time there are $2^{j-m}$ upper choices. If the displayed remainder exceeds $k/2$ the first bound with polynomial factors in $r,1+j$ is trivial. Otherwise each successful upper choice needs a term in the first $O(1+\log r)$ bins, giving point probability $O(r^C2^{-n})$ by GS (5.8). For the lower minimum time $j'$ there are $2^{n+d-j'-l}$ choices outside those lower bins and $O(r(1+j')^{1/100}2^{j'})$ possible residual values. The same point bound applies unless $Cr(1+j')^{1/100}2^{j'}\ge k/2$, when the resulting bound is trivial since $n+d\ge j'+l$. Absorb products by $r^C+(1+j)^{2/100}+(1+j')^{2/100}$ after increasing $C$. GS Lemma 8.10 and (13.9)–(13.10) integrate each term separately with factor $O((1+m+l)^C n^{-3/2})$. The endpoint bound used in Lemma 8.10 for negative endpoints follows as well by splitting the walk in half, imposing survival on the first half and using the unrestricted Poisson point bound on the second. This proves (2) for arbitrary discrepancies and minima.

Second, for each fixed triple, along $\xi\to t\in[0,1]$,

$$
n^{3/2} E_{d,m,l}\longrightarrow
\sqrt{\pi/2}\int(1-e^{-2^{d-t}RT})\,dU_m\,dV_l, \tag{3}
$$

where subscripts denote individual strata. To see this directly, fix the GS hierarchy (11.3) at level $M$ large compared with the triple. Restrict to their good set (13.16) with superscript 2, apply Proposition 12.1, then enlarge to superscript 1. Lemma 13.4 bounds both discarded probabilities by $O(e^{-10M} n^{-3/2})$, and the proposition's error after scaling is $O_{d,m,l}(1/\ell_*)$ by Lemma 8.10. The remaining integrand is $1-\exp(-2^{d-\xi}R_LT_L)$ for fixed $L=L(M)$ and depends only on the two prefixes and their uniforms. Each legal prefix has reached its prescribed minimum. Lemma 8.9 therefore supplies the two harmonic weights and factor $(\sqrt\pi/4)(n/N)^{3/2}\to\sqrt{\pi/2}$, exactly as in GS (14.2). There are finitely many allowed prefixes at fixed $M$. As $M\to\infty$, the prefix cutoffs tend almost everywhere to one on the indicated strata by the path bounds above and finiteness of the first minimum time. Bounded convergence proves (3). This order of limits requires no uniform rate in the hierarchy.

The exact likelihood ratio on the slice $D=d$ is

$$
e^{n-\theta H_k}(\theta H_k/n)^{n+d}
=(1+o(1)) k^{-\delta}e^{\gamma(\lambda-\theta)}q^{d-\xi}
$$

for fixed $d$, using $H_k=b(n+\xi)+\gamma+o(1)$. For unrestricted $d$ the part with exponent $d$ is exactly $q_k^d$ with $q_k=\theta H_k/n$ in a compact subinterval of $(1/2,1)$ for large $k$. Bound the minimum in (2) by $2^{-(1-a)m+a(d-l)}$, choosing $a>0$ small for $d\ge0$ and $a<1$ close to one for $d<0$. This gives a summable majorant after multiplication by $q_k^d$. Thus (3) can be summed. With $C_\theta=\sqrt{\pi/2}\,b^{3/2}e^{\gamma(\lambda-\theta)}$ we obtain

$$
F_\theta(t)=C_\theta\int\sum_{d\in\mathbb Z}
q^{d-t}(1-e^{-2^{d-t}RT})\,dU\,dV. \tag{4}
$$

## 3. Oscillation

Put $g_c(t)=\sum_d 2^{-c(d-t)}(1-e^{-2^{d-t}})$. The series and all its derivatives converge uniformly on compact sets by geometric decay at both ends. The integrand in (4) is $(RT)^c g_c(t-\log_2(RT))$ with value zero at zero. Equation (1) gives positivity and smoothness, completing the subsequence argument for the asymptotic.

Write $M_R(z)=\int R^z\,dU$ and $M_T(z)=\int T^z\,dV$ on $0<\Re z<1$, with zero powers at zero interpreted by continuity from positive bases. These are holomorphic by (1) and domination on closed substrips. For $r\in\mathbb Z$ set $z_r=c-2\pi i r/b$. Unfolding the periodization against $e^{-2\pi i r t}$ and integrating by parts gives

$$
\widehat F_\theta(r)=
C_\theta\frac{\Gamma(1-z_r)}{b z_r}M_R(z_r)M_T(z_r).
$$

The gamma factor never vanishes. The product of Mellin transforms is strictly positive on the real interval by (1), so its zeros are isolated in the strip. Taking $r=1$ proves the assertion. Even the set of parameters at which *any* Fourier coefficient vanishes is at most countable, by a countable union. This last assertion does not imply local finiteness of that larger set.
