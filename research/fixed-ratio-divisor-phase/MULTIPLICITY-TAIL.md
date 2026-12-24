# The large-multiplicity tail of the divisor-interval profiles

**Research draft.** This companion uses [*A phase asymptotic for divisors in a fixed-ratio interval*](PROOF.md) (Part I) and [*Fourier control of the fixed-ratio divisor profiles*](FOURIER.md) (Part II). Its subject is the natural-density setting, not a pinning on the total log of a sampled integer.

Fix $w>0$. Use the natural densities $\varepsilon_j(y,w)$ of integers with exactly $j$ divisors in $(y,e^w y]$, and the corresponding phase functions $F_j$ of Part I. Put
$$
b=\log 2,\qquad a=-\frac{\log b}{b}=0.52876\ldots,\qquad
\eta=1-\frac{1+\log b}{b},\qquad
\log_{(2)} x=\frac{\log x}{b}.
$$

**Theorem.** There is a continuous strictly positive one-periodic function $Q_w$, given in §5, such that
$$
\boxed{\displaystyle
\sum_{j\ge r} F_j(v)
= r^{-a}\log_{(2)} r\,\left[Q_w\big(v+\log_{(2)}r\big)+o(1)\right]
\qquad(r\to\infty)
}
\tag{1}
$$
uniformly in the phase $v$.

The order of limits is important. For each fixed positive integer $r$ the left side is
$$
\lim_{\substack{y\to\infty\\ \log_{(2)}\log y\to v\bmod1}}
 (\log y)^\eta(\log\log y)^{3/2}
 \sum_{j\ge r}\varepsilon_j(y,w),
$$
by subtracting finitely many frequencies from the positive-hit law in Part I. **Then** we let $r\to\infty$. This yields a logarithmically enhanced power tail for the limiting conditional distribution after division by $F_+(v)$. In particular its moments of positive order $p$ are finite exactly for $p<a$, by summation by parts. Compare [Ford, Annals of Mathematics 168 (2008), §1.6(iv), p. 380](https://arxiv.org/pdf/math/0401223#page=14) on dependence on the multiplicity. We do not give individual large-$r$ asymptotics for $F_r$, a uniform estimate with $r$ growing with $y$, or a proof that $Q_w$ is nonconstant.

## 1. The compound Poisson representation

Recall the finite bottom and top measures $\mathcal L_m,\mathcal T_l$ of Part II, §1, of masses $U_m,l+1$, increasing in the respective nonnegative integer parameters. We write $\mathcal L_\infty,\mathcal T_\infty$ for their increasing limits. Nonnegative integrations below can be read throughout as increasing limits from finite product measures; in particular a factored integrand can be integrated by taking the limits of the individual integrals. Write $W=W_\infty$, $R$ as in Part I, and $f=f_{1/2}$ for the top subsum density of Part I. We use $f$ only on $\{f>0\}$ whenever taking logarithms. From the finiteness and positivity of the measure $\nu$ in Part II, §3, and its factorization into weights on the two ends, we have
$$
0<\int f^a\,d\mathcal T_\infty<\infty,\qquad
0<\int W(RL_1)^a\,d\mathcal L_\infty<\infty .
\tag{2}
$$
Indeed the product of the two integrals at equal finite indices has a finite positive limit, and each is nondecreasing.

For bottom data fixed let $Y_\lambda$ be a compound Poisson variable: the sum of $j$ times independent Poisson variables of means $\lambda\ell_j$, over $j\ge1$. Here $\ell_j$ are the limiting normalized lengths for low multiplicity $j$, with $\sum_j\ell_j=L_1\le w$ by Part I (12). Use
$$
c=2^{v-\lfloor v\rfloor-1},\qquad C_0=\frac{b^{3/2}2^{-\eta}}{\sqrt{2\pi}}.
$$
Summing Part II (4) over $j\ge r$ and using Part I (22) gives
$$
\sum_{j\ge r}F_j(v)= C_0 c^a
 \iint W \sum_{s\in\mathbb Z} b^s
 \Pr(Y_{2^s R f/c}\ge r)\,d\mathcal L_\infty\,d\mathcal T_\infty .
\tag{3}
$$
The integral notation includes the independent end laws only, with the Poisson probabilities evaluated at the given environment.

## 2. Bottom mass, capacity and second moments

Let $\mathbb P_*$ denote the **unconditioned** bottom reference process: independent $\operatorname{Pois}(1)$ shell counts, the conditional prime-name probabilities of Part I, and independent $B$. The quantities $R$ and $W$ under this law are defined by the same limits. We will show, for every bounded continuous function $\varphi$ on the circle,
$$
\int W R^a \varphi(\log_{(2)} R)\,d\mathcal L_m
=2m\left(\mathbb E_*[W R^a\varphi(\log_{(2)}R)]+o(1)\right).
\tag{4}
$$
In addition,
$$
\int W(RL_1)^a\,d(\mathcal L_m-\mathcal L_{m-1})
 \ll_w (1+m)2^{-am}\qquad(m\ge1), \tag{5}
$
$
\sum_{j\ge1}j\ell_j=w,\qquad
V_2^*:=\sum_{j\ge1} j^2\ell_j<\infty\quad \mathcal L_\infty\text{-a.e.},\tag{6}
$
$
\int W R V_2^*\,d\mathcal L_m\ll_w (1+m)2^m . \tag{7}
$$

### The end weights

By Part I (4), summing the finite coefficient formula for $U_m$ at zero yields
$$
\sum_{m\ge0} U_m z^m=\frac{e^{1-z}}{1-z e^{1-z}},\qquad U_m=2m+O(1).
$$
Indeed the only zero of the denominator in $|z|\le1$ is 1: the argument equation forces $\arg z=\Im z$, which implies $z>0$ there, and the positive real equation has only the solution 1. The pole has principal term $2/(1-z)^2$, and after subtracting both polar terms the remainder is analytic on a larger disk.

Write $S_i=K_i-i$ for the centered bottom counts, started at zero. On a prefix of length $n$ the $\mathcal L_m$ weight relative to $\mathbb P_*$ is $U_{m-S_n}1_{\{\max_{j\le n} S_j\le m\}}$. Thus under $\mathcal L_m/U_m$ any fixed prefix converges in total variation to $\mathbb P_*$ as $m\to\infty$. The weights divided by $U_m$ for that prefix tend to one and are bounded since $S_n\ge-n$. For nonnegative coefficients of bounded sum,
$$
\int \exp\left(\sum_i d_i Z_i\right)d\mathcal L_m
\le U_m \exp\left(\sum_i(e^{d_i}-1)\right).
\tag{8}
$$
In fact on a finite prefix the tilt adds independent Poisson counts of means $e^{d_i}-1$, and the prefix weight can only decrease by monotonicity of $U_j$ from Part II. Pass to the limit by monotone convergence. In particular $W$ has bounded moments of each fixed order under the normalized laws, and its log can be approximated uniformly in $L^1$ by a fixed bottom prefix by Part I (2). The same is true under $\mathbb P_*$. The expected number of pairs of repeated prime names beyond index $D$ in shell order, meaning shells $i>D$, is $\ll\sum_{i>D}\exp(-2^{i-1})$ uniformly by (8) and the maximum prime atom. Also $B$ is finite and independent with all moments of $\tau(B)$ finite by Part I and the elementary bound $\tau(n)\ll_\epsilon n^\epsilon$ (apply $h+1\le p^{\epsilon h}$ for large $p$, with constant factors for finitely many small $p$). Thus $R_D=\tau(A_D)/2^{K_D}$ stabilizes to $R>0$ with uniformly negligible probability of later changes as $D\to\infty$, and $R_D\le\tau(B)$. These estimates give (4) by prefix approximation and uniform integrability, as well as $\mathbb E_*[WR^a]\in(0,\infty)$.

### A bound at a specified height

For $h\ge0,j\ge0$ and the same coefficient bound we have
$$
\int 1_{\{S_h=m-j\}}\exp\left(\sum_i d_i Z_i\right)d\mathcal L_m
\ll \frac{(1+m)(1+j)^2}{(h+1)^{3/2}}.
\tag{9}
$$
Indeed after any such prefix, with the prefix probability taken under $\mathbb P_*$ subject to the ceiling, the remaining count measure is the walk law with mass $U_j$ and new ceiling $j$, by the prefix weights. Apply (8) to it. Tilting the first $h$ steps adds counts of total $H$ with bounded mean. Given them, the old walk must satisfy the ceiling and end at $m-j-H$. Its probability is at most $q_h(j+H,m)$ by reversing the reflected walk, bounded by Part I (4). Average and use $U_j\ll1+j$ to get (9).

The measure $\mathcal L_m-\mathcal L_{m-1}$ is supported on paths which reach $m$. For clarity, restrict $\mathcal L_m$ to those staying below $m$ through time $n$. On this restriction the ratio of its prefix weight to that of $\mathcal L_{m-1}$ is $U_{m-S_n}/U_{m-1-S_n}$. It is uniformly bounded and tends to one $\mathcal L_{m-1}$-almost surely, because $S_n\to-\infty$ by Part I (10) on the limiting bottom path. That restriction there has full measure in the union over $C$, and the bottom marginal is the normalized $\mathcal L_{m-1}$ law. Testing against any fixed prefix then gives the claimed equality on paths staying below $m$ forever, by bounded convergence and uniqueness of finite measures.

If $S_h=m$, the limit $RL_1$ of the union length divided by $2^{K_D}$ is at most
$$
2^{-m}\left(w+\log B+\sum_{i\le h}2^{i-h}Z_i\right).
$$
Indeed use the span through $h$ and the fact that adding a label at most doubles the union length, even when its prime has already occurred. For the latter assertion the new divisor set is the union of the old one and its multiple by that prime. Apply (9) with $j=0$, include $W$ and the local count factor by coefficients $|\log(\mu_i/b)|+2^{i-h}1_{\{i\le h\}}$ of bounded sum, average the independent $\log B$ factor and sum over $h$. This proves (5).

### Mark second moments

Recall $n_D(v)$ from Part I, §4, the number of low divisors whose log plus $v$ lies in $(0,w]$. A common upper bound for $2^{-K_D}\int n_D(v)^2\,dv$ for all $D$ is obtained by counting pairs of independent low choices, retaining binary labels separately and adding a genuine divisor of $B$ on each side. Each overlap has length at most $w$, and requires a log difference of magnitude at most $w$. After dividing by $2^{K_D}$ the difference weights for each label are $1,1/2,1/2$ at $0,+1,-1$, so these upper sums increase with $D$. Conditional on $B$ and counts, the expectation of the infinite upper bound is
$$
\ll_w \tau(B)^2\left(1+\sum_{i\ge1}2^{S_i}\right).
$$
Indeed use the last nonzero label as pivot, at cost $O_w(2^{-i})$ in shell $i$ by Part I (2); the total weight with last nonzero at index $t$ is $2^{t-1}$. Multiplying by $W$ and integrating over $\mathcal L_m$ gives $O_w((1+m)2^m)$ by (9), summed over $i$ and $j=m-S_i$ with factors $2^{m-j}$. This bound includes the all-zero label difference by (8).

In particular the normalized second moments $\tau(A_D)^{-1}\int n_D^2$ are bounded almost surely over $D$, since $R_D\to R>0$. The finite normalized mark lengths have first moment exactly $w$. Uniform boundedness of their second moments for the given bottom sample allows passage of the first moment to the limit, and Fatou bounds $R V_2^*$ by the common upper bound. This proves (6)–(7).

## 3. The top density has no positive atoms

We need that the finite measure $f^a\,d\mathcal T_\infty$, pushed to the circle by $\log_{(2)} f$, has no atoms. It suffices to exclude any positive atom for $f=f_{1/2}$ under each finite $\mathcal T_l$, by countability of the lifts of a point on the circle.

Suppose that $\mathcal T_l(f=d)>0$ for some $d>0$. For $1/2\le c\le1$ put $t=-\log_{(2)}c$. Use the shifted measure $\mathcal Q_l$ of Part II, §2: the original unconditioned Poisson segment through time $t$, then a fresh $\mathcal T_l$ at scale $c$. On the event that the first segment is empty, $\mathcal Q_l\le\mathcal T_{l+1}$ as measures there. On that event the subsum probabilities defining $f_{c/2}$ have exactly the rescaled argument and width, so $f_{c/2}=f'_{1/2}/c$ almost everywhere for this restricted measure. Here the prime denotes the fresh copy. Indeed convergence in probability under $\mathcal T_{l+1}$ implies it under the dominated finite measure, and one can compare the smoothings directly. Consequently, for **each** $y=c/2\in[1/4,1/2]$,
$$
\mathcal T_{l+1}(y f_y=d/2)\ge e^{-t}\mathcal T_l(f=d)>0.
\tag{10}
$$

To pass to a joint statement, for a fixed top sequence $\mathbf x$ let $\sigma_{\mathbf x}$ be its fair Bernoulli subsum probability measure. The one-sided derivative
$$
g_{\mathbf x}(y)=\lim_{n\to\infty}n\,\sigma_{\mathbf x}((y,y+1/n])
$$
exists and is finite at Lebesgue-almost every $y$ by differentiation of finite measures. Assigning zero where the limit is not finite gives a jointly measurable function, since the probabilities are integrals over the independent bits. By Fubini, for almost every $y$ the defining limit holds $\mathcal T_{l+1}$-almost everywhere. For each such $y$ it agrees there with $f_y$ by uniqueness in probability. Thus (10) forces
$$
y\,g_{\mathbf x}(y)=d/2
\tag{11}
$$
on a set of positive product measure in top data and $y\in[1/4,1/2]$.

This is impossible by a mixed difference argument. Since the top sequence is summable, on a positive-measure part of this set the total of the tail after some fixed $k\ge1$ labels is strictly less than $1/4$. Fix counts and the tail by Fubini, leaving positive Lebesgue measure in $(y,x_1,\ldots,x_k)$, since conditionally the first $k$ locations have independent densities in their shells. Let $g_0$ be the corresponding derivative for the tail subsum law. By the finite mixture over the prefix bits, for almost every such tuple
$$
g_{\mathbf x}(y)=2^{-k}\sum_{\varnothing\ne I\subseteq\{1,\ldots,k\}}
 g_0\left(y-\sum_{i\in I}x_i\right).
$$
The omitted empty term is zero since the tail is below $y$, and the exceptional derivative sets are null by translation and Fubini.

Let $E$ be a positive finite Lebesgue measure set where this formula holds and equals $d/(2y)$. For each $i$ use the vector $v_i$ which adds one to the $y$-coordinate and one to $x_i$, leaving the others unchanged. For every sufficiently small $h>0$ there is a tuple whose translates by all $h\sum_{i\in I}v_i$, including the empty sum, lie in $E$: the intersection of the finitely many translated sets has measure tending to $|E|$ by continuity of translations in $L^1$. The product of the $k$ forward differences in directions $hv_i$ annihilates every summand since it is constant along at least one of those directions. On $d/(2y)$ it gives the ordinary $k$th forward difference of the reciprocal, times $d/2$, nonzero by the fixed strict sign of its $k$th derivative on the positive half-line. This contradicts (11), proving the assertion.

In particular, with $\|\cdot\|$ distance to the nearest integer,
$$
\sup_z\int_{\|\log_{(2)}f-z\|\le\epsilon} f^a\,d\mathcal T_\infty
\longrightarrow0\qquad(\epsilon\downarrow0)
\tag{12}
$$
on $\{f>0\}$ by compactness and absence of atoms.

## 4. Truncation and concentration

Write $n_r=\log_{(2)}r$. We first restrict (3) to $\mathcal L_M$ in place of $\mathcal L_\infty$, with $M=\lfloor(1-\epsilon)n_r\rfloor$ for any fixed $0<\epsilon<1/2$. The discarded contribution is
$$
O_w(\epsilon r^{-a} n_r)+o_{\epsilon,w}(r^{-a}n_r)
\tag{13}
$$
uniformly in $v$. In fact for any $x>0$
$$
\sum_{s\in\mathbb Z} b^s\min(1,2^s x)\ll x^a
\tag{14}
$$
by splitting at $2^s x=1$. By (6), $\mathbb E Y_\lambda=\lambda w$ and $\operatorname{Var} Y_\lambda=\lambda V_2^*$. Also $\Pr(Y_\lambda>0)\le\min(1,\lambda L_1)$. For the part above $M'=\lceil(1+\epsilon)n_r\rceil$, use this latter bound and (14), giving a contribution at most
$$
\ll_w \sum_{m>M'}(m+1)2^{-am}=o_{\epsilon,w}(r^{-a} n_r)
$$
by (2) and (5). For the intermediate measure $\mathcal L_{M'}-\mathcal L_M$ instead use Markov's inequality $\Pr(Y_\lambda\ge r)\le\min(1,\lambda w/r)$ and (14). This contributes at most a constant times $r^{-a}\int W R^a\,d(\mathcal L_{M'}-\mathcal L_M)$ by (2), proving (13) by (4).

On the retained part replace $\Pr(Y_\lambda\ge r)$ by $1_{\{\lambda w\ge r\}}$, for $\lambda=2^s R f/c$. We claim that the cost is $o_{\epsilon,w}(r^{-a}n_r)$. Put $z=\lambda w/r$ and fix $0<\rho<1/2$. For $|z-1|>\rho$, Chebyshev and Markov bound the absolute error by
$$
\ll_{\rho,w}\min(1,z)\min(1,V_2^*/r).
$$
Indeed the Chebyshev bound is $z V_2^*/(wr(z-1)^2)$, and $z/(z-1)^2\ll_\rho\min(1,z)$ in this range. By (14) and (2) the total error away from the boundary is
$$
\ll_{\rho,w} r^{-a}\int W R^a \min(1,V_2^*/r)\,d\mathcal L_M
\ll_{\rho,w} r^{-a}(1+M)(2^M/r)^a.
$$
For the last inequality use $\min(1,x)\le x^a$, Hölder with weight $W$, and (7)–(8).

For $|z-1|\le\rho$ the error is at most one and only a bounded number of $s$ enter. Their total weight is $\ll_w (R f/r)^a$, and they require
$\|\log_{(2)} f+\log_{(2)}(Rw/(cr))\|\ll\rho$.
By (12), integration in the top variables first gives $o_{\rho\downarrow0}(1)$ after factoring out $(R/r)^a$, uniformly in the bottom data, $r$ and $v$. Equation (4) then bounds the error by $o_{\rho\downarrow0}(1)\,O_w((1+M)r^{-a})$. Take $r\to\infty$ first, then $\rho\downarrow0$, proving the replacement.

## 5. Summation and the profile

Define the bounded one-periodic function
$$
S(x)=\sum_{s+x\ge0,\ s\in\mathbb Z}2^{-a(s+x)}
    =\frac{2^{-a\{x\}}}{1-2^{-a}},
$$
where $\{x\}$ denotes fractional part. On making the replacement in §4, the sum in (3) becomes exactly
$$
\left(\frac{R f w}{cr}\right)^a
 S\left(\log_{(2)}(Rfw)-v-\log_{(2)}r\right),
$$
interpreted as zero if $f=0$. Put
$$
\Psi(x)=\int f^a S(x+\log_{(2)} f)\,d\mathcal T_\infty
$$
with the same convention. This is continuous by (12), and bounded above and away from zero by (2). Define
$$
\boxed{\displaystyle
 Q_w(t)=2 C_0 w^a\,
 \mathbb E_*\!\left[ W R^a\,\Psi\big(\log_{(2)}(Rw)-t\big)\right].
}
\tag{15}
$$
It is continuous, one-periodic and strictly positive. Equation (4) for the test functions $\varphi(x)=\Psi(x+\log_{(2)}w-t)$ holds uniformly in $t$ by compactness in the uniform norm and the mass bound (4) for the constant test. Substituting in the retained part of (3) gives
$$
r^{-a} n_r\big[(1-\epsilon)Q_w(v+\log_{(2)}r)+o_{\epsilon,w}(1)\big].
$$
Finally use (13) and let $\epsilon\downarrow0$. This proves (1).
