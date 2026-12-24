# Rigidity from a small mean shift between two multiplicative functions

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r533.md). This is not peer review or formal verification.



## 1. Statement and scope

Let $\mathbb N=\{1,2,\dots\}$. Multiplicative means multiplicative on coprime inputs, with value $1$ at $1$. The functions may vanish, be unbounded, and have arbitrary values at higher prime powers.

**Theorem.** Suppose $k\in\mathbb N$ and $f,g:\mathbb N\to\mathbb C$ are multiplicative, with
$$
 \liminf_{x\to\infty}\frac1x\sum_{n\le x}|f(n)|>0,\qquad
 \sum_{n\le x}|g(n+k)-f(n)|=o(x).                                    \tag{1}
$$
There is $s\in\mathbb C$, $0\le\Re s<1$, such that
$$
 \frac{g(n+k)}{(n+k)^s}=\frac{f(n)}{n^s}\qquad(n\ge1).                 \tag{2}
$$
Powers of positive numbers use real logarithms. In particular the two normalized functions in (2) are multiplicative.

This answers [Hao–Kátai–Phong (2014), *Research problems in number theory*, Conjecture 4.1, pp.270–271](https://ac.inf.elte.hu/Vol_043_2014/doi/267_43.pdf#page=5). The question asks for the implication, not a new classification of the exact equation (2); that paper credits earlier work [28]–[30] for the latter. The stronger **pointwise hypothesis** $g(n+k)-f(n)\to0$ was treated by Kátai and Phong (2000); see [Phong (2011), p.46](https://ac.inf.elte.hu/Vol_034_2011/doi/045_34.pdf#page=2).

For $f=g$ and $k=1$, [Klurman (2017), preprint Theorem 1.8](https://arxiv.org/pdf/1603.08453#page=33) already proves the sharper single-function conclusion $f(n)=n^s$ unless the absolute mean tends to zero. The target here allows two different functions and any positive shift.

A close predecessor is [Phong (2008), *On some pairs of multiplicative functions with small increments*](https://ac.inf.elte.hu/Vol_028_2008/doi/097_28.pdf), dealing with $O(x)$ error and allowing both first absolute sums to be $O(x)$ as an unresolved alternative. That alternative includes the positive bounded-mean regime here. For the $O(x)$ problem one must allow $\Re s=1$ in the power branch (take $f(n)=g(n)=n$); see also [Indlekofer–Kátai–Phong (2016), Remark 2](https://ac.inf.elte.hu/Vol_045_2016/doi/261_45.pdf#page=3). We use ideas from Phong's support and progression arguments, but not the $O(x)$ dichotomy. In particular, two separately negligible sums need not stay negligible under multiplicative convolution. Section 2 treats this issue by a prime-power spike argument and a probability argument with independent valuations. Section 3 proves the needed support property directly. Section 4 extracts a common completely multiplicative factor by dilations. Sections 5–6 use Mangerel's exact-equality theorem and the unit-phase theorem stated by Kátai–Phong.

## 2. Nonnegligibility on coprime inputs

Call a sequence $u$ negligible if $\sum_{n\le x}|u(n)|=o(x)$. Write $u\simeq v$ if their difference is negligible. Fixed translations and restrictions to integer progressions of positive slope preserve negligibility; ignore finitely many initial indices throughout. A negligible sequence satisfies $u(n)=o(n)$. Both first absolute sums in (1) are $\gg x$ for large $x$, by the triangle inequality. We can interchange $f,g$ and replace $k$ by $-k$ in this section. A prime $q$ is supported by a function if some $q^a$, $a\ge1$, has nonzero value.

We will show that **both functions support infinitely many primes**, and for every integer $D\ge1$ neither
$$
 f(n)\mathbf1_{(n,D)=1}\qquad\text{nor}\qquad g(n)\mathbf1_{(n,D)=1}    \tag{3}
$$
is negligible.

### 2.1. An obstruction from two independent valuations

We first give an auxiliary argument. Suppose both absolute sums are $O(x(1+\log x)^C)$ for some fixed $C\ge0$ and for every fixed prime $p$
$$
 \sup_{a\ge0}\frac{|f(p^a)|+|g(p^a)|}{p^a}<\infty.                    \tag{4}
$$
For $t>0$ put probability weights proportional to $|f(n)|/n^{1+t}$ and, separately, to $|g(m)|/m^{1+t}$ on positive integers. Write $N$ and $M$ for the respective random integers. The normalizers $Z_f(t),Z_g(t)$ are finite and $\gg1/t$ as $t\downarrow0$, by partial summation. The laws of $N+k$ and $M$ have total variation distance $o(1)$. Indeed (1) gives $\sum_{n\ge1}|g(n+k)-f(n)|/n^{1+t}=o(1/t)$, up to the convention on finitely many terms, and altering the denominator from $n$ to $n+k$ in the weight for $g$ costs $O(1)$ for $0<t\le1$ by $\sum |g(m)|/m^2<\infty$. The normalizers therefore differ by $o(1/t)$.

By the Euler product the valuations of $N$ are independent, with
$$
 \Pr(v_p(N)=a)=\frac{|f(p^a)|/p^{a(1+t)}}{Z_{f,p}(t)},\qquad
 Z_{f,p}(t)=\sum_{a\ge0}|f(p^a)|/p^{a(1+t)} .
$$
Similarly for $M$. Call $p$ divergent for $f$ when $Z_{f,p}(0)=\infty$. In that case $v_p(N)$ escapes to infinity in probability, and by (4) its largest atom tends to zero.

Suppose $p$ is divergent for $f$. Then every supported prime $q\ne p$ for $g$ must be divergent for $g$. Otherwise $v_q(M)$ has two fixed distinct values $0,a$ of probabilities bounded below. For sufficiently large fixed $L$, $M\equiv k\pmod{p^L}$ has probability tending to one, yet conditional on all valuations except at $q$ this congruence cannot hold for both values. Indeed writing $M=q^e r$ it would imply $p^L\mid k(q^a-1)$.

In fact **two such distinct $q_1,q_2$ are impossible**. Put
$$
 A(L)=\Pr(v_p(N)\ge L),\qquad B_i(L)=\Pr(v_{q_i}(M)\ge L).
$$
For every integer threshold $L=L(t)\to\infty$,
$$
 A(L)\le B_1(L)B_2(L)+o(1),\qquad B_i(L)\le A(L)+o(1).                \tag{5}
$$
To see the first bound, transfer $A(L)$ to $M\equiv k\bmod p^L$. Given all other valuations, at most one exponent $0\le e<L$ of $q_i$ can satisfy the congruence. Two would give $p^L\mid k(q_i^d-1)$ for $0<d<L$, impossible since $v_p(q_i^d-1)\le C_{p,q_i}+\log_2 d$ by the multiplicative order modulo $p$ and lifting the exponent (for $p=2$ separate odd and even $d$). Thus the probability of the congruence with either specified exponent below $L$ is $o(1)$ by independence and the vanishing largest atoms. The other event requires both exponents at least $L$, giving the product. Conversely transfer $B_i(L)$ to $N\equiv-k\bmod q_i^L$ and use the same argument for $v_p(N)$. Choose a median threshold of $v_p(N)$, so $L\to\infty$ and $A(L)=1/2+o(1)$. This contradicts (5).

### 2.2. Finite sets of supported primes

Suppose only a finite set $S$ of primes is supported by $f$. Then $f$ vanishes outside the $S$-smooth numbers. We use the standard $S$-unit theorem: a nontrivial fixed linear equation $a u+b v=1$ with nonzero rational coefficients has finitely many solutions in positive rational $S$-units; see [Evertse–Schlickewei–Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2). With two nonzero terms there is no vanishing proper subsum. If also $g$ supports finitely many primes, $f(n)g(n+k)\ne0$ is possible only finitely often by that theorem, contradicting (1).

Fix a supported prime $q$ for $g$ and $Q=q^a>1$ with $g(Q)\ne0$. Apart from finitely many $m$, at least one of $m-k,Qm-k$ is not $S$-smooth: the two numbers satisfy a fixed linear relation with nonzero constant $k(Q-1)$. Thus on $(m,q)=1$, at least one of $g(m)$ and $g(Qm)=g(Q)g(m)$ is, up to sign, an error term from (1), except for finitely many $m$. It follows that $g(m)\mathbf1_{q\nmid m}$ is negligible. Also $g(q^b)=o(q^b)$, since $q^b-k$ is $S$-smooth only finitely often by the same theorem with $q$ adjoined. Consequently
$$
 \sum_{m\le x}|g(m)|
 \le \sum_{q^b\le x}|g(q^b)|\sum_{\substack{r\le x/q^b\\q\nmid r}} |g(r)|
 \ll x(1+\log x),
$$
including $b=0$. For every prime power $P$, $|g(P)|/P\to0$ as $P\to\infty$, by the coprime assertion and the case $P=q^b$. Hence $g(m)=o(m)$ by multiplicativity: the finitely many prime powers with ratio above one cost a fixed factor, and the largest exact prime power tends to infinity. The same pointwise bound and the same summatory upper bound follow for $f$ by (1). Thus §2.1 applies. The finite Euler product for $f$ and $Z_f(t)\to\infty$ force a divergent prime, impossible since $g$ supports infinitely many primes. This excludes the finite case on either side.

### 2.3. Spikes and convolution

Both functions now support infinitely many primes. If for some $q$ the ratios $|f(q^e)|/q^e$ are unbounded, then for **every** $D$ the ratios $|g(m)|/m$ are unbounded on $(m,D)=1$. Indeed fix more than $\omega(D)$ distinct integers $a_i$ coprime to $q$ with $f(a_i)\ne0$, where $\omega$ counts distinct prime divisors. Along a sequence of spikes the values $|g(a_i q^e+k)|/(a_i q^e+k)$ all tend to infinity by (1). For each $p\mid D$ at most one of $a_i q^e+k$ can be divisible by $p^L$ for sufficiently large fixed $L$: two would give $p^L\mid k(a_i-a_j)$. Choose an index avoiding all these high powers, and strip off its exact powers of primes dividing $D$. The stripped factors range over a fixed finite set, so the remaining coprime ratio is still unbounded.

This property for $g$ also gives it for $f$. Given $D$, choose more than $\omega(D)$ distinct $b_i$ with $g(b_i)\ne0$ and take $g$-spikes at $m$ coprime to $\prod b_i$. Apply the identical argument to $b_i m-k$. The reasoning is symmetric if the initial spike was for $g$. Unbounded ratios on the coprime inputs imply (3) is not negligible.

We may therefore assume (4). If the first sequence of (3) is negligible, split $n=d r$ where $d$ is composed of primes dividing $D$ and $(r,D)=1$. Then
$$
 \sum_{n\le x}|f(n)|
 \ll x\sum_{d\le x,\ p\mid d\Rightarrow p\mid D}\frac{|f(d)|}{d}
 \ll_D x(1+\log x)^{\omega(D)}
$$
by (4); the upper bound transfers to $g$. Under the probability law of §2.1, partial summation now gives $\Pr((N,D)=1)=o(1)$. This probability is $\prod_{p\mid D} Z_{f,p}(t)^{-1}$, so a divergent prime is necessary, again impossible. The other case is symmetric. This proves (3).

### 2.4. Progressions through one

For every $a\ge1$, $f(1+an)$ is not negligible. Otherwise, in each reduced class $r\bmod a$ choose, if possible, $\varphi(a)-1$ pairwise coprime numbers greater than one with nonzero $f$ in the class. Their product $d_r$ has $r d_r\equiv1\bmod a$. The sum of $|f(n)|$ for $n\le x$ in that class with $(n,d_r)=1$ is $o(x)$ by multiplying by $d_r$. If the choice is impossible take a maximal such family: its product meets every supported input in the class in a common prime, so on the remaining coprime inputs the sum vanishes (an isolated $1$ would be immaterial). Thus (3) fails for $D=a\prod_r d_r$, a contradiction. The empty product handles $\varphi(a)=1$. The proof for $g$ is identical.

## 3. Supports

For any fixed $N\ge1$, take $L$ divisible by $N^2(N+k)^2$. Evaluating at $N+Lt$ and using coprimality gives, as sequences in $t$,
$$
 f(N)f(1+Lt/N)\simeq g(N+k)g(1+Lt/(N+k)).                            \tag{6}
$$
By §2.4 the coefficients vanish together. Thus with $A=\{n:f(n)\ne0\}$, $B=\{m:g(m)\ne0\}$,
$$
 n\in A\quad\Longleftrightarrow\quad n+k\in B.                         \tag{7}
$$
Both sets contain 1, are closed under coprime products, and contain every unitary divisor of each member (a divisor coprime to the complementary factor). We prove directly the support consequence used by Phong (2008), Lemma 5:
$$
 (n,k)=1\quad\Longrightarrow\quad n\in A\cap B.                         \tag{8}
$$

Say a sequence tends profinitely to $b\in\mathbb Z$ if it is eventually $b$ modulo each fixed positive integer. Both $A,B$ contain sequences growing to infinity and tending profinitely to 1: for each modulus take $\varphi(m)$ distinct supported prime powers greater than $m$ in a common unit residue modulo $m$ and multiply, using §2; take moduli tending through factorials.

For $k>1$ let $b_i\in B$ be such a sequence. Then $b_i-k\in A$ tends profinitely to $1-k$. Write $b_i-k=(k-1)t_i$. For large $i$, $t_i$ is integral and coprime to $k-1$, since it tends profinitely to $-1$. Thus $t_i\in A$. For any $a\in A$ we have $at_i\in A$ eventually, and $at_i+k\in B$ tends profinitely to $k-a$. If $a\ne k$, stripping the fixed exact divisor $|a-k|$ shows $|a-k|\in B$: indeed the quotient tends to $1$ or $-1$ profinitely, hence is eventually coprime to that divisor. Taking $a>k$ gives also a growing sequence in $B$ tending profinitely to $-1$. Multiplying the latter by each $b\in B$, subtracting $k$ and arguing likewise gives $b+k\in A$. Therefore $n\in A\iff n+2k\in A$, and likewise for $B$; also $b\in B\iff b+k\in A$.

A periodic set of period $2k$ with these multiplicativity properties contains all units modulo $2k$: if $(n,2k)=1$, choose $r$ with $nr\equiv1\bmod 2k$ and $(r,n)=1$ by CRT, and use $nr$ in the set. For $k$ odd and $n$ even coprime to $k$, $n+k$ is such a unit; use (7) and its reverse-shift version. This proves (8) when $k>1$.

For $k=1$, the growing $B$-sequence tending profinitely to 1 shows $A$ contains arbitrarily high powers of every prime, by subtracting 1 and taking exact prime powers. If $2^a\in A$, $a\ge2$, there exist infinitely many odd $w_i\in A$ with $2^a w_i+1$ pairwise coprime: at each step let $w_i$ be a product of supported powers of all primes dividing the preceding numbers. Choose two $w_i,w_j$ equal modulo 4. The product $(2^a w_i+1)(2^a w_j+1)$ belongs to $B$, and on subtracting 1 has exact 2-adic valuation $a+1$ (the factor $w_i+w_j+2^a w_i w_j$ is $2\bmod 4$ when $a\ge2$). Thus starting at any supported $a\ge2$ we get all higher powers. Taking a large odd $a$ not divisible by 3 gives $3\Vert 2^a+1$; hence $3\in B$ and $2\in A$.

To fill in any missing low powers of two, take any $a\ge2$ large enough that $2^a\in A$ and $a\equiv 2\bmod 20$. Then $5\Vert 2^a+1$, giving $5\in B$ and $4\in A$. The preceding induction now gives all powers of two. Also $17\in B$, and $2\in B$ by (7). Thus $34\in B$, $33\in A$, and $3\in A$. If $n$ is the smallest positive integer missing from $A$, it is a prime power. Every $m\le n$ belongs to $B$, so $n+1$ is a prime power too. Since $n>3$ is odd, $n=2^b-1$ for $b\ge3$. Even $b$ is impossible by the coprime factorization $(2^{b/2}-1)(2^{b/2}+1)$. For odd $b$, $2n+1=2^{b+1}-1$ has such a coprime factorization with both factors at most $n$. Hence $2n+1\in B$ and $2n\in A$, a contradiction. This proves (8).

## 4. A common completely multiplicative factor

For $N\in A$ set
$$
 r_N=\frac N{N+k},\qquad \lambda_N=\frac{f(N)}{g(N+k)}.
$$
For every sufficiently divisible positive integer $a$ (i.e. every multiple of some fixed integer depending on $N$), (6) says
$$
 g(1+a r_N t)\simeq\lambda_N f(1+a t).
$$
For $N,M\in A$ it follows, by applying the second relation at $a r_N/r_M$, that
$$
 f(1+a(r_N/r_M)t)\simeq (\lambda_N/\lambda_M) f(1+a t).                 \tag{9}
$$
These relations compose: for a finite word of ratios, make $a$ sufficiently divisible that every intermediate rational multiple is an integer meeting its required divisibilities. Inverses are available by switching $M,N$. If the product of the ratios is 1, the product of the scalars is 1 by §2.4. This defines a group character on the subgroup generated by the $r_N/r_M$ in $\mathbb Q_{>0}^{\times}$.

Extend it to a homomorphism $h:\mathbb Q_{>0}^{\times}\to\mathbb C^\times$. Indeed adjoin the rationals one at a time: if the new generator has a least positive power in the old subgroup take a corresponding complex root, otherwise assign value 1. There is a fixed $c\ne0$ with $\lambda_N=c h(r_N)$ for all $N\in A$. Set
$$
 U=f/h,\qquad V=g/h.
$$
The exact support agreement (7) now gives
$$
 U(n)=c V(n+k)\quad(n\ge1).                                            \tag{10}
$$
This is not yet the desired conclusion, since $h$ is an arbitrary completely multiplicative factor and $c$ need not have been normalized to 1.

## 5. Controlling the residual factors and the growth of $h$

On $(n,k)=1$, both $|U(n)|$ and $|V(n)|$ are bounded above and bounded away from zero. Here are the details. The nonzero equality in (10) holds on a set of positive logarithmic density by (8). Apply [Mangerel (2024), *On Equal Consecutive Values of Multiplicative Functions*, Theorem 1.1](https://arxiv.org/pdf/2306.09929#page=3) to $U(n+1)=cV(n+k+1)$ and with the roles interchanged. The forms are primitive, with nonzero determinant. Thus the primes with $|U(p)|\ne1$ or $|V(p)|\ne1$ have convergent reciprocal sum.

For each $p\nmid k$ the ratio
$$
 |U(p^{v_p(n)})|/|V(p^{v_p(n+k)})|
$$
is constant over the possible pairs of finite valuations. Indeed, to compare two patterns at $p$, first fix identical patterns at the other primes up to $L>p$ by CRT, requiring $(n,k)=1$. Realize each resulting progression while avoiding divisibility of either argument by any of the exceptional primes above $L$ or by any prime square above $L$. This is possible: relative to a fixed progression, each such prime or square has its usual divisibility density, and the summed relative upper cost is at most twice the corresponding reciprocal tails. To justify the infinite union, first sum up to a fixed larger cutoff; above it the unconditional upper density is bounded by the reciprocal tails by counting multiples through $x+k$, and divide by the fixed progression density before letting that cutoff grow. Choose $L$ large so that the relative cost is below 1. Now use (10) in absolute values. For $p>2$ the pattern $(0,0)$ gives ratio 1, so the patterns $(e,0),(0,e)$ give $|U(p^e)|=|V(p^e)|=1$. For $p=2\nmid k$ the latter two patterns suffice to show each modulus is a fixed positive constant over $e\ge1$. This proves the bounds.

Consequently (1), (3) and (10) give
$$
 \sum_{\substack{n\le x\\(n,k)=1}} |h(n+k)-c h(n)|=o(x),\qquad
 H(x):=\sum_{\substack{n\le x\\(n,k)=1}}|h(n)|\ne o(x).                 \tag{11}
$$
Here $\ne o(x)$ means that the sum is not negligible. For fixed $m$ coprime to $k$, telescope the first relation in (11) for $m$ successive steps, and then restrict $n$ to multiples $m r$ with $(r,k)=1$. By complete multiplicativity,
$$
 \sum_{\substack{r\le x\\(r,k)=1}} |h(r+k)-c^m h(r)|=o(x).
$$
Thus $c^{m-1}=1$ for all such $m$. Taking $m=k+1,2k-1$ gives $c=1$ when $k$ is odd, $c^2=1$ otherwise.

Put $a(n)=|h(n)|\mathbf1_{(n,k)=1}$. Then $a(n+k)\simeq a(n)$. Telescoping along each class gives $a(n)=o(n)$, and for each fixed $m$ coprime to $k$,
$$
 H(mx)=m|h(m)|H(x)+o(x).                                                \tag{12}
$$
Indeed the $m$ progressions $mn+jk$ for $0\le j<m$ cover all residues modulo $m$, and $a(mn+jk)\simeq a(mn)$; the finitely many endpoint terms cost $o(x)$.

Since $H$ is nondecreasing and $H(x)/x$ is bounded below by a positive constant on a subsequence, (12) shows $m|h(m)|$ is nondecreasing on the integers coprime to $k$. It is completely multiplicative there. Comparing arbitrary powers of any two such integers $>1$ gives
$$
 |h(m)|=m^\sigma\qquad ((m,k)=1)
$$
for one real $\sigma$. Indeed the log of the monotone multiplicative function divided by the log of its argument must agree on these two integers, by approximating the ratio of logs by rationals from both sides. Now (11) rules out $\sigma<0$, and $a(n)=o(n)$ rules out $\sigma\ge1$.

## 6. Identifying the phase and recovering all inputs

Set $R=k$ for odd $k$, $R=2k$ for even $k$. Then $(n,R)=1\iff(n,k)=1$, and by (11) the sequence $h(n)\mathbf1_{(n,k)=1}$ is invariant under the shift $R$ modulo negligible sequences. So is
$$
 w(n)=h(n)n^{-\sigma}\mathbf1_{(n,k)=1} :
$$
the extra error for varying the real power is $O_{R,\sigma}(1/n)$. This $w$ is completely multiplicative and unimodular on the units modulo $R$, zero elsewhere. By partial summation $\sum_{n\le x}|w(n+R)-w(n)|/n=o(\log x)$. Thus Klurman’s unit-phase theorem, as stated in [Kátai–Phong (2017), *Multiplicative functions with small increments*, Theorem B](https://ac.inf.elte.hu/Vol_046_2017/doi/105_46.pdf#page=3) gives
$$
 h(n)=n^s\chi_R(n)\qquad ((n,k)=1)
$$
for some $s=\sigma+i\tau$ and a Dirichlet character modulo $R$.

Finally fix $N\in A$ and take $L$ a multiple of $RN^2(N+k)^2$. For $n=N+Lt$ the cofactors $n/N$ and $(n+k)/(N+k)$ are $1\bmod R$ and coprime to the respective fixed factors. In particular $|V(n+k)|$ is bounded below by a positive constant depending on $N$, by §5. On this progression the absolute error in (1) equals
$$
 |V(n+k)|\left|
   h(N+k)\left(\frac{n+k}{N+k}\right)^s
   - c h(N)\left(\frac nN\right)^s\right|.
$$
Unless $h(N+k)/(N+k)^s=c h(N)/N^s$, this is $\gg_N n^\sigma$ for all large $n$ in the progression, contradicting (1). Using (10) proves (2) at $N$. Off $A$ both sides vanish by (7), completing the proof.
