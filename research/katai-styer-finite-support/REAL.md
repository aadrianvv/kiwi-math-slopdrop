# Asymptotically cancelling sums of real additive functions

Research draft. Proposed proof, pending independent review.

## 1. Scope

An additive function here is additive on coprime products. Write $h(n)\to0$ in logarithmic probability if
$$
 \frac1{\log X}\sum_{n\le X}\frac{\min(1,|h(n)|)}n\longrightarrow0 .
$$

**Theorem.** Let $k\ge1$, let $F_0,\ldots,F_{k-1}:\mathbb N\to\mathbb R$ be additive, and suppose
$$
 \sum_{j=0}^{k-1}F_j(n+j)\longrightarrow b
 \qquad\text{in logarithmic probability},                              \tag{1}
$$
where $b\in\mathbb R$. Then
$$
 F_j(n)=c_j\log n+V_j(n),\qquad \sum_jc_j=0,\qquad
 \sum_{j=0}^{k-1}V_j(n+j)=b\quad(n\ge1).                               \tag{2}
$$
The additive $V_j$ vanish on every power of every prime $p>k$; for $p\le k$ their values on $p^e$ are constant once $p^e>k$. Conversely (2) gives even ordinary convergence.

This answers the **real-valued** [Hao–Kátai–Phong, *Research problems in number theory* (2014), Conjecture 3.2, pp. 269–270](https://ac.inf.elte.hu/Vol_043_2014/doi/267_43.pdf#page=3), which asks for $b=0$ under ordinary convergence, after reindexing $n$. They credit Elliott (1980) and Kátai (1984) for the proportional special case. See also [Kátai (1978), Theorems 1–2](https://publi.math.unideb.hu/paper/3471/download/#page=1) for a pair and for differences of a single function under a logarithmic absolute-moment liminf condition. We do not deduce an absolute-moment bound from convergence in probability, or assume proportionality. Convergence **modulo one** in Conjecture 5.2 is a different hypothesis; the proof here uses arbitrary real frequencies and rescalings.

Our reduction uses the correlation theorem of Tao–Teräväinen and the integer cube from the [finite-support argument, §5](PROOF.md), repeated below. The single-function argument uses Matomäki–Radziwiłł's multiplicative short-interval theorem and Ruzsa's variance bound. Compare [Q. Gu, *Almost everywhere monotone additive functions and Erdős Problem 1122*, §§4–6](https://hexagonmath.org/pdf/2612.00417v1#page=5) for a related small truncated-distance normalization and clipping in the distinct problem of monotonicity. We use neither monotonicity nor a total-variation estimate: local polynomial phases have a uniform gap unless constant, and point concentration controls the exceptional primes by a cofactor argument.

## 2. Isolating a single function

Put $s=k-1$, $Q=k!\prod_{p\le 2^s}p$, $\Delta_Q F(n)=F(n+Q)-F(n)$. We claim
$$
 \Delta_Q^k F_j(n)\longrightarrow0
 \qquad\text{in logarithmic probability}.                              \tag{3}
$$

Fix $t\in\mathbb R$, $g_j(n)=\exp(itF_j(n))$. From any sequence of growing cutoffs take a subsequence on which the logarithmic correlations
$$
 C(d)=\lim\frac1{\log X}\sum_{n\le X}\frac1n\prod_{\ell=0}^{k-1}g_\ell(n+\ell d)
$$
exist for all positive integers $d$. We have $C(1)=\exp(itb)$. By [Tao–Teräväinen, Theorem 1.2(i)–(iii)](https://arxiv.org/pdf/1708.02610#page=6), for each $\epsilon>0$ there is an integer $M$ such that
$$
 |C(d)|\ge1-2\epsilon\quad ((d,M)=1).
$$
Indeed a generalized limit along this subsequence agrees with the ordinary limits here. Since the correlations are not identically zero, one has a uniform periodic $\epsilon$-approximant whose value at $d$ equals its value at 1 times a Dirichlet character at $d$ whenever $d$ is coprime to both periods. Take their product for $M$.

Fix $j$. For $i\ne j$ let $q_i=Q/(j-i)$, and take $d$ large with
$$
 d_E=d+\sum_{i\in E}q_i>0,\qquad (d_E,M)=1
 \quad\text{for all }E\subseteq\{0,\ldots,k-1\}\setminus\{j\}.
$$
Indeed each prime $\le 2^s$ divides every $q_i$; at larger primes at most $2^s$ residues are forbidden. Apply CRT. Each
$$
 \prod_\ell g_\ell\left(n-\sum_{i\in E} i q_i+\ell d_E\right)
$$
has limiting logarithmic $L^2$ distance at most $2\sqrt{\epsilon}$ from a unit constant, since fixed translates preserve logarithmic limits (ignore finitely many initial arguments). Multiply with exponents $(-1)^{s-|E|}$. Toggling $\ell\ne j$ cancels its factor. For $\ell=j$ the argument is $n+jd+Q|E|$. Thus $\exp(it\Delta_Q^s F_j(n+jd))$ has upper limiting distance at most $2^{s+1}\sqrt\epsilon$ from a unit constant. Compare with its translate by $Q$ and remove the fixed translate $jd$. This bounds the upper limiting logarithmic $L^2$ distance of $\exp(it\Delta_Q^k F_j(n))$ from 1 by $2^{s+2}\sqrt\epsilon$. Let $\epsilon\to0$ and recall the initial sequence was arbitrary. Integrate over $0\le t\le1$ by dominated convergence: $1-\sin x/x$ is bounded below away from zero for $|x|\ge\delta$ for each $\delta>0$. This proves (3).

## 3. A first crossing in truncated variance

We prove for any real additive $F$ satisfying (3), for fixed $k,Q\ge1$, that there is $c\in\mathbb R$ with
$$
 \sum_p\frac{w(F(p)-c\log p)}p<\infty,\qquad w(x)=\min(1,x^2).           \tag{4}
$$

Suppose not. Take $u>0$ tending to zero. For fixed $u$,
$$
 B_u(X)=\min_{\beta\in\mathbb R}
 \left\{\beta^2+\sum_{p\le X}\frac{w(uF(p)-\beta\log p)}p\right\}
$$
increases to infinity: otherwise a subsequential limit of bounded minimizers works in every finite prime sum and, after division by $u$, gives (4). Fix a sufficiently small constant $0<\eta<1$ depending only on $k,Q$. Stop at the first prime $X$ for which $B_u(X)\ge\eta$. Then $X\to\infty$ (test $\beta=0$ at fixed cutoffs), and $B_u(X)\le\eta+1/X$. A minimizer $\beta$ tends to zero: every limit point $\beta_0$ satisfies $\sum_p w(\beta_0\log p)/p\le\eta$, forcing $\beta_0=0$.

Write
$$
 A(n)=uF(n)-\beta\log n,\qquad a_p=A(p).
$$
Thus $A(n)\to0$ for each fixed $n$, and
$$
 \sum_{p\le X} w(a_p)/p\le\eta+o(1).                                  \tag{5}
$$
We use ordinary uniform sampling on $1\le n\le T$. Uniformly for $1\le T\le X$,
$$
 A(n)=\sum_{p\mid n}a_p+o_{\Pr}(1).                                  \tag{6}
$$
Indeed discard all exact powers $p^e\Vert n$ with $e\ge2,\ p^e>L$, at cost at most $\sum_{e\ge2,p^e>L}1/p^e$, tending to zero. The finitely many remaining discrepancies tend to zero. Similarly for each fixed integer $d\ge1$, $A(dn)-A(n)\to0$ in probability, by first bounding the valuations of primes dividing $d$.

For later use, if $B(n)=\sum_{p\mid n}b_p$, $|b_p|\le K$, $\mu(T)=\sum_{p\le T}b_p/p$ and $S=\sum_{p\le T}b_p^2/p$, then
$$
 \mathbb E_{n\le T}|B(n)-\mu(T)|^2\ll S,\qquad
 \mathbb E_{n\le T}|B(n)-\mu(T)|^4\ll K^4+S^2 .                        \tag{7}
$$
For primes $\le T^{1/8}$ expand the centered moments. Independent Bernoulli indicators with means $1/p$ give at most $S$ and $O(K^2S+S^2)$ respectively. Each indicator monomial differs from its independent expectation by at most $1/\lfloor T\rfloor$, using the product of the distinct primes. Thus the errors are $O((\sum_{p\le T^{1/8}}|b_p|)^j/T)$ for $j=2,4$, sufficient by Cauchy–Schwarz for $j=2$ and the uniform bound for $j=4$. At most eight larger primes divide $n$, and their reciprocal sum up to $T$ is bounded by Mertens, so the same estimates follow by Cauchy–Schwarz and the bound $|b_p|\le K$.

With $D(T)=\sum_{p\le T,\,|a_p|\le1}a_p/p$, (5)–(7) and the union bound for primes with $|a_p|>1$ imply, uniformly for $T\le X$,
$$
 \mathbb E_{n\le T} w(A(n)-D(T))\ll\eta+o(1).                           \tag{8}
$$

Choose a power of two $Y\in[X^\rho,X]$, $\rho=\exp(-\eta/10)$, with
$$
 \mathbb E_{n\le Y}\min(1,|\Delta_Q^k F(n)|)=o(1).
$$
Indeed the sum of these averages over all powers of two up to $X$ is $o(\log X)$ by (3) and geometric summation, and there are $\gg_\eta\log X$ eligible powers. In particular $\Delta_Q^k A(n)\to0$ in probability on $n\le Y$; the log term has bounded fixed differences. For $Z=\lfloor Y/Q\rfloor$,
$$
 B_u(Z)\ \ge\ B_u(X)-\sum_{Z<p\le X}1/p\ \ge\ 9\eta/10-o(1).            \tag{9}
$$

## 4. Polynomial phases force point concentration

We show there exist real $z=z_u$ with
$$
 A(n)-z\longrightarrow0\qquad\text{in probability on }1\le n\le Z.    \tag{10}
$$

Fix $0\le t\le1$. Set $g(n)=\exp(itA(n))$. On each dyadic block $T<n\le2T\le X$ with $T\to\infty$, (8) gives
$$
 |m_T|\ge1-C\eta-o(1),\qquad m_T=\mathbb E_{T<n\le2T}g(n),               \tag{11}
$$
with an absolute $C$, by taking the real part after rotation by $-t D(2T)$. We use
$$
 \lim_{H\to\infty}\limsup_{u\to0}
 \mathbb E_{T<n\le2T}
 \left|\frac1H\sum_{h=1}^H g(n+h)-m_T\right|^2=0.                       \tag{12}
$$
Here and below $T$ may depend on $u$; integer endpoints can be rounded.

To justify (12) for the *varying* functions $g$, use [Matomäki–Radziwiłł, *Multiplicative functions in short intervals II*, Theorem 1.7](https://arxiv.org/pdf/2007.04290#page=7), uniform in 1-bounded multiplicative functions. Their phase parameter $v=t_{g,T}$ minimizes $\sum_{p\le T}(1-\Re(g(p)p^{-iv}))/p$ for $|v|\le T$. Testing zero and using (5) and the triangle inequality shows $\sum_{p\le T}(1-\Re p^{iv})/p\ll1$. Hence $|v|\ll1/\log T$. Indeed the Euler product at $\sigma=1+1/\log T$ gives $|\zeta(\sigma+iv)|\gg\log T$ (higher powers and $\sum_{p>T}p^{-\sigma}$ cost $O(1)$). The Vinogradov–Korobov bound $\ll(\log(2+|v|))^{2/3}$ for $|v|\ge3$ excludes this range; use the pole at 1 on the bounded range. For instance extend [Ford, Theorem 1](https://www.ford126.web.illinois.edu/wwwpapers/zetabd.pdf#page=1) from real part one into $1\le\Re s\le2$ by the maximum principle on $(s-1)\zeta(s)\exp((s-1-iv)^2)$. Thus the two twists in Theorem 1.7 cancel up to $o(1)$ uniformly on $[T,3T]$. For any fixed sufficiently small tolerance $\delta>0$, its exceptional fraction tends to zero as first $T\to\infty$ and then $H\to\infty$, and its error off that set has upper limit at most $\delta$. Boundedness and then $\delta\to0$ prove (12).

Take $T=Y/2^\ell$ for any fixed $\ell\ge1$. Pass to a subsequential weak limit of the unit sequences $(g(n+h))_{h\in\mathbb Z}$ with $T<n\le2T$, and a limit $m$ of $m_T$. Finitely many nonpositive arguments may be assigned arbitrary unit values. Almost surely the limiting sequence $w_h$ satisfies the multiplicative $k$th difference equation at step $Q$ for all $h$ (the alternating binomial product equals 1), by the choice of $Y$ and fixed translates. Thus on each residue class modulo $Q$ it is an exponential of a real polynomial of degree $\le k-1$: in $\mathbb R/\mathbb Z$ use Newton's binomial formula for a sequence with vanishing $k$th differences, then lift the coefficients. By Weyl's theorem or periodicity each such phase has a Cesàro mean. By (12) the mean of the entire sequence is $m$ almost surely, since the finite $H$ averages converge to $m$ in $L^2$ as $H\to\infty$.

There is $\delta_k>0$ such that any of these polynomial phases with mean of modulus $>1-\delta_k$ is constant. For linear phases this follows by geometric summation. Induct on degree: if the mean has modulus $>1-\delta$, the mean square distance to some unit constant is $<2\delta$. The ratio of successive values therefore has mean square distance to one at most $8\delta$, so by induction is constant for sufficiently small $\delta$. This leaves a geometric progression. Since the full mean is the average of the $Q$ means, (11) with $QC\eta<\delta_k$ forces all the phases to be constant on their residue classes. Consequently on every such block $\mathbb E|g(n+Q)-g(n)|^2=o(1)$, by compactness and the arbitrary subsequence. Summing finitely many blocks and then letting their number grow gives the same conclusion over $n\le Y$.

Restrict to multiples of $Q$ (cost a fixed factor), and use $A(Qn)-A(n)\to0$ in probability to get
$$
 \mathbb E_{n\le Z}|g(n+1)-g(n)|^2=o(1).
$$
On the top half of $[1,Z]$ every fixed $H$ average is therefore close in mean square to $g(n)$ itself. Apply (12) with $T=\lfloor Z/2\rfloor$ to obtain $|m_T|\to1$. This holds for every $0\le t\le1$. For independent $n,n'$ sampled on this half, integration over $t$ as in §2 gives $A(n)-A(n')\to0$ in probability. Averaging the bounded truncated distance over $n'$ gives a center $z$ valid on the top half. The same $z$ works on each successive fixed dyadic block by mapping $n\mapsto 2^\ell n$ into the top half, using $A(2^\ell n)-A(n)\to0$ in probability. The remaining proportion can be made arbitrarily small, proving (10).

## 5. Inverting point concentration

We detail the tail issue because (5) does not bound the untruncated second moment. By (8) and (10), $|z-D(Z)|\le2$ for all sufficiently small $u$ if $\eta$ is small. For fixed $K\ge10$ put $\delta=\exp(-K^2/100)$. For every $p\le Z^{1-\delta}$, by (5), Cauchy–Schwarz and Mertens,
$$
 |D(Z)-D(Z/p)|
 \le \sqrt{(\eta+o(1))(\log(1/\delta)+o(1))}< K/5 .
$$
All the errors here are uniform at fixed $K$. If also $|a_p|>K$, then $p$ tends uniformly to infinity since $A(n)\to0$ at fixed $n$. Among $m\le Z/p$ at least half satisfy $p\nmid m$ and $|A(m)-D(Z/p)|\le1$, by (8) and sufficiently small $\eta$. For these $m$, $|A(pm)-z|>1$.

Let $J(n)$ count the distinct primes dividing $n$ with $|a_p|>K$. By (5) and the elementary count of multiples, $\mathbb E_{n\le Z}J^2\ll1$. Hence by Cauchy–Schwarz and (10),
$$
 \sum_{\substack{p\le Z^{1-\delta}\\|a_p|>K}}1/p
 \ll\mathbb E_{n\le Z} J(n)\,\mathbf1_{|A(n)-z|>1}=o(1).
$$
Adding the remaining primes by Mertens gives
$$
 \sum_{\substack{p\le Z\\|a_p|>K}}1/p\ll\delta+o(1).                  \tag{13}
$$

Use $B(n)=\sum_{p\mid n} b_p$ with $b_p=a_p\mathbf1_{|a_p|\le K}$. By (6), (10), (13), for every fixed $\epsilon>0$,
$$
 \Pr_{n\le Z}(|B(n)-z|>\epsilon)\ll\delta+o(1).
$$
The fourth moment about $z$ is $\ll K^4$ by (7), since $S\le K^2(\eta+o(1))$ and $|\mu(Z)-D(Z)|\le K(\eta+o(1))$. Cauchy–Schwarz and then $\epsilon\to0$ yield
$$
 \limsup_{u\to0}\operatorname{Var}_{n\le Z} B(n)\ll K^2\sqrt\delta .
$$

Apply Ruzsa's variance theorem in the real case, e.g. [Mangerel, Lemma 3.3](https://link.springer.com/article/10.1007/s11139-022-00623-y). Dropping prime powers of exponent at least two gives
$$
 \min_{\theta\in\mathbb R}
 \left(\theta^2+\sum_{p\le Z}\frac{(b_p-\theta\log p)^2}p\right)
 \ll\operatorname{Var}_{n\le Z} B(n)+o(1).
$$
Indeed the center in the cited lemma and the empirical mean are each within $O(K\pi(Z)/Z)$ of $\mu(Z)$, by summing a geometric series and by counting multiples respectively. Testing $\beta+\theta$ in $B_u(Z)$, we pay at most $2\beta^2+2\theta^2$ for the scalar term, at most the displayed prime sum for $|a_p|\le K$, and (13) for the other primes. Therefore
$$
 \limsup_{u\to0}B_u(Z)\ll K^2\sqrt\delta+\delta.
$$
The implied constants are independent of $K$. Letting $K\to\infty$ contradicts (9), proving (4).

## 6. From finite truncated variance to exact periodicity

Write $V=F-c\log$, with $c$ from (4). Then $\Delta_Q^k V\to0$ in logarithmic probability. For each prime let $V_p(x)=V(p^{v_p(x)})$ on nonzero $p$-adic integers (set $V_p(0)$ arbitrarily), and take independent Haar $Z_p$ on $\mathbb Z_p$. We claim
$$
 \sum_p \Delta_Q^k V_p(Z_p)=0\quad\text{almost surely}.                 \tag{14}
$$
For finitely many primes the joint limiting law of local differences on the integers under logarithmic sampling follows by CRT after cutting off large valuations. For the remaining primes $p>L$, discard the event that any of $n,n+Q,\ldots,n+kQ$ is divisible by $p^2$ or by a prime $p>L$ with $|V(p)|>1$. Its upper probability tends to zero by (4) and $\sum_p p^{-2}<\infty$, both for Haar sampling and for ordinary uniform sampling of $n\le T$ (count multiples up to $T+kQ$), hence for logarithmic sampling by partial summation. On the rest, the arithmetic tail differences use only $b_p=V(p)\mathbf1_{p>L,\,|V(p)|\le1}$ in the strongly additive sum of (7). Subtract the same center $\mu(T+kQ)$ at each shift; it cancels. The ordinary mean square of these truncated differences is bounded by $O_{k,Q}(\sum_{p>L}b_p^2/p)$ by (7), so the same tail control holds logarithmically. For Haar sampling the corresponding independent differences have mean zero and summable variances by (4), so their sum converges almost surely and in $L^2$. The discarded terms occur only finitely often almost surely. The finite-prime convergence and tail bounds prove (14).

Independence makes each summand constant almost surely: it equals the negative sum of the others. Thus for Haar-almost every $x$, $V_p(x+hQ)$ as a function of $h\ge0$ has constant $k$th differences, so is a real polynomial of degree at most $k$. It must be constant: a nonconstant polynomial escapes every bounded interval, while the marginal laws at all $h$ are the same probability measure (apply Fatou to the indicators of $|V_p(x+hQ)|>R$ and let $R\to\infty$). Hence $V_p(x+Q)=V_p(x)$ almost surely. Taking $v_p(x)=e>v_p(Q)$ shows $V(p^e)=V(p^{v_p(Q)})$ for every such $e$. This makes $V$ periodic of period $Q$.

Apply this result separately to each $F_j$. In (1) the logarithmic terms equal $(\sum c_j)\log n+o(1)$ and the periodic terms are bounded. Thus $\sum c_j=0$ and the periodic sum equals $b$ everywhere. Finally, by CRT, the contribution from each prime dividing $Q$ is constant in $n$: hold all other local valuations fixed up to the corresponding exponents in $Q$. If $p>k$ compare a pattern avoiding all $k$ roots modulo $p$ with one in which just $n+j$ has valuation $e\ge1$. This gives $V_j(p^e)=0$. If $p\le k$ and $p^e>k$, making $n+j$ have valuation $e$ fixes the other valuations at $v_p(i-j)$ independent of $e$. This gives the claimed stabilization and completes the proof.
