# Stability of the finite distinct-product extremum

*Research draft; not externally reviewed.*

This is a companion to [*The sharp finite density for equal products of distinct factors*](PROOF.md). It uses the notation, analytic inputs, and section numbers of that argument.

Put
$$
E_N=\{n\le N:\ \textstyle\sum_{p>N^{1/(1+\sqrt e)}}v_p(n)=1\}.
$$
The following asymptotic uniqueness statement holds. For every $\varepsilon>0$ there are $\delta>0$ and $N_0$ such that, if $N\ge N_0$ and $A\subseteq [1,N]\cap\mathbb N$ has the property
$$
S,T\subseteq A,\qquad \prod S=\prod T\quad\Longrightarrow\quad |S|\equiv |T|\pmod 2,
$$
then
$$
|A|\ge (\alpha-\delta)N\quad\Longrightarrow\quad |A\triangle E_N|\le\varepsilon N .
$$
Here $A\triangle E_N$ is symmetric difference. This includes the equal-length hypothesis of Erdős #786. It does not assert literal uniqueness at any finite $N$.

## 1. Uniform avoidance with bounded reciprocal mass

For each fixed $C\ge1$ there is $\kappa(C)>0$ such that, for every sufficiently large $N$ and every set $\mathcal S$ of primes $\le N$ with $\sum_{p\in\mathcal S}1/p\le C$, at least $\kappa(C)N$ integers $m\le N$ avoid every prime in $\mathcal S$.

Write $\rho=e^{-2C}$. Choose an odd integer $K$ so that $\sum_{k>K} C^k/k!<\rho/8$, a fixed integer $U> \max(16,4K)$, and an integer $L>8C/\rho$. For one of $b=U^{-i}$, $0\le i<L$, the primes of $\mathcal S$ in $(N^{b/U},N^b]$ have reciprocal sum $<\rho/8$, since these bands are disjoint.

For any $N^{b/2}\le T\le N^b$, the fraction, with denominator $T$, of positive integers up to $T$ avoiding $\mathcal S$ is at least $\rho/2$. Indeed, first consider $\mathcal S_0=\mathcal S\cap[1,N^{b/U}]$. The odd Bonferroni truncation after $K$ terms (orders $0$ through $K$) bounds its avoidance fraction below by
$$
\prod_{p\in\mathcal S_0}(1-1/p)-\sum_{k>K}\frac{C^k}{k!}
-O_K\left(N^{bK/U}/T\right) .
$$
The last term accounts for all floors, including order zero. The product is at least $\rho$, since $\log(1-1/p)\ge-2/p$. The error is $o(1)$ uniformly, as $K/U<1/4$ and $b$ belongs to a fixed finite set. Primes of $\mathcal S$ in $(N^{b/U},N^b]$ cost at most $\rho/8$ by the union bound, and no larger ones can divide an integer up to $T$.

To apply this with a large total weight of residual ranges, take primes outside $\mathcal S$ with $\log p/\log N\in (b/8,b/4]$. They have reciprocal mass at least $1/2$ by Mertens's theorem and the band bound. Partition the exponent interval into $\lceil 13/b\rceil\le14/b$ equal half-open intervals. Their lengths are at most $b^2/100$. Some interval $(t,t+w]$ carries unmarked reciprocal mass at least $b/28$; write $\mathcal P$ for these unmarked primes. Set
$$
k=\left\lceil\frac{1-7b/8}{t}\right\rceil,\qquad 1\le k\le 8/b .
$$
For each ordered $k$-tuple of $\mathcal P$, allowing repetitions, put $d=p_1\cdots p_k$. Since $1-7b/8\le kt\le1-5b/8$ and $kw\le 0.08b$, one has $N^{b/2}\le N/d\le N^b$. At least $\rho N/(2d)$ integers $m\le N/d$ avoid $\mathcal S$, and then so does $dm$. Summing gives at least
$$
\frac{\rho N}{2}\left(\frac b{28}\right)^k
$$
such representations. Each $n\le N$ has at most $8/b$ prime factors $>N^{b/8}$ counted with multiplicity, so it has at most $(8/b)^k$ of these representations, since the tuple determines $m$. The minimum of $\frac\rho2(b^2/224)^k$ over the stated finite ranges of $b,k$ gives a positive $\kappa(C)$ independent of all later rounding choices.

## 2. Passing to nearly exact labels

Suppose there is a sequence $N\to\infty$ of sets $A$ as above with $|A|\ge(\alpha-o(1))N$ and $|A\triangle E_N|>\varepsilon N$ for some fixed $\varepsilon>0$.

By §1 of the main proof we find completely multiplicative phases $f=f_N$ with $|1+f(m)|\le(\log N)^{-6}$ on all but $o(N)$ members of $A$. In §2 the means of $f^j$ for $j\le H$ now have absolute value at least $d-o(1)$, hence at least $d/2$ eventually. That section gives a constant $C\ge1$ bounding the reciprocal mass of all active primes; this $C$ depends only on the fixed positive mean threshold $d/2$.

Along a subsequence the active measures converge weakly. For each fixed $\eta>0$, precisely the rounding in §3 gives, for all sufficiently large $N$ of the subsequence, completely multiplicative labels $g$ in $\mathcal U_r$ for some finite $r\ge1$ such that
$$
\#\{m\in A:g(m)\ne-1\}\le\eta N,
\qquad \{p\le N:g(p)\ne1\}\subseteq\{\text{active primes}\}.
$$
Indeed the losses there are absolute counts, so the argument preserves the actual points of $A$ apart from those losses, not just the size of the target fiber. One may use $\eta/4$ in place of the two truncation tolerances there and absorb the $o(N)$ initial loss. Taking $\eta=1/\ell$ successively and selecting one sufficiently large index for each $\ell$, we have these conclusions with loss $o(N)$ along a further subsequence. The orders $2^r$ can now vary, but $C$ is unchanged. In particular with $m$ uniform up to $N$,
$$
\Pr(g(m)=-1)\ge\alpha-o(1),\qquad
\Pr(\text{all prime factors of }m\text{ have label }1)\ge\kappa(C).
$$

## 3. Descending and identifying the extremizer

Use the notation $\mathcal B_j,\lambda_j,Z_j$ of §5 and its estimates (5). For $j\ge2$ with $\lambda_j<1/3$, the same randomized real sign satisfies for some choice
$$
\Pr(h(m)=1)\ge
\Pr(g(m)=-1)+\kappa(C)
+\tfrac12\lambda_j(1-3\lambda_j)-\frac{\pi(N)}{2N}.
$$
The additional term consists of integers avoiding the nonidentity primes. They lie in $Z_j=0$, have $g(m)=+1$, and contribute to $h(m)=+1$ for every choice. Thus the real mean exceeds $d+\kappa(C)$ eventually. The real large-mean lemma of §4 still gives $\lambda_{j-1}-\lambda_j<1/3$. As before, (5) rules out $\lambda_{j-1}\in[1/3,2/3]$, since $2/9>1-\alpha$. Descending from $\lambda_r=0$ gives $\lambda_1<1/3$. No errors accumulate with $r$: every estimate concerns the original $g$, and the threshold for $N$ is independent of $j,r$.

In fact $\lambda_1<1/4$ eventually, since otherwise (5) gives $\Pr(g(m)\ne-1)\ge3/16-o(1)>1-\alpha$. At $j=1$ the final randomization in §5 therefore supplies a real completely multiplicative sign $h$ with
$$
\Pr(h(m)=-1)\ge \Pr(g(m)=-1)+\lambda_1/8-\pi(N)/(2N).
$$
By [Granville–Soundararajan, Corollary 1](https://arxiv.org/pdf/math/9909190#page=3), the left side is at most $\alpha+o(1)$. Hence $\lambda_1=o(1)$ and the mean of $h$ is $-d+o(1)$. The sign $h$ agrees with $g$ on all but $o(N)$ integers up to $N$, by the union bound for $\mathcal B_1$.

The equality characterization of the same corollary gives
$$
\sum_{\substack{p\le N\\h(p)\ne h_*(p)}}\frac1p=o(1),
\qquad h_*(p)=
\begin{cases}
1,&p\le N^{1/(1+\sqrt e)},\\
-1,&p>N^{1/(1+\sqrt e)} .
\end{cases}
$$
An endpoint prime contributes $o(1)$. The union bound again implies that $h$ and the completely multiplicative extension of $h_*$ agree on all but $o(N)$ integers. Its negative set is exactly $E_N$ by §6. Therefore $|A\setminus E_N|=o(N)$, and $|E_N|=(\alpha+o(1))N$ with $|A|\ge(\alpha-o(1))N$ gives $|A\triangle E_N|=o(N)$. This contradicts the choice of sequence.
