# A Tauberian characterization of asymptotically proportional Stirling transforms

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed.

Let $a_n\ge0$ be eventually positive and let $b_n=\sum_{j=0}^n S(n,j)a_j$, where $S(n,j)$ is the ordinary Stirling number of the second kind. For each fixed $c>1$,
\[
 \boxed{\quad b_n/a_n\longrightarrow c\quad\Longleftrightarrow\quad
 \frac{a_n}{n^2a_{n-1}}\longrightarrow\frac1{2\log c}.\quad}
\]
Thus $b_n\sim ca_n$ forces $a_n=(n!)^2(2\log c)^{-n}\exp(o(n))$ and determines the consecutive asymptotics, not just the exponential scale after division by $(n!)^2$.

**Exact source and overlap.** This answers the nonnegative-sequence version of [Peter Cameron’s Problem 47](https://cameroncounts.github.io/web/QM/oldprob.html), which asks what the ordinary, undivided second-kind Stirling transform $b_n\sim c a_n$ with $c>1$ implies. The nonnegativity restriction is material if the question is read to include signed sequences; §4 gives an exact contrast. The source's matrix example uses the orbit-labelled normalization $a_n=n!F(n)$, where $F(n)$ counts the actual zero-one matrices with $n$ ones and no zero rows or columns. [Cameron–Prellberg–Stark, *Asymptotic enumeration of incidence matrices*, Theorem 1 and Proposition 2](https://arxiv.org/pdf/math/0511008#page=5) already prove that example and the matching factorial constant via Stirling inversion and near-diagonal dominance. The result here is the general converse without any input recurrence or regularity. Targeted searches of the primary literature and both project catalogs did not reveal the consecutive-ratio characterization; this is not an exhaustive priority claim.

## 1. The diagonal scale

Normalize $u_n=a_n/(n!)^2$, and for $0\le k\le n$ put
\[
 K_{n,k}=S(n,n-k)\left(\frac{(n-k)!}{n!}\right)^2,\qquad
 d_n=b_n/a_n-1.
\]
When $u_n>0$, the exact recurrence is
\[
 d_n u_n=\sum_{k=1}^{n}K_{n,k}u_{n-k}. \tag{1}
\]
We have $K_{n,1}=(n-1)/(2n)$, $K_{n,k}\le1/k!$, and, for every fixed $k$, $K_{n,k}\to1/(2^k k!)$. The bound follows by encoding a partition into $n-k$ blocks by its $k$ nonminimum members and the block minimum of each: $S(n,n-k)\le\binom nk(n-k)^k$, and $(n-k)^k\le n(n-1)\cdots(n-k+1)$. For the limit, the partitions with $k$ pairs and the rest singletons contribute $n^{\underline{2k}}/(2^k k!)$. All others have at most $2k-1$ nonsingleton members (there are fewer than $k$ nonsingleton blocks), and so contribute $O_k(n^{2k-1})$.

Assume $d_n\to c-1>0$. For all sufficiently large $n$, (1), nonnegativity, $d_n=O(1)$ and $K_{n,1}\ge1/4$ give $u_n/u_{n-1}\ge \eta>0$. Take $N$ so that $u_N>0$ and the lower bound holds for all $n>N$. With $R=\max(1,\eta^{-1})$ and $B=\max(1,u_0/u_N,\ldots,u_{N-1}/u_N)$, for every $n>N$ and $1\le k\le n$,
\[
 u_{n-k}/u_{n-1}\le B R^{k-1}.
\]
For $n-k\ge N$ telescope the lower ratio bound backwards. For $n-k<N$ first compare to $u_N$, and use $n-1-N\le k-1$. Substitution in (1) and the eventual lower bound on $d_n$ yield an eventual uniform upper bound on $u_n/u_{n-1}$ as well.

## 2. Extremal ratio profiles

Set $\lambda=1/(2\log c)$ and $v_n=u_n/\lambda^n$. For any integer sequence $n_j\to\infty$, diagonal subsequence extraction gives two-sided limits $w_m=\lim_j v_{n_j+m}/v_{n_j}>0$ for all $m\in\mathbb Z$, with $w_0=1$. Strict positivity and finiteness of each limit follow from the two uniform adjacent-ratio bounds, since $m$ is fixed. The early-term estimate in §1, applied first with index $n_j+m$, bounds $v_{n_j+m-k}/v_{n_j}$ by a constant depending on $m$ times a fixed exponential in $k$. The $1/k!$ kernel bound justifies passing to the limit over the whole sum in (1), not just fixed lags:
\[
 (c-1)w_m=\sum_{k\ge1}\alpha_k w_{m-k},\qquad
 \alpha_k=\frac{(\log c)^k}{k!}>0,\qquad
 \sum_{k\ge1}\alpha_k=c-1. \tag{2}
\]
Let $L=\limsup_n v_n/v_{n-1}\in(0,\infty)$, and choose the center sequence to attain this limsup. Then $w_0/w_{-1}=L$ and $w_m/w_{m-1}\le L$ for all $m$. Taking the ratio of (2) at indices 0 and $-1$ expresses $L$ as a weighted average of $w_{-k}/w_{-k-1}$ over every $k\ge1$, with weights proportional to $\alpha_k w_{-k-1}>0$. Hence every ratio in this average equals $L$, giving $w_{-k}=L^{-k}$ for all $k\ge1$. Equation (2) at 0 now forces $\sum_{k\ge1}\alpha_k L^{-k}=\sum_{k\ge1}\alpha_k$, and the unique positive solution is $L=1$. The identical minimum argument gives $\liminf_n v_n/v_{n-1}=1$. This proves the necessary consecutive ratio.

For sufficiency, if $u_n/u_{n-1}\to\lambda>0$, then $u_{n-k}/u_n\to\lambda^{-k}$ at each fixed $k$. An eventual positive lower bound on the ratio and the finite-prefix comparison in §1 give a uniform exponential majorant for these backward ratios. Dominated summation in (1) gives $d_n\to e^{1/(2\lambda)}-1$. This completes the equivalence. Summing the log of the consecutive ratios proves the stated $\exp(o(n))$ estimate.

## 3. General positive weighted set-partition transforms

Exactly the same argument works if $S(n,j)$ is replaced by the sum $W(n,j)$ of $\prod_{B\in\pi}w_{|B|}$ over the partitions $\pi$ of $[n]$ into $j$ blocks, where $w_1=1$, $w_2>0$ and $0\le w_s\le A^{s-1}(s-1)!$ for some fixed $A$. In particular, any weight exponential generating function with positive radius of convergence and these normalization/sign conditions is permitted. In this setting the exact necessary and sufficient ratio is
\[
 \frac{a_n}{n^2a_{n-1}}\ \longrightarrow\ \frac{w_2}{2\log c}.
\]
Here are the only changes. The normalized first diagonal is $w_2(n-1)/(2n)$. For fixed lag $k$, the leading partitions have $k$ pairs, so the kernel limit is $(w_2/2)^k/k!$. For an all-lag bound,
\[
 W(n,n-k)\le A^k [n,n-k]
 \le A^k\frac{(\sum_{j=0}^{n-1}j)^k}{k!},
\]
where the unsigned first-kind number $[n,n-k]$ counts cyclic orderings of all blocks, and is the $k$-th elementary symmetric sum of $0,\ldots,n-1$ by the usual cycle insertion recurrence. The product of the largest $k$ integers in $[n]$ has geometric mean at least $(n!)^{1/n}\ge n/e$, hence the normalized kernel bound is $(Ae^2/2)^k/k!$. This is sufficient for every dominated passage above. With $\lambda=w_2/(2\log c)$ the limiting profile coefficients are exactly the same $\alpha_k$. This also covers the unsigned first-kind transform ($w_s=(s-1)!$) and the Lah transform ($w_s=s!$).

## 4. Signed-sequence limitation

This section does not assume nonnegative inputs. For each complex $z\ne0$, the sequence $(n!)^2 z^n$ has transform divided by itself tending to $\exp(1/(2z))$ by the same absolutely dominated kernel limit, which in this case needs no positivity of input. Take $z=1/(4\pi(1+i))$, so $\exp(1/(2z))=\exp(2\pi)>1$. By real linearity the real sequence $a_n=(n!)^2\operatorname{Re}(e^{i\pi/8}z^n)$ satisfies $b_n/a_n\to\exp(2\pi)$: after division by $(n!)^2|z|^n$ its denominator is $\cos(\pi/8-n\pi/4)$, whose absolute value is bounded below by $\sin(\pi/8)>0$. But $a_n/(n^2a_{n-1})$ is nonconstant periodic, even in sign. Thus the positive-input conclusion does not extend to every real sequence.
