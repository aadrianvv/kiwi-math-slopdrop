# Accumulation games with three, four, or five surviving locations

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r548.md). This is not peer review or formal verification.

**Scope.** For each fixed $k\in\{3,4,5\}$, two simple allocations give the exact optimum for all sufficiently large population sizes, uniformly over every real budget. We also characterize the optimal families and prove a containment theorem for near-optimal families. The theorem is finite and fractional; it does not assert an all-\(n\) conclusion, give a new iid tail theorem, or treat the ordinary Erdős matching conjecture.

## 1. Problem and result

Put nonnegative weights $w_i$ on $[n]$ with total at most $h$. Count $k$-sets $E$ with $\sum_{i\in E}w_i\ge1$. In the accumulation game, the hider wins if the $k$ locations remaining after confiscation form such a set. The searcher can leave a uniform $k$-set, and the hider can randomly permute an optimal vector. Thus the maximum count divided by $\binom nk$ is the value. Ruckle's conjecture asks for an optimal vector constant on its positive support; see [Alpern, Fokkink and Kikuta, Conjecture 1, p. 5074, citing Ruckle (2001)](https://repository.tudelft.nl/file/File_5bc8e153-5632-42b8-a21f-86b13933187e#page=2). The same question arises for distributed storage with uniform access **without replacement**; see [Leong, Dimakis and Ho, §I.B, p. 3](https://arxiv.org/pdf/1011.5287v3#page=3) and [Alon, Frankl, Huang, Rödl, Ruciński and Sudakov, Question 5.1, pp. 1212–1213](https://www.renyi.hu/~pfrankl/j99.pdf#page=13). The latter paper explicitly sets aside rounding in its discussion.

A $k$-uniform family $\mathcal F$ has fractional matching number $\nu^*(\mathcal F)$, the maximum sum of nonnegative edge masses when each vertex carries total incident mass at most one. By linear programming duality this is the smallest nonnegative vertex-weight total paying at least one per edge. Thus the maximum above equals the largest $|\mathcal F|$ subject to $\nu^*(\mathcal F)\le h$.

**Theorem.** For each fixed $k\in\{3,4,5\}$ there is $N(k)$ such that for all $n\ge N(k)$ and all real $1\le h<n/k$, put
$$
 s=\lfloor h\rfloor,\qquad m=\lfloor kh\rfloor,\qquad
 B=\binom nk-\binom{n-s}k,\qquad C=\binom mk .
$$
Then the maximum is exactly $\max(B,C)$. Every extremal family is either all $k$-sets meeting a fixed $s$-set or all $k$-sets within a fixed $m$-set, with only the larger type possible when $B\ne C$. In fact there is $c_k>0$ such that every family of size greater than
$$
 \max(B,C)-c_k n^{k-1}
 \tag{1}
$$
with $\nu^*\le h$ is **contained** in one of these two types.

Weights $1$ on $s$ locations or $1/k$ on $m$ locations attain the indicated counts, and the budget may be exhausted by spreading the surplus equally on the same support. For $h<1$ no set succeeds, and for $h\ge n/k$ uniform weights suffice everywhere. The $k=1$ case is immediate. For $k=2$, [Alpern, Fokkink and Kikuta, Theorem 12, p. 5079](https://repository.tudelft.nl/file/File_5bc8e153-5632-42b8-a21f-86b13933187e#page=7) already give the same two-allocation optimum for every $n$. Their [Corollary 22, p. 5082](https://repository.tudelft.nl/file/File_5bc8e153-5632-42b8-a21f-86b13933187e#page=10) also gives the sparse-budget value for $n>c(k)\lfloor h\rfloor$. In particular, the uniformity in the theorem above matters: $h$ may grow with $n$. The two proposed allocations are not always optimal at small $n$; [Alpern, Fokkink and Kikuta, p. 5077](https://repository.tudelft.nl/file/File_5bc8e153-5632-42b8-a21f-86b13933187e#page=5) give $(n,k,h)=(5,3,3/2)$ with seven successful triples, whereas the two displayed allocations give six and four.

The appendix proves the needed iid inequality and equality cases for laws on $[0,1]$ with positive mass at most $k$ times their mean. It specializes [Chi, Sun and Wang, §§2–3](https://arxiv.org/pdf/2610.16203v1#page=8) and does not assume their general Theorem 1.2. For $k=3,4$, the value of the iid supremum was known before that preprint; see the history on [p. 2](https://arxiv.org/pdf/2610.16203v1#page=2). Their [Theorem 1.4](https://arxiv.org/pdf/2610.16203v1#page=4) and its proof in [§8](https://arxiv.org/pdf/2610.16203v1#page=59) address the ordinary matching problem with parameters $s$ and $k(s+1)-1$ when $n\ge k(s+1)$ and $s$ is sufficiently large. The latter clique parameter is generally not $m$, and here $n$ can even be below $k(s+1)$. For example, at integer budget $h=s$ and $n=k(s+1)$ with $s$ large, the ordinary bound allows $\binom{ks+k-1}k$ whereas the fractional answer here is $\binom{ks}k$. Their proof also uses a stability split, greedy extensions near a cover and control of edges outside a large clique. Our fractional completion pays for any number of outside vertices, without a congruence restriction, giving the exact floor of $kh$. No cases $k\ge6$ are asserted here.

## 2. Limit alternatives

If the assertion of containment fails, take a sequence of counterexamples with $n\to\infty$, $k$ fixed, $|\mathcal F|\ge\max(B,C)-o(n^{k-1})$ and $\nu^*\le h$. Indeed, failure of uniform constants would allow the subtraction $n^{k-1}/j$ at some $n\ge j$ for every $j$. Pass to a subsequence with $h/n\to x\in[0,1/k]$.

For $x>0$, take a **minimum** fractional vertex cover, of weight $\tau=\nu^*(\mathcal F)\le h$. No entry exceeds one by minimality. Every positive entry corresponds to a saturated vertex in any optimum fractional matching by complementary slackness, so at most $k\tau$ entries are positive. Its empirical laws converge weakly along a subsequence to a probability measure $\mu$ on $[0,1]$ of mean $x'\le x$. Since $(0,1]$ is relatively open, $\mu((0,1])\le\liminf k\tau/n=kx'$. Sampling $k$ times with replacement differs from sampling without replacement in total variation by $O_k(1/n)$. By weak convergence of the product law and the closedness of $\{\sum y_i\ge1\}$,
$$
 \max\{1-(1-x)^k,(kx)^k\}
 \le \liminf\frac{|\mathcal F|}{\binom nk}
 \le\limsup\frac{|\mathcal F|}{\binom nk}
 \le \Pr_{\mu^{\otimes k}}\Big(\sum y_i\ge1\Big).
$$
The iid inequality proved in the appendix at $x'$ bounds the right side by $\max\{1-(1-x')^k,(kx')^k\}$. This is increasing strictly on $[0,1/k]$, so $x'=x$, with equality throughout. The classification then gives either mass $x$ at 1 and the rest at 0 (cover), or mass $kx$ at $1/k$ and the rest at 0 (clique). Each alternative must attain the left side. In the cover alternative $x<1/k$; in the clique alternative, writing $y=kx$,
$$
 y^{k-1}\ge \frac{1-(1-y/k)^k}{y}\ge \frac{1-e^{-y}}y>\frac12.
 \tag{2}
$$
The last inequality follows by concavity on $[0,1]$ and $1-e^{-1}>1/2$.

In the cover alternative there is an $s$-set $Q$ such that all but $o(n^k)$ edges meet $Q$: include the vertices of weight $>1/(2k)$ and adjust by $o(n)$ vertices to size $s$. Every edge met the unadjusted set. As $|\mathcal F|\ge B-o(n^{k-1})$, only $o(n^k)$ sets meeting $Q$ are missing. When $x=0$ we simply take any $s$-set $Q$; the latter assertion then holds trivially since $B=o(n^k)$.

In the clique alternative all but $o(n^k)$ edges are within some $m$-set $Q$. Indeed all but $o(n)$ vertices have weights in $[0,\epsilon)$ or $(1/k-\epsilon,1/k+\epsilon)$ for fixed $0<\epsilon<1/k^2$, and an edge on such vertices must use only the second class. Adjust that class to size $m$ by $o(n)$ changes. Again only $o(n^k)$ of $\binom Qk$ are missing.

## 3. Near a cover

Write $L=n^{k-1}$. Among vertices of $Q$ keep the ones for which the number of missing edges formed with $k-1$ vertices outside $Q$ is $o(L)$, with a common vanishing relative cutoff chosen slowly enough to discard only $o(n)$ vertices. This is possible by the preceding $o(n^k)$ bound (take e.g. the square root of the normalized error plus $n^{-1/2}$). Call this set $S_0$. Enlarge to $S$ by adding every vertex $v$ outside $Q$ with more than $\eta_n L$ edges through it otherwise entirely outside $Q$, where $\eta_n\downarrow0$ sufficiently slowly. There are $o(n)$ such vertices: for $x>0$ the number of edges disjoint from $Q$ is $o(n^k)$; for $x=0$ this follows from $\nu(\mathcal F)\le s=o(n)$ since a maximal matching meets every edge. If the normalized count of disjoint edges is $a_n=o(1)$, choose $\eta_n$ such that $a_n/\eta_n^2\to0$ and $n\eta_n\to\infty$. The number added is then $o(n\eta_n)$.

We clarify a small bookkeeping point: discarded vertices in $Q\setminus S_0$ may still have a substantial number of edges with $k-1$ vertices outside $Q$. Add all such vertices with more than $\eta_n L$ of these edges to $S$ as well, choosing $\eta_n$ slowly enough that $|Q\setminus S_0|=o(n\eta_n)$. Hence $|S\setminus S_0|=o(n\eta_n)$ and the maximum degree of the family on $[n]\setminus S$ is $o(L)$, by also allowing the edges through a given vertex that use another discarded vertex of $Q$.

Any matching of $o(n\eta_n)$ edges disjoint from $S$ can be extended by $|S|$ more edges, one through each vertex of $S$ with all its other vertices outside $Q\cup S$. First handle $S\setminus S_0$ greedily, losing at most $o(n\eta_n)O_k(n^{k-2})=o(\eta_n L)$ choices per step to forbidden vertices outside $Q$. Then handle $S_0$ greedily. Even at the last step at least $n-ks-o(n)=\Omega(n)$ outside vertices are still available since $x<1/k$; each required link here is missing only $o(L)$ choices.

Consequently $|S|\le s$, and $d=s-|S|\le |Q\setminus S_0|=o(n\eta_n)$. The family on $[n]\setminus S$ has matching number at most $d$, by extending any $d+1$ disjoint edges. A maximal matching there thus meets every residual edge and covers at most $kd$ vertices, proving that the residual count is at most $o(1)dL$. Therefore
$$
 |\mathcal F|\le\binom nk-\binom{n-s+d}k+o(1)dL
 \le B-\left(\frac{(1-x)^{k-1}}{(k-1)!}-o(1)\right)dL .
$$
This forces $d=0$ eventually, in which case all edges meet $S$.

## 4. Near a clique

Here we may enlarge $\mathcal F$ to **all** $k$-sets paid for by the cover weights. This preserves feasibility and the counterexample to containment. Sort the vertices in nonincreasing order of weight. The first $m$ vertices contain at least as many edges as any $m$-set, by comparing the sorted ranks in each set; only $o(n^k)$ sets are missing there. The first $a=m-o(n)$ vertices form a clique $A$: for any fixed $\epsilon>0$ with $a'=\lfloor m-\epsilon n\rfloor\ge k$, if the last $k$ vertices of $[a']$ do not form an edge, all $k$-sets within $[a',m]$ are missing. Thus the largest initial clique up to size $m$ has the claimed size.

Adjoin to $A$ every vertex $v$ outside with more than $\eta_n L$ edges formed with $k-1$ vertices in $A$, obtaining $S$. Here $\eta_n\downarrow0$ is again chosen slowly enough that $|S\setminus A|=o(n\eta_n)$ and $m-a=o(n\eta_n)$, $n\eta_n\to\infty$. This is possible since all edges not contained in $A$ number $o(n^k)$: edges outside $Q$ were negligible, and the same holds after sorting and restricting to $A$, since almost all sets in $A$ are present and $|\mathcal F|\le C+o(n^k)$ by §2. The limit bound in §2 applies also to the enlarged family with the same weights.

For every matching of $o(n\eta_n)$ edges of $\mathcal F$, writing $b$ for the number of **vertices** it covers outside $S$, we have
$$
 \nu^*(\mathcal F)\ge \frac{|S|+b}{k}.                       \tag{3}
$$
Indeed, keep these edges with unit mass, greedily cover every still unused vertex of $S\setminus A$ by a new edge with $k-1$ fresh vertices in $A$ (again only $o(\eta_n L)$ choices are blocked), and fractionally cover the remaining clique vertices perfectly. There are $\Theta(n)$ of them; on $a''\ge k$ vertices give each $k$-set mass $1/\binom{a''-1}{k-1}$. The total covered mass in vertices is exactly $|S|+b$.

Taking the empty matching gives $|S|\le m$. Set $d=m-|S|=o(n\eta_n)$. Call edges not contained in $S$ external. Their matching number is at most $d$, as $d+1$ disjoint such edges would give $b\ge d+1$ in (3). Take a maximal external matching, whose at most $kd$ vertices meet every external edge. Among **all** vertices at most $d$ have external degree greater than $(k+2)^2(d+1)n^{k-2}$: otherwise choose $d+1$ of them and greedily find disjoint external edges, one through each, avoiding the other chosen vertices. The number of forbidden vertices at any step is at most $(k+1)(d+1)$ and each forbids at most $n^{k-2}$ choices.

At every vertex the external degree is bounded by
$$
 \binom{n}{k-1}-\binom{|S|}{k-1}+o(L).
$$
For vertices in $S$ the external link must use a vertex outside $S$. At a vertex outside $S$ the link into $A$ has size at most $\eta_nL$ and adding $S\setminus A$ costs only $o(L)$. The low-degree vertices of the maximal matching contribute at most $O_k(d(d+1)n^{k-2})=o(1)dL$. Counting the remaining external edges at the at most $d$ high-degree vertices yields
$$
 \begin{aligned}
 |\mathcal F| &\le \binom{m-d}k+
 d\left(\binom{n}{k-1}-\binom{m-d}{k-1}+o(L)\right)\\
 &= C-\left(\frac{2y^{k-1}-1}{(k-1)!}-o(1)\right)dL .
 \end{aligned}
$$
By (2) the coefficient is positive. Hence $d=0$ eventually and all edges lie in $S$, the final contradiction. This proves (1) and the theorem.

## Appendix. Verifying the iid input for $k=3,4,5$

This is a shortened specialization of the argument in [Chi–Sun–Wang, §§2–3](https://arxiv.org/pdf/2610.16203v1#page=8), not a priority claim for their inequality. In particular the truncation and comparison nodes below come from their Lemmas 2.11–2.13 and §3. We need only laws $P$ on $[0,1]$ of mean $x\le1/k$ and positive mass $P((0,1])\le kx$. At $x=0$ the law is necessarily $\delta_0$, so below we consider $x>0$.

Write $F(P)$ for the probability that $k$ iid samples sum to at least one. The two candidate values $1-(1-x)^k$ and $(kx)^k$ cross at a unique $\beta\in(0,1/k)$: dividing by $x$ leaves a decreasing and an increasing function. First consider $x=\beta$. Put $a=k\beta$, $b=(1-a)/a$. By the mass restriction $P=(1-a)\delta_0+aQ$ with $Q$ of mean $1/k$. Let $Y_i$ be iid from $Q$, $R_j=Y_1+\cdots+Y_j$, and write
$$
 f_j=\Pr(R_j\ge1),\quad e_j=k\mathbb E(R_j-1)_+,\quad
 w=e_k,\quad b_j=\binom kj b^{k-j}.
$$
Conditioning on the number of samples from $Q$ gives
$$
 F(P)/a^k=f_k+\sum_{1\le j<k}b_j f_j,\qquad
 e_{j+1}\ge e_j+f_j.
 \tag{4}
$$
The second fact follows by retaining the increment $Y_{j+1}$ on $R_j\ge1$.

### A cap bound

For independent bounded nonnegative $X_i$ of total $S$, let $p=\Pr(S<1)>0$, $r=\mathbb E[1-S\mid S<1]$ and $B=\mathbb ES-1+r$. If $r>\max_i\mathbb E X_i$, then
$$
 p\ge\prod_i(1-z_i/r),\qquad
 0\le z_i\le\mathbb EX_i,\qquad \sum_i z_i=B
 \tag{5}
$$
for some $z_i$.

For finite supports choose a nonconstant $X_i$ with $\operatorname{Cov}(S,X_i\mid S<1)\ge0$, possible unless all are constant since the covariances sum to a variance. Set $T=S-X_i$ and $K(t)=\mathbb E[(1-r-T-t)\mathbf1_{T+t<1}]$. If $t_1<\cdots<t_N$ is the support of $X_i$, put $A_j=\mathbb E[K(X_i)\mathbf1_{X_i\le t_j}]$. Independence gives $A_N=0$ and
$$
 \sum_{j<N}(t_{j+1}-t_j)A_j=-\mathbb E[X_i K(X_i)]
 =p\,\operatorname{Cov}(S,X_i\mid S<1)\ge0 .
$$
At the first $j<N$ with $A_j\ge0$, also $K(t_j)\ge0$. Cap $X_i$ at $t_j$, using primes for the resulting quantities. Then $p'\ge p$ and $p'(r'-r)=A_j+K(t_j)\Pr(X_i>t_j)\ge0$. With $D=\mathbb E(X_i-t_j)_+$,
$$
 p'r'-pr\le D\,\Pr(T+t_j<1)\le Dp',
$$
by bounding the increase of $(1-S)_+$ before taking expectations. Hence $\zeta=B-B'=D+r-r'$ lies in $[0,D]$ and $p\ge p'(1-\zeta/r)$.

Repeat until constant, when $p=1$ and $B=0$. The conditional deficit $r$ never decreases, so in the product of these inequalities the initial $r$ may always be used. Group the nonnegative losses $\zeta$ by the coordinate capped: their total $z_i$ on coordinate $i$ is at most its original mean. The bound $\prod(1-u_j)\ge1-\sum u_j$ for $0\le u_j\le1$ proves (5). For general bounded variables round each up to the dyadic mesh $2^{-h}$. The failure events increase to $S<1$ and both their probabilities and conditional deficits converge, including when $S$ has an atom at one. Pass to a convergent subsequence of the bounded vectors $(z_i)$.

### Comparison by chords

For $j\le k$ let $\ell=k-j$, $D=\ell+e_j=k\mathbb E(1-R_j)_+$ and $p=1-f_j$. For $s=\ell+1,\ldots,k$ set
$$
 D_s=s(1-1/s)^{s-\ell}.
$$
Thus $D_{\ell+1}=\ell$ and $D_k$ is an upper bound for $D$, by $(1-R_j)_+\le\prod_{i\le j}(1-Y_i)$. For $j\ge2$ join the node values by the continuous, strictly increasing function
$$
 \Psi(t)=s(1-1/t)^{s-\ell}\qquad(s\le t\le s+1,\ \ell+1\le s<k).
$$
If $D>0$, let $t=kr=D/p$. Then $t\le\Psi^{-1}(D)$. Indeed this holds trivially for $t\le\ell+1$. Otherwise, writing $s\le t\le s+1$, (5) applies with coordinate means $1/k$ and total loss $(t-\ell)/k$. For this sum, the product in (5) is minimized by filling $s-\ell$ coordinates to $1/k$, putting $(t-s)/k$ on one more and setting the others to zero, since pushing a pair of interior entries apart decreases their product of factors. Thus $pt\ge s(1-1/t)^{s-\ell}=\Psi(t)$.

It follows on $D_s\le D\le D_{s+1}$ that
$$
 p\ge D\big[1-(D/s)^{1/(s-\ell)}\big].
 \tag{6}
$$
This also holds for $D=0$. The right side is strictly concave, with endpoint values $D_s/s$ and $D_{s+1}/(s+1)$. For $j=k$ denote this piecewise bound by $H(w)$ and its nodes by $W_s=s(1-1/s)^s$. For $2\le j<k$ we obtain an upper bound $f_j\le C_j(e_j)$ by joining
$$
 (D_s-\ell,\ 1-D_s/s),\qquad \ell+1\le s\le k
$$
by straight segments. These segments are nondecreasing: for $\ell=1$, the second coordinates are successive entries of $(1/2,5/9,37/64,369/625)$; for $\ell=2$ of $(1/3,7/16,61/125)$; and for $\ell=3$ of $(1/4,9/25)$. For $j=1$ use the constant $C_1=1/k$ by Markov's inequality.

At each node $W_s$, let
$$
 f_j^*(W_s)=1-(1-1/s)^{\max(0,s-k+j)},\qquad
 e_j^*(W_s)=\sum_{i<j} f_i^*(W_s)
$$
with zeroth powers equal to one. Interpolate both quantities linearly between nodes. Summing the geometric progression gives $e_k^*(w)=w$; for $j<k$ and $s\ge\ell+1$ the pair $(e_j^*,f_j^*)$ at $W_s$ is precisely the chord node $(D_s-\ell,1-D_s/s)$. Thus whenever $e_j^*(w)>0$, $C_j(e_j^*(w))=f_j^*(w)$.

For each $j<k$ we have $\sum_{i=j}^{k-1}f_i\le\sum_{i=j}^{k-1} f_i^*(w)$. Argue backwards. If $e_j\ge e_j^*(w)$ use (4) to bound the left side by $w-e_j$. Otherwise $f_j\le C_j(e_j)\le f_j^*(w)$, and the later terms are handled by induction.

### Three finite comparisons and equality

Write
$$
 G_s(z)=\sum_{j<k}\binom kj z^{k-j}f_j^*(W_s)-(1-1/s)^s,
$$
where all sums over $j$ start at 1. Then $G_k(b)=0$: use (4) for the Bernoulli law $Q$ with success probability $1/k$ and the defining equality at $\beta$. The following rational bounds, obtained by substitution, give $b\le z$ by monotonicity of $G_k$:
$$
\begin{array}{c|c|c|c}
 k & z & 10^5 G_k(z) & 10^5\max_{2\le s<k}G_s(z)\\\hline
 3 & 163/1000 & >190 & <-540\\
 4 & 12/100 & >60 & <-82\\
 5 & 9502/100000 & >4 & <-9
\end{array}
$$
In every case $b\le2/(k-1)$, so the $b_j$ are nondecreasing for $1\le j<k$. By the tail inequalities and summation by parts,
$$
 \sum_{j<k} b_j f_j\le\sum_{j<k} b_j f_j^*(w)\le H(w)\le1-f_k .
$$
The middle comparison holds at the nodes by $G_s(b)\le0$ (at $s=1$ both sides are zero), and between them by strict concavity of (6) and linear interpolation. Equality requires $w=W_1$ or $W_k$. At zero the sum $R_k$ is constant one by its mean, so $Q=\delta_{1/k}$ by independence. At $W_k$, equality in $(1-R_k)_+\le\prod(1-Y_i)$ forces $Q$ to be supported on $\{0,1\}$: the inequality is strict if all $k\ge2$ samples lie in $(0,1)$. These are exactly the two desired laws at $\beta$.

For $0<x<\beta$, mix $P$ with a point mass at 1 in proportion $\theta=(\beta-x)/(1-x)$. The resulting law has mean $\beta$ and positive mass at most $k\beta$, and its failure probability is $(1-\theta)^k(1-F(P))$. This gives $F(P)\le1-(1-x)^k$, with equality forcing the mixed law, hence $P$, to be supported on $\{0,1\}$. For $\beta<x\le1/k$, retain the original law with probability $\beta/x$ and otherwise put zero. Its success probability is at least $(\beta/x)^k F(P)$, so $F(P)\le(kx)^k$. Equality forces the mixture to be extremal at $\beta$; the $\{0,1\}$ alternative would make $P$ Bernoulli of parameter $x$, strictly suboptimal on this side. Thus $P$ must be supported on $\{0,1/k\}$. This completes the small-$k$ verification.
