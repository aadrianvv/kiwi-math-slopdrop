# Harmonic thresholds for prime extensions: Erdős's equation (20)

Research draft. Proposed argument, pending independent review.

In [P. Erdős, *Some Extremal Problems in Combinatorial Number Theory*, Mathematical Essays Dedicated to A. J. Macintyre (1970), pp. 123–133, p. 127](https://users.renyi.hu/~p_erdos/1970-21.pdf#page=5), the question at the end of §1 asks for good, if possible best, bounds on the sum of reciprocals that force at least $k$ solutions of
$$
t=a_i p,\qquad p\text{ prime}.\tag{20}
$$
This is **not** the preceding, less restrictive target of finding $k$ members with all pairwise least common multiples equal (Erdős Problem 856). For instance, the three members $900/4,900/9,900/25$ have pairwise LCM $900$ but cannot give three representations (20): any shared target would have to be a multiple of $900$.

Let $H_k(N)$ be the largest $\sum_{a\in A}1/a$ for $A\subseteq[1,N]\cap\mathbb Z$ such that every positive integer $t$ has fewer than $k$ representations (20) with $a_i\in A$. Thus a strict inequality above $H_k(N)$ forces the pattern, and equality need not. The original strict cutoff $a_i<x$ corresponds to $N=\lceil x\rceil-1$. There is no coprimality condition on $a_i,p$, nor any squarefreeness assumption. Solutions are distinct pairs, so their $a_i$ and their $p$ are separately distinct, not counted with prime-power multiplicity. There is no cutoff $t\le N$: once there are two solutions, each multiplier divides the other member and automatically $t\le N^2$. The reference to (19) having one solution after (20) appears to be a numbering slip; the accompanying quotient description and the final question both concern (20).

Write $B(N)=\sum_{n\le N}1/n$, $D_k(N)=B(N)-H_k(N)$, $L=\log\log N$, and $R_v\sim\mathrm{Pois}(v)$; put $R=R_L$. Let $\pi_r^k$ be the Turán density of $k$ distinct $r$-edges on $r+1$ vertices, i.e. the limiting maximum proportion of $r$-sets selected with at most $k-1$ selected children of every $(r+1)$-set. Set $\pi_r^k=1$ for $0\le r<k-1$.

**Theorem 1 (transfer).** Uniformly in integers $k\ge3$, as $N\to\infty$,
$$
\frac{H_k(N)}{\log N}=
\left(1+O\left(\frac{(\log L)^{3/2}}{\sqrt L}\right)\right)
\mathbb E\,\pi_R^k. \tag{1}
$$
For each fixed $k\ge3$,
$$
\liminf_N\frac{L H_k(N)}{\log N}=\liminf_{r\to\infty} r\pi_r^k,\qquad
\limsup_N\frac{L H_k(N)}{\log N}=\limsup_{r\to\infty} r\pi_r^k. \tag{2}
$$
In particular the normalized limit exists on one side precisely if it exists on the other, with the same value.

**Theorem 2 (transition, including small deficits).** Uniformly along $k=L+o(L/\log L)$,
$$
\frac{D_k(N)}{\log N}\sim \mathbb E(1-\pi_R^k)
\sim \frac{\mathbb E[(R-k+2)_+]}{L}. \tag{3}
$$
Thus if $(k-L)/\sqrt L\to u\in\mathbb R$, with $\varphi,\Phi$ the standard normal density and distribution,
$$
\sqrt L\,\frac{D_k(N)}{\log N}\longrightarrow
\varphi(u)-u(1-\Phi(u)).
$$
If $h=k-L$ satisfies $h/\sqrt L\to+\infty$ and $h=o(L/\log L)$, the sharper rare-tail interpretation is
$$
\frac{D_k(N)}{\log N}\sim \frac{L}{h^2}\,e^{-L}\frac{L^{k-1}}{(k-1)!}. \tag{4}
$$
Neither the relative estimate (1) nor an asymptotic for $H_k(N)$ near $\log N$ would suffice to recover (3)–(4).

**Orders and scope.** Independently of any recent hypergraph estimates, the arguments below give
$$
H_k(N)\sim \log N\min\{1,(k-2)/L\}\quad\text{if }k/\log L\to\infty. \tag{5}
$$
As a corollary using [O. Pikhurko, J. Yang and X. Zhu, *Turán densities of hypergraph augmentations*, arXiv:2610.11757v2, Theorem 1.1 and Corollary 1.4](https://arxiv.org/abs/2610.11757), we have the two-sided order
$$
H_k(N)\asymp \log N\min\{1,(k-2)/L\}\qquad(k\ge3),\tag{6}
$$
uniformly, with for example
$$
1/e\le\liminf_N L H_3(N)/\log N
\le\limsup_N L H_3(N)/\log N\le1.
$$
This order uses their lower bound, not a new hypergraph construction. Theorems 1 and 2 do not use that paper. We do **not** determine the closed leading coefficient for fixed $k\ge3$. At the end we treat $k=2$ separately.

## 1. The hypergraph ingredients

Fix $k\ge3$ and abbreviate $\pi_r=\pi_r^k$. The finite maximum densities are nonincreasing with the vertex count, by averaging restrictions, so their limit exists. Also $\pi_r$ is nonincreasing in $r$: the link of a vertex in an admissible $(r+1)$-graph is an admissible $r$-graph, and some link has density at least that of the original graph.

For every admissible finite $r$-graph $\mathcal F$ with probability weights $w_i$ on its vertices,
$$
r!\sum_{E\in\mathcal F}\prod_{i\in E}w_i\le\pi_r. \tag{7}
$$
Indeed, independently label the vertices of a large graph according to the weights and accept $r$-sets whose labels are distinct and in $\mathcal F$. An $(r+1)$-set with repeated labels has at most two deletions leaving distinct labels, and one with distinct labels is covered by admissibility of $\mathcal F$. Its expected edge density is the left side, proving (7) by passing to the limit. The interpretation at $r=0$ is immediate.

We recall elementary estimates, giving proofs to fix precisely which inputs are needed:
$$
\frac{c}{(1+r)^2}\le\pi_r\le\frac{k-2}{r}\qquad(r\ge k-1). \tag{8}
$$
For the lower bound label vertices independently in $\mathbb Z/r^2\mathbb Z$, select $r$-sets with distinct labels whose sum is a fixed uniformly chosen residue, and average. Distinctness has probability at least $1-\binom r2/r^2\ge1/2$. For any parent all possible deleted labels must be the same and repeated labels permit at most two deletions. For the upper bound (the Sidorenko bound), write $d(F)$ for the number of edges through an $(r-1)$-set in an admissible $r$-graph of $m>0$ edges on $n$ vertices. For each edge $E$, adjoining a new vertex allows at most $k-2$ other edges; hence
$$
\frac{(rm)^2}{\binom n{r-1}}-rm
\le\sum_F d(F)(d(F)-1)\le m(k-2)(n-r).
$$
Divide by $rm$ and let $n\to\infty$.

For later use put $a=k-2$, $s=r-k+2=r-a$ for $r\ge k-1$. We only need the following coarse circle estimates:
$$
\pi_r\ge\frac{a-C(\sqrt{a\log r}+\log r)}r,\qquad
1-\pi_r\le\frac{s+C(\sqrt{s\log r}+\log r)}r. \tag{9}
$$
These are weaker versions of known hypergraph bounds; compare the circle construction of [A. Sidorenko, *Turán numbers of $r$-graphs on $r+1$ vertices*](https://www.sciencedirect.com/science/article/abs/pii/S0095895624000558), and [J. Yang and X. Zhu, *Near-optimal Turán densities of $r$-graphs on $r+1$ vertices*](https://arxiv.org/abs/2608.18924). Here is an elementary proof. Give the vertices independent uniform labels $x_i$ on the unit circle, and take an independent common uniform shift $b$. Select an $r$-set if $b+\sum x_i$ modulo one lies in a fixed arc of length $v$, and every arc of that length contains at most $a$ of its labels. If $k$ deletions of a parent were selected, their deleted labels would lie in a single arc of length $v$ and each selected child would contain $k-1>a$ of them. Thus the density is at least $v$ times the probability of the arc condition.

For the first estimate take $v=(a-C_0(\sqrt{a\log r}+\log r))/r$, unless nonpositive when the estimate is automatic. A bad arc can be moved to start at a label, so its probability is at most $r\Pr(\mathrm{Bin}(r-1,v)\ge a)$. For the second take $1-v=(s+C_0(\sqrt{s\log r}+\log r))/r$, unless at least one. A complementary arc with fewer than $s$ labels can be slid back to start immediately after a label without increasing its count, so failure has probability at most $r\Pr(\mathrm{Bin}(r-1,1-v)\le s-1)$. Endpoint coincidences have probability zero. The binomial Chernoff inequalities give both bounds $\le r^{-3}$ for $C_0$ sufficiently large: in the first case the gap from the mean is at least $C_0\sqrt{a\log r}$ and in the second it is at least $d=C_0(\sqrt{s\log r}+\log r)$ with mean at most $s+d$. Enlarging $C$ absorbs this error.

## 2. Prime powers and weighted layers

Write $\Omega(n)=\sum_p v_p(n)$ and let
$$
B_r=\sum_{\substack{n\le N\\\Omega(n)=r}}1/n.
$$
An exact construction is
$$
H_k(N)\ge\sum_{r\ge0}\pi_r B_r,\qquad
D_k(N)\le\sum_{r\ge0}(1-\pi_r)B_r. \tag{10}
$$
Encode $n$ by the set of occurrence tokens $(p,j)$, $1\le j\le v_p(n)$. For each layer $r$ separately, randomly inject all tokens needed up to $N^2$ into the vertices of a sufficiently large admissible $r$-graph of density at least $\pi_r$; select $n$ when its image is an edge. Padding the graph size before choosing the extremizer allows all tokens to fit. Any $k$ solutions of (20) for the same $t$ would lie in layer $\Omega(t)-1$ and be obtained by deleting distinct tokens $(p,v_p(t))$ from one parent. This contradicts admissibility. Each $n$ is selected with probability at least $\pi_{\Omega(n)}$, so averaging proves (10).

For the upper comparison use the middle primes
$$
\mathcal P=\{p:L^{10}<p\le y\},\qquad y=N^{1/L^{10}},\qquad S=\sum_{p\in\mathcal P}1/p=L+O(\log L).
$$
Here and below we use the elementary Mertens estimates for primes $\sum_{p\le z}1/p=\log\log z+O(1)$ and $\sum_{p\le z}(\log p)/p=O(\log z)$. Call $m$ a core if no prime of $\mathcal P$ divides $m$, and put $M(X)=\sum_{m\le X,\ m\text{ core}}1/m$. For $U=N^{1-2/L^9}$, we have
$$
M(X)e^S/\log N=1+O(L^{-9})\qquad (X=N,U). \tag{11}
$$
In fact, inclusion-exclusion gives $M(X)=\sum_d \mu(d)B(\lfloor X/d\rfloor)/d$ over squarefree products $d$ of primes in $\mathcal P$ (and $B(0)=0$). Discarding products of more than $20L$ primes incurs error at most
$$
(1+\log N)\sum_{j>20L}\frac{S^j}{j!}=O(e^{-10L}).
$$
For the others $d\le y^{20L}$ and $B(\lfloor X/d\rfloor)=\log(X/d)+\gamma+O(d/X)$, so the aggregate replacement error is $O(y^{20L}/X)$. Extending the replaced main terms back to all products costs $O(e^{-10L})$ by the same tail estimate with a factor $1+j$, using $j!\ge(j/e)^j$. The product evaluation is
$$
M(X)=\prod_{p\in\mathcal P}(1-1/p)
\left(\log X+\gamma+\sum_{p\in\mathcal P}\frac{\log p}{p-1}\right)+O(e^{-10L}).
$$
This gives (11) since the last sum is $O(\log y)$ and $\sum_{p\in\mathcal P}p^{-2}=O(L^{-10})$.

Fix an admissible arithmetic set $A$, a core $m$, and $r\ge0$. The $r$-sets $E\subseteq\mathcal P$ for which $m\prod_{p\in E}p\in A$ form an admissible $r$-graph: take $t$ to be $m$ times a parent product. By (7) their total reciprocal weight, excluding $1/m$, is at most $\pi_r S^r/r!$. Numbers divisible by $p^2$ for some $p\in\mathcal P$ cost $O(L^{-10}\log N)$ in total, so
$$
H_k(N)/\log N\le (1+O(L^{-9}))\mathbb E\pi_{R_S}+O(L^{-10}). \tag{12}
$$

For a lower estimate on the **omitted** mass, count only cores $m\le U$ and $r\le2L$. Now every $r$-set of $\mathcal P$ yields a product within the cutoff. All such $r$-sets together have weight at least $(1-O(L^{-10}))S^r/r!$, by the union bound on collisions in $r$ draws with weights $1/(pS)$. For $r\ge k-1$, (8) gives $1-\pi_r\ge1/r$, so the omitted weight is at least $(1-O(L^{-9}))(1-\pi_r)S^r/r!$; below this range the asserted lower bound is zero. Each product has a unique core and set of middle primes in this count. Thus
$$
D_k(N)/\log N\ge (1-O(L^{-9}))
\sum_{r\le2L}(1-\pi_r)\Pr(R_S=r). \tag{13}
$$
In particular, (13) loses no additive error on rare layers.

## 3. Local harmonic estimates

For $|r-L|=o(L/\log L)$ set $\eta_r=(|r-L|+\log L)\log L/L$. Uniformly there,
$$
B_r/\log N\le (1+O(\eta_r))\Pr(R=r),\qquad
\Pr(R_S=r)=(1+O(\eta_r))\Pr(R=r). \tag{14}
$$
For the second comparison, take logarithms of $e^{L-S}(S/L)^r$ and use $S=L+O(\log L)$. For the first, drop only the joint product cutoff, retaining $m\le N$ for the core. The series counting the middle-prime part with multiplicity is
$$
\prod_{p\in\mathcal P}(1-z/p)^{-1}
=e^{Sz}G(z),\qquad
G(z)=\exp\left(\sum_{p\in\mathcal P}\sum_{j\ge2}\frac{z^j}{jp^j}\right).
$$
The coefficients of $G$ are nonnegative and $G(z)=1+O(L^{-10})$ for real $0\le z\le3/2$. In the coefficient of degree $r$, after factoring out $S^r/r!$, every additional degree $i$ beyond the exponential has factor $(r)_i/S^i\le(r/S)^i$, with $(r)_i$ the falling factorial. Therefore at $z=r/S$,
$$
B_r\le \frac{S^r}{r!} G(z)\sum_{m\le N,\ m\text{ core}}\frac{z^{\Omega(m)}}m .
$$
For $z\le1$ the last sum is at most $M(N)$. For $1\le z\le3/2$ write $z^{\Omega(m)}=\sum_{d\mid m}g(d)$ with nonnegative multiplicative $g$ given by $g(p^j)=(z-1)z^{j-1}$ for $j\ge1$. The sum is bounded by
$$
M(N)\prod_{p\le N,\ p\notin\mathcal P}\left(1+\frac{z-1}{p-z}\right)
\le M(N)\exp(O((z-1)\log L)).
$$
Indeed the excluded primes have total reciprocal mass $O(\log L)$. Applying (11) and the second comparison proves (14).

For $0\le W=o(L)$,
$$
\sum_{|r-L|>W}B_r/\log N\ll e^{-W^2/(3L)}. \tag{15}
$$
Use $\sum_r B_r z^r\le\prod_{p\le N}(1-z/p)^{-1}=\exp(zL+O(1))$ for $1/2\le z\le3/2$, and Markov's inequality at $z=1\pm W/L$. The same bound holds for $R$ by its exponential moment, and for $R_S$ with $3$ replaced by $4$ when $W\gg\sqrt L$.

## 4. Proof of the transfer and order estimates

Use $W=20\sqrt{L\log L}$. By (15) the tails for all three laws are $O(L^{-20})$. Equations (12) and (14) give the upper side of (1). For a uniform relative estimate on $H_k$ itself we next give a direct lower comparison.

Choose an integer $J=\lceil100\log L\rceil$. For the same core sum as in (14),
$$
\sum_{\substack{m\le U,\ m\text{ core}\\\Omega(m)>J}}1/m
\le (3/2)^{-J} M(U)
\prod_{p\le N,\ p\notin\mathcal P}\left(1+\frac{1/2}{p-3/2}\right)
\ll L^{-15}M(U).
$$
Indeed the logarithm of the product is at most $\tfrac12(L-S)+O(1)\le 6\log L$ eventually, by Mertens and the specified cutoffs. Restrict the first bound of (10) to cores with $m\le U,\Omega(m)\le J$ and squarefree middle products of degree $r\le2L$. Monotonicity gives $\pi_{r+\Omega(m)}\ge\pi_{r+J}$. As in (13) we obtain
$$
H_k(N)/\log N\ge (1-O(L^{-9}))\sum_{r\le2L}\pi_{r+J}\Pr(R_S=r).
$$
For $|j-L|\le W$, $\Pr(R_S=j-J)/\Pr(R=j)=1+O((\log L)^{3/2}/\sqrt L)$ by (14) and $J$ consecutive Poisson ratios. Keeping just those $j$ suffices. The polynomially tiny additive errors here and in the upper bound are negligible relative to $\mathbb E\pi_R\gg L^{-2}$ from (8). This proves (1).

For fixed $k$, monotonicity and the same Poisson concentration sandwich $L\mathbb E\pi_R$ between $L\pi_{\lceil L+W\rceil}-o(1)$ and $L\pi_{\lfloor L-W\rfloor}+o(1)$. As $L$ runs through $\log\log N$, the two rounded arguments each hit every sufficiently large integer, since they eventually increase by at most one at each step. Their ratios to $L$ tend to one, and $r\pi_r$ is bounded by (8). This proves (2). The same concentration applied to (8), (9) yields (5), using $\pi_r=1$ if $k>r+1$. The quoted uniform lower bound of Pikhurko–Yang–Zhu is $\pi_r\ge(1/(2e)-o(1))(k-2)/r$ for $3\le k\le r+1$, improved to $(1/e-o(1))/r$ at $k=3$; this gives (6) and the stated fixed-three bounds.

## 5. Proof of the transition law

Let $j=k-1$, $W=20(|k-L|+\sqrt{L\log L})=o(L/\log L)$. Stirling's formula gives $\Pr(R=j)\gg L^{-1/2}\exp(-2(j-L)^2/L)$ in this range. The errors beyond $|r-L|\le W$ in (15) and its Poisson versions are $o(\Pr(R=j)/L)$, negligible even against the single active contribution $(1-\pi_j)\Pr(R=j)\ge\Pr(R=j)/j$. Therefore (10), (13), (14) prove the first equivalence in (3).

Set $T=\mathbb E[(R-k+2)_+]$, $q=\Pr(R\ge j)$. Then $T/q\gg\log L$ in the stronger sense $(T/q)/\log L\to\infty$. Indeed for $j\le L$ the central limit theorem gives $T\gg\sqrt L$. For $j>L$, put
$$
b=\left\lfloor\min\{\sqrt L,L/(j-L+1)\}\right\rfloor.
$$
For $0\le i\le b$, $\Pr(R=j+i)\gg\Pr(R=j)$ by the consecutive ratios, since $\sum_{\ell=1}^i(j-L+\ell)/L=O(1)$. Also $q\ll b\Pr(R=j)$: for $j-L\ge\sqrt L$ sum a geometric series, and otherwise use Stirling's lower bound at $j$. Thus $T/q\gg b$ and $b/\log L\to\infty$.

On the central window $r/L=1+o(1)$, equations (8), (9) place $r(1-\pi_r)$ between $s_r=(r-k+2)_+$ and $s_r+C(\sqrt{s_r\log r}+\log r)\mathbf1_{r\ge j}$. The expected correction is $O(\sqrt{Tq\log L}+q\log L)=o(T)$ by Cauchy–Schwarz. The tail contribution to $T$ is negligible as well, by (15) for $R$, Cauchy–Schwarz and $\mathbb E(R+2)^2=O(L^2)$ with the chosen large constant in $W$. This proves (3).

The central normal form follows by convergence in distribution and uniform integrability of $(R-L)/\sqrt L$ (bounded second moments). For (4), let $h=k-L$ as stated. For $i\ge0$,
$$
\frac{\Pr(R=j+i)}{\Pr(R=j)}=\prod_{\ell=1}^i\frac{L}{j+\ell}.
$$
For $ih/L$ in a bounded interval this is $(1+o(1))e^{-ih/L}$ uniformly, since $i^2/L=o(1)$ and $ih^2/L^2=o(1)$ there. For all $i$ it is at most $e^{-ih/(2L)}$ eventually. Summing with weights $i+1$ and using the Riemann integral $\int_0^\infty x e^{-x}\,dx=1$ gives $T\sim\Pr(R=j)(L/h)^2$, as claimed.

## 6. The exceptional case $k=2$

Here $H_2(N)\to C_2<\infty$ monotonically, and $C_2$ is effectively approximable by the finite extrema. In an admissible set, for each $m$ at most one prime $p$ has $mp$ in the set: two such primes $p,q$ would give $t=mpq$. Assign each $a>1$ to $m=a/P^+(a)$ with $P^+$ the largest prime factor. Each $m$ occurs at most once and for $m>1$ the contribution is at most $1/(mP^+(m))$. This majorant is summable since
$$
\sum_{m>1}\frac1{mP^+(m)}=\sum_p\frac1{p(p-1)}
\prod_{q<p}(1-1/q)^{-1}\ll\sum_p\frac{\log p}{p^2}<\infty.
$$
More explicitly, on restricting any larger admissible set to $[1,N]$, the discarded terms from $m<\sqrt N$ have weight $\le N^{-1/2}$. In the remaining majorant the terms with $P^+(m)>Y=\exp(\sqrt{\log N})$ are $O((\log Y)/Y)$. Those with $P^+(m)\le Y$ contribute at most
$$
N^{-\sigma/2}\prod_{p\le Y}(1-p^{\sigma-1})^{-1}
\ll N^{-\sigma/2}(\log Y)^{O(1)},\qquad \sigma=1/\log Y,
$$
using $p^\sigma\le e$ and Mertens. Thus $C_2-H_2(N)\ll e^{-c\sqrt{\log N}}$ for some $c>0$. No closed form for $C_2$ is asserted.
