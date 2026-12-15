# The exact uniform cutset threshold in truncated Boolean lattices

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r041.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

A cutset of the Boolean lattice on $[n]$ restricted to ranks $m$ through $l$ meets every full chain of these ranks. Write $g_n(m,l)$ for the least possible maximum number of cutset elements on any rank. Put $\Delta_n(k)=\binom nk-\binom n{k-1}$, using zero outside the binomial range.

**Theorem.** For each fixed $m$ and all sufficiently large $n$, simultaneously for $m\le l\le n-m$, put $c=l-m+1$. Then
$$
 g_n(m,l)=
 \begin{cases}
 \displaystyle\sum_{j\ge0}\Delta_n(m-jc),&l<n-m,\\
 \Delta_{n-1}(m),&l=n-m .
 \end{cases}
$$
This gives both formulas of [Bajnok and Shahriari, Conjecture 11](https://arxiv.org/pdf/1512.02973#page=11). Their exact per-rank counts and the budget definition above agree: the minimum rank size is $\binom nm$, a cutset at rank $m$ attains that budget, and any smaller budget can be padded on every rank. Every maximal chain in the restricted lattice extends to one in the full lattice and conversely arises by restriction.

## Prior work and scope

The cases $c\le3$ are [Bajnok and Shahriari, Theorem 1](https://arxiv.org/pdf/1512.02973#page=2) and [Bajnok, Theorem 4](https://arxiv.org/pdf/1512.02978#page=3). The former paper's Corollary 3 also handles $m=1$. The proof below passes from those cases to every fixed $m$, with a threshold for $n$ independent of $l$. The [width proof](width.md) gives Bajnok's Conjecture 3 and the part of his Conjecture 1 with $l<n-m$. The conjectured **width** lower bound at the symmetric endpoint is not asserted; the exact **uniform profile** there is part of the theorem. Bajnok's Theorem 5 already gives the width upper bound for $l\ge 2m$.

**Priority caveat.** A follow-up to the [source notes](PRIOR.md) recovered the [publisher's abstract of Shahriari's 2002 survey](https://www.sciencedirect.com/science/article/abs/pii/S1571065304001039). It discusses both width and rank profiles but states no precise threshold. Its full text has not been checked, so priority remains unresolved.

The case $m=0$ is immediate. Assume $m\ge1$.

## Colex growth

A rank-$k$ set is blocked if no chain from rank $m$ to it avoids the chosen cutset. With a budget $w$ per rank, the maximum blocked sizes follow the recursion
$$
 B_m=w,\qquad B_{k+1}=\min\{\tbinom n{k+1},\,P_k(B_k)+w\},
$$
where $P_k(b)$ counts $(k+1)$-sets whose $k$-subsets are all among the first $b$ sets in colex order. We use $w\le\binom nm$. Indeed the Kruskal–Katona theorem maximizes this clique count on a colex initial segment, and those cliques themselves form an initial segment. So placing each new deletion budget immediately after the already blocked initial segment attains the recursion. This is the canonical cutset criterion of [Bajnok–Shahriari, §2](https://arxiv.org/pdf/1512.02973#page=3), who credit Daykin and subsequent corrections. A cutset exists iff $B_l=\binom nl$.

Recall the binomial expansion rule. If $b=\sum_{j=0}^{k-1}\binom{u_j}{k-j}$ with $u_0>\cdots>u_{k-1}\ge1$ and $u_0<n$, then
$$
 P_k(b)=\sum_{j=0}^{k-1}\binom{u_j}{k+1-j},\qquad P_k(b+1)-P_k(b)=u_{k-1}.
$$
Indeed the next $k$-set has decreasing entries $u_j+1$. Each set contributes to $P_k$ its minimum minus one, by adjoining a smaller element to obtain a clique with that last face. Grouping by first differing entry gives the two formulas. The first formula holds also for shorter binomial expansions with omitted terms at the end.

## A formal series lemma

For $c\ge4$ and $1\le d<c$ let $F_d=(1-x^d)/(1-x^c)$. There are strictly increasing positive integers $b_0,b_1,\ldots$ depending on $c,d$ such that
$$
                  F_d=\sum_{j\ge0}\frac{x^j}{(1+x)^{b_j}}.       \tag{1}
$$
The same holds for $1-x^d$, since through any fixed degree the series agrees with $F_d$ for sufficiently large $c$ and the construction below is coefficientwise.

Put $y=x/(1+x)$, start at $h=1-(1-y)F_d$, and iterate
$$
   a=[y]h,\qquad h\longleftarrow\frac{1-(1-h)/(1-y)^a}{y}.
$$
The new constant term is zero. If all the successive integers $a_0,a_1,\ldots$ are nonnegative then iterating $1-h=(1-y)^a(1-yh_{\rm new})$ gives (1) with $b_j=j+\sum_{i=0}^j a_i$. Initially $a_0\ge1$.

Write $[t]=1+x+\cdots+x^{t-1}$. Initially $h=(x+x^d[c-d]/[c])/(1+x)$. For $d\ge2$ the first step has $a=1$, followed by $d-2$ steps with $a=0$. This gives
$$
 h=xG/[c],\qquad G=(1+x)^{d-1}[c-d].
$$
For $d=1$ the first step has $a=2$ and gives this same expression with $d$ replaced by 2. Once $h=xG/[c]$, the recursion takes $a=G(0)$ and replaces $G$ by
$$
  \frac{1+x}{x^2}\left(x(1+x)^a G-((1+x)^a-1)[c]\right).       \tag{2}
$$
At the first such step $a=1$ and the new polynomial is $(1+x)((1+x)^d[c-d]-[c])/x$. It coefficientwise dominates $2[c-1]$. Indeed the interior coefficients of $(1+x)^d[c-d]$ are at least three, since for $d\ge3$ each includes an interior binomial coefficient and for $d=2$ the other factor has length at least two.

This domination persists. Suppose $G\ge 2[c-1]$ coefficientwise. For $k\ge2$, writing $C_i=\binom ai$, the coefficient of $x^k$ inside the parentheses in (2) is at least
$$
 a C_{k-1}+2\sum_{i=k-c+1}^{k-2} C_i
            -\sum_{i=\max(1,k-c+1)}^k C_i
 \ \ge\ (a-1)C_{k-1}-C_k+\sum_{i=k-c+1}^{k-2}C_i\ge0.
$$
Here $a\ge2$ and $C_k\le(a-1)C_{k-1}$ for $k\ge2$. For $2\le k\le c-1$ the original lower bound includes two copies of $C_0$ with neither subtracted, so is at least two. The constant and linear terms vanish. Multiplication by $(1+x)/x^2$ proves the invariant, hence the lemma.

## Every fixed number of ranks

Write $[F]_k=[x^k]\,(1+x)^n F$. For fixed $k\ge1$ and any series (1), with $n$ sufficiently large, $[F]_k-1$ has binomial expansion $u_j=n-b_j$ for $0\le j<k$. Thus
$$
 P_k([F]_k-1)=[F]_{k+1}-(n-b_k)-1,\qquad
 P_k([F]_k)=[F]_{k+1}+b_k-b_{k-1}-1 .
$$
In particular the former is strictly smaller than $[F]_{k+1}$ and the latter is at least $[F]_{k+1}$.

Set $w=[F_1]_m=\sum_{j\ge0}\Delta_n(m-jc)$. At rank $k=m+t$ use the benchmark $[F_{t+1}]_k$, with $F_c=1$. The benchmark lies between one and the rank size for large $n$, directly from the first nonconstant term $-x^{t+1}$ when $t+1<c$. Since $F_{t+2}-F_{t+1}=x^{t+1}F_1$, its contribution on rank $k+1$ is exactly $w$. Consequently budget $w$ gives blocked size at least the benchmark by induction. Budget $w-1$ stays strictly below it. The last benchmark is the full rank size. This proves the claimed formula for fixed $c$.

## Extending to the penultimate endpoint

A stronger estimate on the surviving tail after a bounded number of steps allows $l$ to vary. Take $w=\Delta_n(m)-1$. For $t\ge0$ fixed put $F=1-x^{t+1}$ and let $G_t$ denote just the first $m$ summands of its expansion (1). We claim
$$
             B_{m+t}\le [G_t]_{m+t}+o(n^t).                     \tag{3}
$$
At $t=0$ equality holds. To pass to the next rank, raising the first $m$ binomial terms gives $[G_t]_{m+t+1}$. For $t>0$, any excess $e=o(n^t)$ over these terms contributes at most $P_t(e)=o(n^{t+1})$ more. Indeed the remaining terms of the binomial expansion begin at lower index $t$, since the next available upper index is $n-O(1)$ and $e=o(n^t)$. Also if $e>0$ its largest binomial top index $u$ satisfies $u=o(n)$, so $P_t(e)\le ue$. The step from $t=0$ uses no excess.

The series $G_t$ agrees with $1-x^{t+1}-x^m$ through degree $m$. Therefore $G_{t+1}-G_t$ agrees with $x^{t+1}(1-x)$ through that degree. At rank $m+t+1$ the latter term contributes $\Delta_n(m)$, and the higher-order remainder contributes only $O(n^t)$. This proves (3).

Take $t=m+2$, $k=m+t=2m+2$. Then (3) leaves at least $(1+o(1))n^t/t!$ sets unblocked at rank $k$. In the canonical colex construction the surviving tail therefore includes every $k$-set containing the largest $m+1$ elements, since there are only $\binom{n-m-1}{m+1}$ of them and they form a final segment. To block by rank $n-m-1$, the remaining deletions would have to meet every chain above this star. After removing the fixed $m+1$ elements this gives a cutset on $N=n-m-1$ coordinates from rank $m+1$ to $N-(m+1)$, with budget $w$. This is impossible, even by a union bound. A random full chain meets those deletions with probability at most
$$
       w\left(2/\tbinom N{m+1}+N/\tbinom N{m+2}\right)=O(1/n).
$$
The fixed-height result at $l=2m$ and monotonicity now prove the entire range $2m\le l\le n-m-1$.

## The symmetric endpoint

[Bajnok–Shahriari, Proposition 7](https://arxiv.org/pdf/1512.02973#page=8) (the complementary copy construction) gives $g_n(m,n-m)\le g_{n-1}(m,2m)=\Delta_{n-1}(m)$ for large $n$. Suppose a budget one smaller works. Run the canonical colex construction on $[n]$. Through rank $n-m-2$ the construction on $[n-1]$ has not blocked all sets, by the penultimate result just proved. Consequently the construction on $[n]$ has used only sets avoiding $n$ through these ranks. Indeed these sets come first in colex, and the already blocked cliques cannot contain $n$ if every blocked face avoids it.

Thus the last two ranks alone must cut all chains containing $n$ throughout. Removing $n$ and complementing in $[n-1]$ gives a two-rank cutset from $m$ to $m+1$, requiring budget $\binom{n-2}m$ by Bajnok–Shahriari Theorem 1. This exceeds $\Delta_{n-1}(m)-1$, a contradiction.

See also [the width result](width.md), [the proportional profile](../r072-proportional-cutsets/PROOF.md) and [the source notes](PRIOR.md).
