# The first transitions in the Erdős–Rothschild triangle problem

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r030.md)

Write $\gamma(n,f)$ for the minimum booksize (maximum edge codegree) among simple graphs on $n$ vertices with more than $n^2/4-fn$ edges and every edge in a triangle. See [the historical discussion](supporting/transitions/PRIOR.md) and [the fixed-deficit proof](p7a-linear-deficit.md). For $1\ll f\ll n^{2/3}$ the latter gives the square-array asymptotic $n/\sqrt{8f}$. Here $u\ll v$ means $u=o(v)$.

**Theorem.** For $f\to\infty$ the following equivalents hold.
$$
 \gamma(n,f)\sim
 \begin{cases}
 n/\sqrt{8f} & f\ll n^{2/3},\\
 n/(4\sqrt f)& n^{2/3}\ll f\ll n^{3/4},\\
 n/\sqrt{32f} & n^{3/4}\ll f\ll n^{22/29}.
 \end{cases}                                                     \tag{1}
$$
For $f\asymp n^{2/3}$, let $z>0$ be the unique solution of
$$
 \frac{f}{n^{2/3}}=F(z),\qquad
 F(z)=\min_{p\in\{1,2,\ldots,\infty\}}
        \left\{\frac{p}{8(p+1)z^2}+\frac{z}{2p}\right\},           \tag{2}
$$
using the continuous convention at infinity. Then $\gamma(n,f)\sim zn^{2/3}$. Thus the first transition itself has infinitely many pieces. The results are unchanged for a weak edge inequality.

Indeed set $c=4z^3$. Minimizing $p/(p+1)+c/p$ selects $p=1$ for $c\le1/3$, selects $p\ge2$ for $(p-1)/(p+1)\le c\le p/(p+2)$ and selects infinity for $c\ge1$, by consecutive differences. Each selected branch of $F$ has strictly negative derivative in its range. The minimum is continuous, including at the accumulation point, and ranges from infinity down to zero.

## 1. Constructions

Use two parts of nearly equal size on $n-r$ vertices with all crossing edges except specified holes. Add $r$ independent vertices, each adjacent to the two sides of one rectangle of crossing pairs. In all constructions each present crossing edge belongs to exactly one rectangle. If each point on either side of a rectangle has between one and $B$ neighbors across it, every edge is in a triangle and the booksize is at most $B$. With $M$ holes it suffices to have
$$
                    nr/2+M+1< fn .
$$

For (2), pass to a subsequence with $f/n^{2/3}\to t\in(0,\infty)$ and choose any $z'>F^{-1}(t)$, $B=\lceil z'n^{2/3}\rceil$, and any minimizer $p$ at $z'$. For infinite $p$, split each side equitably into $k=\lceil n/(2B)\rceil$ classes and use all $r=k^2$ products with no holes. This also proves the first upper bound of (1) with $B=\lceil(1+\epsilon)n/\sqrt{8f}\rceil$ for fixed $\epsilon>0$.

For finite $p$, take $k=\lceil pn/(2B)\rceil$ common labels. Partition the pairs of labels into copies of $K_{p+1}$ and $o(k^2)$ single pairs, by Rödl's approximate packing theorem for fixed block size. Use one rectangle per block, hence $r\sim k^2/(p(p+1))$. Split each side equitably among the labels. For each block take its union of classes on each side as a rectangle. Delete exactly the crossing pairs of equal label. Each crossing degree in a rectangle is at most $p\lceil n/(2k)\rceil\le B+p$ and at least one, so an additive $p$ in the book bound suffices. Here $M\sim n^2/(4k)$ and
$$
               nr/2+M\sim n^{5/3} F(z') .
$$
Let $z'$ decrease to the indicated inverse. The same construction with $p=1$ and $B=\lceil(1+\epsilon)n/(4\sqrt f)\rceil$ proves the second upper bound of (1), since $M=O(nB)=o(fn)$ in that range.

For the third upper bound, use the label graph and four-pair orbits of [Wang, Pang, Cheng, Wu and Cao, §III-B, Construction 3, Example 2 and Corollary 1](https://arxiv.org/pdf/2611.37824v1#page=13) (arXiv:2611.37824v1, submitted 27 November 2026), stated there in placement-delivery-array language. The coordinate-swap method goes back to [Alon, Moitra and Sudakov, §2.2](https://arxiv.org/abs/1111.0253). We use singleton products in the distance-two layer, which does not affect the equivalent. Let $B=\lceil(1+\epsilon)n/\sqrt{32f}\rceil$, $q=\lceil(n/(2B))^{1/3}\rceil$, and take $k=q^3$ common labels in $[q]^3$. Delete crossing pairs whose labels differ in at most one coordinate. This costs $M=O(n^2/q^2)=o(fn)$ precisely using $f\gg n^{3/4}$, where $\gg$ reverses $\ll$. On ordered label pairs differing in all three coordinates act by swapping entries in any even subset of coordinates. Each orbit consists of four pairs, and the first label of each differs from the second label of any other in just one coordinate. Thus the product of the four first classes and four second classes, meaning the product of their respective unions, contains exactly the four indicated complete blocks of present pairs. Take this rectangle per orbit and a single product for each remaining ordered pair differing in two coordinates. Then $r\sim k^2/4$, each class has size at most $B$, and the claimed bound follows. In all cases $r=o(n)$ and every class is nonempty for large $n$.

## 2. Assigning edges to rectangles

We give details common to all lower bounds. Consider a graph with booksize at most $B\asymp n/\sqrt f$ in the ranges above, allowing $B$ to be an upper estimate. Use [the bipartite core argument, §2](p7a-linear-deficit.md#2-a-bipartite-core). It gives two independent parts $A,D$ of sizes $n/2+o(n)$ and $s_0=O(f)$ exceptional vertices $S$. Writing $M$ for the number of missing crossing pairs, its equation (4) gives
$$
         M+\sum_{v\in S}(n/2-d(v))\le fn+O(f^2),                   \tag{3}
$$
where $d(v)<0.4n$ for $v\in S$. Each present crossing pair is in a triangle with some $v\in S$. Its two neighborhoods form a rectangle within which the present pairs have maximum degree at most $B$.

Discard from each part the vertices missing more than $L f$ opposite vertices, for $L\to\infty$ sufficiently slowly. Only $o(n)$ vertices are discarded. Keep the letter $M$ for the original count. For every rectangle meeting both remaining sides, both original side sizes are at most $B+Lf$, by the codegree bound with one remaining vertex on each side. Its exceptional vertex therefore has degree $o(n)$. Assign every remaining present pair to one such rectangle containing it, and denote the number of used rectangles by $r$. Then
$$
              r+2M/n\le 2f+o(f),\qquad
              \#\{\text{assigned pairs}\}=(1+o(1))n^2/4 .          \tag{4}
$$
We may always omit another $o(n^2)$ pairs from assignment. For $f\ll n^{2/3}$ take $Lf=o(B)$ and each rectangle has at most $(1+o(1))B^2$ pairs, giving the first lower bound.

## 3. Missing paths

The length-three path idea also occurs for induced matchings in [Alon, Moitra and Sudakov, Theorem 3.9](https://arxiv.org/pdf/1111.0253#page=12). Suppose now $f\ll n^{3/4}$. In the bipartite graph of holes on the remaining vertices there are at most $n(Lf)^3=o(n^2 B^2)$ walks of length three. Thus, omitting $o(n^2)$ assigned pairs, each remaining assigned pair has $o(B^2)$ such walks between its endpoints, uniformly. Use only remaining vertices in a rectangle. Write $xB,yB$ for its side sizes with $x\le y$ (interchange the parts as necessary), and $EB^2$ for its assigned count. Then $E\le x$ by the degree bound. If $E>1$, each assigned pair has at least
$$
                     (x-1)(y-2)_+ B^2
$$
missing walks, since its column misses at least $(x-1)B$ rows, each missing at least $(y-2)_+B$ columns in common with its row. Hence $E\le2+o(1)$ uniformly, proving the second lower bound of (1) via (4).

For the first transition we need a finer inequality. Take any subsequence of rectangles on which $E$ has a limit greater than one. Passing to further subsequences, now use $x,y,E$ also for the limiting quantities, with $1<E\le x\le y\le2$. Put $u=y-1$ and choose $p\ge2$ with $1/p<u\le 1/(p-1)$. We claim
$$
             E\le1+u x(1-1/p).                                     \tag{5}
$$
Join two distinct rows if they have at most $\eta B$ common holes in the rectangle, with $\eta\to0$ slowly. This graph has clique number at most $p$, since $p+1$ sets of at least $(u-o(1))B$ holes with such small overlaps would have union larger than $(1+u+o(1))B$. Its ordered edge count is at most $((1-1/p)x^2+o(1))B^2$ by Turán's theorem.

Count triples consisting of an assigned pair and another row missing its column. There are at least $(E(x-1)-o(1))B^3$. Except for $o(B^3)$ triples, the two rows are joined. Indeed each nonjoined choice contributes more than $\eta B$ length-three missing walks for the assigned pair, so choose $\eta$ vanishing sufficiently slowly. In each other row mark exactly $(u+o(1))B$ holes, using the actual number of columns minus $\lfloor B\rfloor$. For marked holes there are at most $(u+o(1))B$ choices per ordered adjacent row pair. There are at most $(x-E+o(1))B^2$ unmarked holes since assigned pairs are present, and each occurs in at most $B$ triples. Thus
$$
              E(x-1)\le u x^2(1-1/p)+x-E ,
$$
which proves (5).

Put $w=E-1$. We deduce for every fixed $c\ge0$
$$
    \frac1E+c\frac{x+y-2}{2}\ \ge       \min_{j\in\{1,2,\ldots,\infty\}}
             \left(\frac j{j+1}+\frac c j\right)=:K(c).             \tag{6}
$$
Choose $h\ge2$ with $A_0=1/h\le w\le 1/(h-1)=B_0$. Since $w\le u$, choose $h\ge p$. Hence $ux\ge w(1+B_0)$ by (5), and
$$
  \frac{x+y-2}{2}\ge
   \frac{w+w(1+B_0)/(1+w)}2
   =w+\frac{w(B_0-w)}{2(1+w)}
   \ge w+\frac{(w-A_0)(B_0-w)}{1+w}=:v .
$$
Here $x-1+w(1+B_0)/x$ is increasing for $x\ge1+w$, and $w\le B_0\le2A_0$. The point $(v,1/(1+w))$ lies on the segment joining $(A_0,1/(1+A_0))$ and $(B_0,1/(1+B_0))$ by direct substitution. This proves (6).

For $f\asymp n^{2/3}$ take subsequences with $B/n^{2/3}\to z>0$, $f/n^{2/3}\to t$. Put $c=4z^3$. For each assigned pair $i,j$ write $D_{ij}=(m_i+m_j)/(2B)$ with $m_i,m_j$ the original opposite missing degrees. Each $D_{ij}$ is at least $(x+y-2)/2$ for its actual rectangle. Thus per rectangle
$$
             B^2+c\sum_{ij\ \mathrm{assigned}}D_{ij}
                    \ge K(c) EB^2-o(B^2)
$$
uniformly, by (6) and subsequences, using $K(c)\le1$ if the limiting $E\le1$. Over all rectangles the sum of $D_{ij}$ is at most $(1+o(1))nM/(2B)$. Since $c\sim4B^3/n^2$, (4) gives
$$
         (2f+o(f))B^2\ge (K(c)-o(1))n^2/4 .
$$
This says $t\ge F(z)$ and proves (2).

## 4. Five pairs and an entropy bound

To prove the third lower bound of (1), we can take $B$ to be any fixed positive multiple of $n/\sqrt f$ strictly below the proposed equivalent. If (4) holds, then for some fixed $\epsilon>0$ the rectangles with at least $(4+\epsilon)B^2$ assigned pairs together contain $\Omega(n^2)$ assigned pairs. Otherwise the others alone must account for $(1+o(1))n^2/4$ pairs, impossible by (4) for small enough $\epsilon$.

Choose such a large rectangle at random with probability proportional to its assigned count. Sample five of its assigned pairs $(X_i,Y_i)$ independently and uniformly with replacement, and condition on
$$
                  X_i Y_j\text{ missing whenever }i<j.             \tag{7}
$$
This event has probability bounded below by a positive constant. When choosing the $j$th pair, each earlier row excludes at most $B$ columns and each excluded column contains at most $B$ assigned pairs. No bound on the sizes of the two sides is needed.

For a set $U$ of sampled variables let
$$
        R(U)=\mathcal H(U)-|U|\log B,\qquad
        m=\log(n/B),\quad s=\log(f/B),
$$
using joint Shannon entropy $\mathcal H$ in the conditioned law. This set function is submodular. Write variables together for their union. We have
$$
 R(X_iY_i)=2m+O(1),\qquad R(X_i)=R(Y_i)+O(1)=m+O(1),\qquad
 R(X_iY_j)\le m+s+O(1)\quad(i<j).                                   \tag{8}
$$
Indeed, before conditioning each pair is uniform over $\Omega(n^2)$ choices and conditioning costs a bounded factor in point probabilities. There are $M=O(nf)$ holes.

We only use monotonicity of $R$ in the following restricted form. If neither member of pair $i$ occurs in $U$, then
$$
             R(UX_i)\ge R(U)-O(1),
             \qquad R(UY_i)\ge R(U)-O(1).                            \tag{9}
$$
To see this, condition further on the rectangle and all other sampled pairs. Before imposing (7) each point probability of either endpoint is at most $B/((4+\epsilon)B^2)$. Given this further information, imposing (7) increases the bound by at most $1/P$ where $P$ is the conditional probability of (7) in the original sample. Thus the entropy is at least $\log B+\log P$ under this further conditioning. In the conditioned law the expectation of $-\log P$ is bounded, since $-P\log P$ is bounded and (7) has probability bounded below. Removing the further conditioning only increases conditional entropy.

Let $U=X_1X_2$ and $V=Y_4Y_5$. By (9), $R(UY_2)\ge R(X_2Y_2)-O(1)$, while submodularity gives $R(UY_2)\le R(U)+R(X_1Y_2)-R(X_1)$. Thus
$$
                     R(U),R(V)\ge2m-s-O(1),
$$
using $X_4$ for the second bound. For $j=3,4,5$ we have
$$
                  R(UY_j)\le R(X_1Y_j)+R(X_2Y_j)-R(Y_j)
                              \le m+2s+O(1),
$$
and likewise $R(VX_3)\le m+2s+O(1)$. Submodularity now gives
$$
 \begin{aligned}
 R(UV)&\le R(UY_4)+R(UY_5)-R(U)\le5s+O(1),\\
 R(UVX_3Y_3)&\le R(UV)+[R(UY_3)-R(U)]+[R(VX_3)-R(V)]\\
       &\le 11s-2m+O(1).
 \end{aligned}
$$
The left side of the second bound is at least $2m-O(1)$ by (9) applied four times to enlarge $X_3Y_3$. Thus $4m\le11s+O(1)$, requiring $22\log n\le29\log f+O(1)$, a contradiction.

The same argument also gives, throughout $1\ll f\ll n$,
$$
            \gamma(n,f)=\Omega\left(\min\{n/\sqrt f,(n/f)^{18/7}\}\right).
$$
Indeed it suffices to treat a booksize $B\le n/(20\sqrt f)$, for which the rectangle reduction still applies since it only needs $B=o(n)$. Use rectangles with at least $D=n^2/(20f)$ assigned pairs. They account for $\Omega(n^2)$ pairs by (4), and $D\ge20B^2$, so (7) again has probability bounded below. In the entropy calculation replace the subtraction $\log B$ by $\log(D/B)$ per variable and put $m=\log(nB/D)$, $s=\log(fB/D)$. The proof of (9) works with this subtraction because either endpoint now has point probabilities at most $B/D$ before imposing (7) given the rectangle. All other steps are identical. Therefore $4\log(nB/D)\le11\log(fB/D)+O(1)$, yielding $7\log B\ge18\log(n/f)-O(1)$.

## 5. A consequence for dense bipartite induced matchings

[Alon, Moitra and Sudakov, Theorem 3.9](https://arxiv.org/pdf/1111.0253#page=12) give $\Omega(r^{2/3}N^{4/3})$ missing pairs in a bipartite graph on parts of size $N$ whose edges partition into induced matchings of size $r\ge3$. For $r\ge5$ the five-pair calculation improves this to
$$
                     \Omega(r^{7/11} N^{15/11}).
$$
It suffices that $\Omega(N^2)$ edges belong to the edge-disjoint induced matchings, each of size at least $r$. Indeed choose one matching with probability proportional to size and sample five independent uniform edges in it. The event (7) holds exactly when they are distinct, with probability bounded below since $r\ge5$. Either endpoint before conditioning is uniform on at least $r$ points given its matching. Thus take $\log r$ as the subtraction per variable in (9), $m=\log(N/r)$, $s=\log(M/(Nr))$ where $M$ counts missing pairs. The argument (8)–(9) gives $4m\le11s+O(1)$ as claimed.

The exponent $4/3$ for fixed matching size four is attained in order by the earlier construction of [Wang, Pang, Cheng, Wu and Cao, §III-B, Construction 3, Example 2 and Corollary 1](https://arxiv.org/pdf/2611.37824v1#page=13), at $m=3,w=2$ and equal alphabet sizes. Their array partitions all present crossing pairs into induced four-matchings and has $q^3(3q-2)$ missing pairs for parts of size $q^3$. This example illustrates the preceding comparison; the fixed-four order is not claimed as new. This discussion concerns bipartite graphs and counts only missing crossing pairs.

The [larger sample argument](supporting/transitions/ENTROPY.md) gives further improvements for both problems. See also the [historical notes](supporting/transitions/PRIOR.md).
