# The crossing deficit of a random tanglegram

A tanglegram consists of two rooted full binary trees, left and right, together with a bijection of their $n$ leaves, up to isomorphism preserving the two sides. In a layout each tree is given a plane order. The number of crossings is the number of inversions between the resulting leaf orders under the bijection. Let $C_n$ denote the minimum over layouts for a uniform tanglegram. Define the deficit
$$
 D_n=\frac12\binom n2-C_n.
$$
This is nonnegative by reversal. [Czabarka, Székely and Wagner (2016), Theorem 12](https://arxiv.org/abs/1601.07149) proved order $n^2$ for the crossing number with high probability and in expectation. They explicitly left the constant aside. We obtain the constant, the first correction in expectation and a limit law.

Let $\mathcal A_1,\mathcal A_2$ be independent copies of the area under a standard Brownian excursion on $[0,1]$. With natural logarithms,
$$
 \frac{D_n}{n^{3/2}\log n}\ \Longrightarrow\
       \frac{\mathcal A_1+\mathcal A_2}{\pi\sqrt3},
 \qquad
 \mathbf E C_n=\frac12\binom n2-
      \left(\frac1{\sqrt{6\pi}}+o(1)\right)n^{3/2}\log n.           \tag{1}
$$
In particular $C_n/n^2\to1/4$ in probability. The same results hold for two independent uniform plane full binary trees with an independent uniform matching. We first prove (1) in this plane model, using $N=n^{3/2}\log n$.

## 1. Signs and sizes

At each internal node choose a sign specifying the order of its two children. Write $a_u\le b_u$ for the child leaf counts on the left, taking the smaller child first in the reference order, with arbitrary tie breaking. Use $c_v\le d_v$ on the right. Form the two-by-two matrix of counts of matching edges between children of $u$ and children of $v$, and write $M_{uv}$ for its determinant. A pair of edges has unique lowest common ancestors on the two sides, and for each such pair of ancestors the determinant counts agreements minus disagreements in the reference order. Thus
$$
                  2D_n=\max_{x,y}\sum_{u,v}x_u y_v M_{uv},         \tag{2}
$$
where the maximum ranges over independent signs. This switching description is standard, see also [the extremal crossing problem](https://arxiv.org/abs/2307.04309).

We record estimates for one random plane tree. Write $K_l=\binom{2l}l/(l+1)$ for the Catalan numbers. The expected count of nodes with child sizes $a\le b$ is
$$
 (2-\mathbf1_{a=b})(n-a-b+1) K_{n-a-b}K_{a-1}K_{b-1}/K_{n-1},     \tag{3}
$$
by contracting the node to a marked leaf. Use dyadic intervals $[s,2s)$ and $[A,2A)$ for $a,b$ with $s,A$ powers of two. The expected count $U_{s,A}$ in that rectangle satisfies
$$
            \mathbf E U_{s,A}\ll n/\sqrt{sA}.                     \tag{4}
$$
Indeed (3) is $O(n^{3/2}/((ab)^{3/2}\sqrt{n-a-b+1}))$. For $A\le n/8$ sum directly. For larger $A$ sum the inverse square root over $b$ first, at cost $O(\sqrt n)$.

## 2. Interactions of small splits

Fix $0<\delta<1/4$. Call a node small if its smaller child has at most $\delta n$ leaves, and large otherwise. Each tree has at most $1/\delta$ large nodes, by counting branch points in the subtree of nodes with more than $\delta n$ descendant leaves. For sets $I,J$ of left and right nodes put
$$
             Z(I,J)=\max_{x,y}\left|\sum_{u\in I,v\in J}x_uy_v M_{uv}\right|.
$$
Use $F_L,F_R$ for small nodes and $G_L,G_R$ for large nodes. The key estimates are
$$
 \mathbf E Z(F_L,F_R)\ll\delta^{1/4} N+n^{3/2}+n\log^4 n,
 \qquad \mathbf E Z(G_L,G_R)\ll_\delta n^{3/2}.                    \tag{5}
$$
Constants in the first estimate are absolute.

For the matching $\pi$ let $f_u$ be $b_u$ on the first child, $-a_u$ on the second and zero outside, with $g_v$ defined on the right in the same manner. Expand the determinant around its conditional mean **matrix** given the trees. The mean matrix has rank one, the linear term is
$$
                \frac1n\sum_i f_u(i)g_v(\pi(i)),
$$
and the remainder is a determinant of centered entries. By the hypergeometric variance bound for each entry (at most its mean) and Cauchy–Schwarz, the conditional expected absolute remainder is at most $2\sqrt{a_u b_u c_v d_v}/n$. By (4) and independence of the trees, the unconditional sum of these bounds is $O(n\log^4 n)$. The second assertion of (5) follows also directly from the expansion, since a fixed linear term has standard deviation $O(n^{3/2})$ by the variance formula for a random permutation sum, or by exposing the permutation with transposition differences $O(n)$.

Here is an elementary permutation estimate used for the first assertion. Suppose $m$ arrays of real entries $h_{ij}$ have entry bounds $|h_{ij}|\le H$ and $n^{-1}\sum_{ij}|h_{ij}|\le V$. The expected maximum absolute centered permutation sum is
$$
               O\big(\sqrt{HV\log(2m)}+H\log(2m)\big).            \tag{6}
$$
To verify this it suffices to split into positive and negative parts and scale to $H=1$. For a nonnegative array write $W=\sum_i h_{i,\pi(i)}$ with mean $\mu$, and obtain $W'$ by swapping the images at two independent uniform indices. Then $\mathbf E(W-W'\mid\pi)=2(W-\mu)/n$ and $\mathbf E((W-W')^2\mid\pi)\le 4(W+\mu)/n$, by bounding the square of a difference of two sums in $[0,2]$ by twice their sum. Exchangeability and $|e^s-e^t|\le |s-t|(e^s+e^t)/2$ give, for $L(z)=\mathbf E e^{z(W-\mu)}$,
$$
              |L'(z)|\le |z|(L'(z)+2\mu L(z)).
$$
Thus $\log L(z)\le C\mu z^2$ for $|z|\le1/2$. Apply the exponential maximum bound to both signs and optimize $|z|\le1/2$, giving (6).

Group the small-small pairs by the dyadic scales of their smaller children. First consider the half where the left scale $s$ is at most the right scale. Fix $s$ and the major child scales $A,B$ on the left and right. Take all small left nodes with these left scales, numbering $U$, and all small right nodes with major scale $B$ and minor scale at least $s$, numbering $V_0$. Write $T=\sum c_v$ over these right nodes. By summing (4) geometrically,
$$
 \mathbf E U\ll n/\sqrt{sA},\quad
 \mathbf E V_0\ll n/\sqrt{sB},\quad
 \mathbf E T\ll n\sqrt{\delta n/B}.                               \tag{7}
$$
For any signs, $f=\sum x_u f_u$ and $g=\sum y_v g_v$ over these groups satisfy
$$
 \|f\|_\infty\le 4A,\quad \|g\|_\infty\le4B,\qquad
 \|f\|_1\ll UsA,\quad \|g\|_1\ll TB.
$$
In fact the sibling subtrees along a leaf's ancestral line are disjoint, and the highest node of the selected scale contains fewer than $4A$ or $4B$ leaves. Each function has sum zero.

Apply (6) conditionally on the trees to $h_{ij}=f(i)g(j)/n$ over at most $2^{U+V_0}$ choices. For nonempty groups the resulting bound is
$$
 C\frac{AB}{n^{3/2}}\left(\sqrt{s}\,U\sqrt{T}
                     +\sqrt{sU}\sqrt{V_0 T}\right)
                 +C\frac{AB}{n}(U+V_0).
$$
Empty groups contribute zero. By independence and Cauchy–Schwarz, (7) bounds its expectation by
$$
 C(\delta n)^{1/4}\left(A^{1/2}B^{3/4}+A^{3/4}B^{1/2}\right)
       +\frac C{\sqrt{s}}\left(A^{1/2}B+AB^{1/2}\right).
$$
Sum geometrically over $A,B\le n$. There are $O(\log n)$ choices for $s$ and $\sum_s s^{-1/2}=O(1)$. The other half with strict reverse inequality works by exchanging sides, yielding (5).

## 3. Separating the two optimizations

For $a\le b$, write $p(a,b)$ for the expected absolute difference between the two numbers of differently colored pairs in forward and reverse order in a uniform word of $a$ red and $b$ blue letters. Set
$$
          Q(L)=\sum_{u}p(a_u,b_u),\qquad Q(R)=\sum_{v}p(c_v,d_v).
$$
We claim
$$
                \mathbf E|2D_n-Q(L)-Q(R)|=o(N).                   \tag{8}
$$

Fix the two trees and the signs on the large nodes. Give all small nodes reference signs as a temporary completion on either side. Approximate the bilinear objective in (2) by the sum of

* the contribution from small left nodes against all right nodes, using the temporary completion on the right,
* the contribution from small right nodes against all left nodes, using the temporary completion on the left.

For any actual small signs the error is bounded by $3Z(F_L,F_R)+Z(G_L,G_R)$. The two new terms can be optimized separately over their respective small signs. For fixed right signs, the optimum of the first term is a sum of absolute row scores, with conditional expectation $\sum_{u\in F_L}p(a_u,b_u)$ by uniformity of the matching. The second term has the analogous property. Each optimum changes by $O(n)$ under any transposition since only pairs involving the two changed leaves can contribute to the difference, uniformly over layouts. Hence the conditional mean absolute deviation of each optimum is $O(n^{3/2})$ by the martingale revealing matched leaves (different next choices couple by one transposition). Taking the maximum over the at most $2^{2/\delta}$ large sign choices still gives $O_\delta(n^{3/2})$ mean absolute deviation from the sum of these conditional expectations.

Uniformly for $a\le b$,
$$
 p(a,b)\ll b\sqrt a,\qquad
 p(a,b)/(b\sqrt a)\to\sqrt{2/(3\pi)}
             \quad(a\to\infty,\ a/b\to0).                         \tag{9}
$$
Indeed generate the word by ordering independent uniform marks. Given the red marks $U_i$, the signed score has conditional mean $b\sum_{i\le a}(1-2U_i)$ up to sign, and residual second moment at most $ba^2$ by independence of the blue marks. Apply the ordinary central limit theorem with second moment control. In particular restoring the large nodes to the conditional expectations costs only $O_\delta(n^{3/2})$. Equation (5), followed by $\delta\downarrow0$, proves (8).

## 4. A tree functional

In one of the trees let $P$ denote the external path length, the sum of the depths of the leaves, equal to the sum of descendant leaf counts $k$ over the internal nodes. We show
$$
 \mathbf E\left| Q-\frac{\sqrt{2/(3\pi)}}{2\sqrt\pi}(\log n)P\right|
                     =o(N).                                       \tag{10}
$$
For a uniform plane tree with $k$ leaves let $a\le b$ be the child sizes at the root and $m(k)=\mathbf E p(a,b)$. The split probability for $a<k/2$ is $2K_{a-1}K_{k-a-1}/K_{k-1}$, halved for the middle tie. This is $O(a^{-3/2})$ everywhere and asymptotic to $a^{-3/2}/(2\sqrt\pi)$ when $a\to\infty$ and $a/k\to0$. Consequently (9) gives
$$
 m(k)\sim \gamma k\log k,\qquad
 \gamma=\frac{\sqrt{2/(3\pi)}}{2\sqrt\pi},\qquad
 \mathbf E[p(a,b)^2]\ll k^{5/2}.
$$
For the equivalent one may sum first over $J\le a\le k/J$ and then let $J\to\infty$, the complementary contribution being $O(k\log(2J))$.

Expose the root splits recursively with each node size known when exposed. The remaining trees are independent uniform plane trees at their respective sizes. Hence the contributions $p(a,b)-m(k)$ are martingale differences. By (4), for every fixed $\beta>1/2$,
$$
 \mathbf E\sum_{\rm nodes} k^\beta\ll_\beta n^{\beta+1/2}.
$$
Indeed $k<4A$ on each rectangle and the dyadic sum of $1/\sqrt s$ is bounded. The total martingale difference therefore has second moment $O(n^3)$. The same dyadic summation gives $\mathbf E\sum k\log(n/k)=O(n^{3/2})$. Thus replacing $m(k)$ by $\gamma k\log k$ and then by $\gamma k\log n$ costs $o(N)$ in first moment, proving (10).

For completeness, the standard conditioned Galton–Watson height process limit gives
$$
                 P/n^{3/2}\ \Longrightarrow\ 2\sqrt2\,\mathcal A,
                 \qquad
                 \mathbf E P\sim \sqrt\pi\, n^{3/2}.              \tag{11}
$$
Indeed the offspring law with masses $1/2$ at zero and two has variance one and conditioning on $2n-1$ vertices gives the uniform plane model. The preorder depths divided by $\sqrt{2n-1}$ converge as a rescaled path to twice a standard excursion, by the classical finite variance theorem (see [Le Gall, Random trees and applications, Theorem 1.15 and the complete binary example following it](https://arxiv.org/abs/math/0511515)). Integrating gives total path length divided by $(2n-1)^{3/2}$ converging to $2\mathcal A$. External minus internal path length equals $2(n-1)$ by induction, giving the factor in (11). The expectation follows directly. With $T(z)=\sum_{n\ge1}K_{n-1}z^n=z+T(z)^2$, the generating function for summed external path lengths is
$$
 \frac{zT'(z)-z}{1-2T(z)}
        =\frac z{1-4z}-\frac z{\sqrt{1-4z}},
$$
by the additive toll $k$ for every split. Extract coefficients and divide by $K_{n-1}$.

Combining (8), (10) and (11) gives (1) in the plane model.

## 5. Removing plane weights

We include this step because the law of the two trees alone does not determine the law of the matching. Use $\mathbf E_0$ for the plane model. Forgetting the embeddings, the uniform tanglegram law arises by weighting triples by the order $W$ of the tanglegram automorphism group, since each object has $2^{2n-2}/W$ plane representations. By [Konvalinka and Wagner, equation (2), Theorems 1 and 8](https://arxiv.org/abs/1512.01168),
$$
 \mathbf E_0 W=e^{1/8}(1+O(n^{-1})),
$$
and after weighting the pair of unordered tree shapes has total variation distance $O(n^{-1/2})$ from its original law.

Let $K$ count cherries matched to cherries, where a cherry consists of sibling leaves. Then $W\ge 2^K$. We have
$$
                     \mathbf E_0(W-2^K)=O(1/n).                    \tag{12}
$$
Indeed if the trees have $c_1,c_2$ cherries then
$$
 \mathbf E_0\left[\binom Kk\mid L,R\right]
    =\frac{2^k}{k!}\frac{(c_1)_k(c_2)_k}{(n)_{2k}},
 \qquad k\le n/2,
$$
using falling factorials. For either independent count $c$, contraction gives $\mathbf E_0 c=(n-1)K_{n-2}/K_{n-1}\ge n/4$. Thus $\mathbf E_0(c)_k/n^k\ge4^{-k}-k^2/n$, by Jensen and $c^k-(c)_k\le\binom{k}2 n^{k-1}$ for $k\ge2$. Squaring the nonnegative lower estimate (or replacing it by zero when negative), and using $(n)_{2k}\le n^{2k}$, gives $\mathbf E_0 2^K\ge e^{1/8}-O(1/n)$ on summing. This proves (12).

Consequently normalized weighting by $2^K$ instead of $W$ costs $O(1/n)$ in total variation. Given the trees, the new matching law is a mixture obtained by designating $k$ matched cherries and their pairings and orientations, and conditioning a uniform matching accordingly. This follows by expanding $2^K=\sum_k\binom Kk$. The conditional expected $k$ is bounded absolutely since $(c_1)_k(c_2)_k/(n)_{2k}\le1$ by pairing denominator factors, and the zero term in the expansion is one. For each specification couple with a uniform matching by successively imposing the $2k$ required images through swaps. Each swap preserves conditional uniformity on the remaining images and changes $C_n$ by $O(n)$. This costs $O(n)$ in expected absolute difference.

Finally the marginal law of the unordered trees under this latter weighting differs from the original by $O(n^{-1/2})$ in total variation by (12) and Theorem 1 above. Replacing the trees after returning to a uniform matching thus costs $O(n^{3/2})$ in expected absolute difference under a maximal coupling, since the crossing number is bounded by $n^2$ and the law with uniform matching depends only on the unordered shapes. Together these costs are $o(N)$, proving (1) for uniform tanglegrams.
