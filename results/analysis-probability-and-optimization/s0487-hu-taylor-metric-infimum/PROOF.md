# The Hu–Taylor infimum for arbitrary finite-packing-dimensional metric spaces

Research manuscript, 18 December 2026.

## 1. Statement and exact source

Write $\overline d_P$ for ordinary (upper) packing dimension, $\overline d_B,\underline d_B$ for upper and lower box dimension, and $d_{\to P}$ for directed lower packing dimension. On products use the max metric. For every **nonempty metric space** $X$ with $\overline d_P(X)<\infty$,
\[
 \boxed{\quad d_{\to P}(X)=
 \inf_{\substack{Z\ne\varnothing\\ \overline d_P(Z)<\infty}}
    [\,\overline d_P(X\times Z)-\overline d_P(Z)\,]. \quad}
\tag{1}
\]
The infimum is unchanged if $Z$ is required to be compact ultrametric. It need not be attained by *any* finite-packing-dimensional metric partner, even for compact ultrametric $X$. More precisely, for every $0<d<p<\infty$ we give a compact ultrametric $X$ with $d_{\to P}(X)=d$ and $\overline d_P(X)=p$ such that, for every finite $q\ge0$,
\[
 \min_{\overline d_P(Z)=q,\ Z\ne\varnothing}\overline d_P(X\times Z)
     = \min_{d/p\le x\le1}\max\{q+d/x,\ p+qx\}
     =:L_{d,p}(q)>d+q.
\tag{2}
\]
The minimum at each fixed $q$ is achieved by a compact ultrametric partner. The right side of (1) still equals $d$ because $L_{d,p}(q)-q\to d$ as $q\to\infty$.

Equation (1) gives a negative answer to [Zindulka, *Packing measures and dimensions on cartesian products*, Question 6.7](https://mat.fsv.cvut.cz/zindulka/papers/product.pdf#page=19), Publ. Mat. 57 (2013), 393–420, [DOI 10.5565/PUBLMAT_57213_06](https://doi.org/10.5565/PUBLMAT_57213_06). Its [Corollary 4.5(i)](https://mat.fsv.cvut.cz/zindulka/papers/product.pdf#page=14) proves the lower bound for arbitrary metric factors. [Theorem 5.5](https://mat.fsv.cvut.cz/zindulka/papers/product.pdf#page=17) gives attainment by a Euclidean compact factor under finite countably stable Assouad dimension. Our upper bound works without that geometry by increasing the packing dimension of the partner as accuracy improves. Statement (2) separates general infimum equality from that earlier attainment theorem. Searches on the exact question and on extensions of the Assouad hypothesis did not locate this arbitrary-metric result or the nonattainment example.

We use the definitions in [Zindulka, §4](https://mat.fsv.cvut.cz/zindulka/papers/product.pdf#page=13):
\[
 \overline d_P(X)=\inf_{X=\bigcup_i E_i}\sup_i\overline d_B(E_i),
 \qquad
 d_{\to P}(X)=\inf_{E_i\uparrow X}\sup_i\underline d_B(E_i).
\tag{3}
\]
Either the minimum number $N_r$ of closed radius-$r$ balls covering a set or the maximal cardinal $C_r$ of a strictly $r$-separated set gives the box dimensions by the limsup or liminf of $\log N_{e^{-t}}/t$ or $\log C_{e^{-t}}/t$. One may use intrinsic centers with the same dimension by changing radii by a factor two. Sets of finite upper box dimension are totally bounded; in particular every space of finite packing dimension is separable by (3). Closures do not change either box dimension: the strict finite separation inequalities persist when approximating centers from the set, so $C_r(E)=C_r(\overline E)$. Two inequalities used below are
\[
 N_r(A\times B)\le N_r(A)N_r(B),\qquad C_r(A\times B)\ge C_r(A)C_r(B),
\tag{4}
\]
using product covers and products of separated subsets, respectively.

## 2. Arbitrary-space equality via early branching

Put $d=d_{\to P}(X)$ and $p=\overline d_P(X)$, so $0\le d\le p<\infty$. For any $\epsilon>0$ use (3) first to choose a nested exhaustion with lower box dimensions at most $d+\epsilon$, and separately a countable cover with upper box dimensions at most $p+\epsilon$. Take cumulative finite unions of the second cover, then intersect the two exhaustions term by term. The result is an increasing exhaustion $X_i$ with
\[
 \underline d_B(X_i)\le d+\epsilon,\qquad \overline d_B(X_i)\le p+\epsilon .
\tag{5}
\]
Empty initial terms can be omitted. For each $k$ choose $t_k$ arbitrarily large with $\log N_{e^{-t_k}}(X_k)\le(d+2\epsilon)t_k$. Fix $0<\eta<1$, set $b_k=(1-\eta)t_k$, and use the freedom in choosing each $t_k$ to make $b_{k+1}>t_k+2$ and $b_{k+1}-b_k\to\infty$. Take a finite $J>0$ with $J\eta\ge p+2\epsilon$. Increasing the $t_k$ further within the available subsequences, ensure that $B_{k-1}\le e^{J b_k}/2$, where $B_0=1$ and $B_k=B_{k-1}\lfloor e^{J b_k}/B_{k-1}\rfloor$. Thus $m_k=B_k/B_{k-1}\ge2$ is integral and
\[
                      \tfrac12e^{J b_k}\le B_k\le e^{J b_k}.
\tag{6}
\]

Let $Z=\prod_k\{1,\ldots,m_k\}$ have distance $e^{-b_k}$ when the first unequal coordinate is $k$. This is compact, since the coordinate product is compact and these cylinders generate its metric topology. For $b_k<t\le b_{k+1}$, radius-$e^{-t}$ balls are exactly the cylinders of length $k$, so $N_{e^{-t}}(Z)=B_k$. The upper box dimension equals $J$ by (6), using times $b_k+1$ for the lower bound. Every nonempty cylinder has the same upper box dimension because its counts at sufficiently fine levels are $B_k$ divided by a constant. Any countable cover of $Z$ has a member whose closure contains a cylinder, by Baire; (3) gives $\overline d_P(Z)=J$.

For fixed $i$, when $k\ge i$ and $b_k<t\le t_k$, monotonicity and $X_i\subset X_k$ yield
\[
 \frac{\log N_{e^{-t}}(X_i\times Z)}t
 \le J+\frac{(d+2\epsilon)t_k}t
 \le J+\frac{d+2\epsilon}{1-\eta}.
\]
When $t_k<t\le b_{k+1}$ and $t$ is large, use the upper box estimate in (5) for the fixed $X_i$ and (6):
\[
 \frac{\log N_{e^{-t}}(X_i\times Z)}t
 \le p+2\epsilon+\frac{J b_k}t
 \le p+2\epsilon+J(1-\eta)\le J .
\]
Together these intervals cover all large times. Hence (3) for the cover by $X_i\times Z$ gives $\overline d_P(X\times Z)-J\le(d+2\epsilon)/(1-\eta)$. Let $\epsilon,\eta\downarrow0$ and use the cited product lower bound to obtain (1). The key is that the $Z$ jump takes place *before* the good $X$ scale and can decay proportionally after it, with $J$ large but finite.

## 3. Sharp nonattainment, even allowing every metric partner

Fix $0<d<p$. Let $T_k=T_0(p/d)^k$ with $T_0$ sufficiently large. Build a compact homogeneous ultrametric $X$ by the method in §2, with jumps at $T_k$ and level products $A_k$ satisfying $\log A_k=pT_k+O(1)$. This is possible by the same floor construction, since the gaps $T_k-T_{k-1}$ grow, and one may start with $T_0$ large enough that the ratios to round are at least two. Thus
\[
   \log C_{e^{-t}}(X)=p T_k+O(1)
       \quad\text{for }T_k<t\le T_{k+1}.
\tag{7}
\]
Every nonempty cylinder $U$ has (7) with an $O_U(1)$ term, as fixed level prefixes cost a constant factor. The lower box dimension is $d$, and the upper box dimension is $p$, for $X$ and for each such cylinder. Any countable cover has a member whose closure contains a cylinder; with (3) this proves $d_{\to P}(X)=d$ and $\overline d_P(X)=p$.

Let $Z$ be any nonempty metric space of finite packing dimension $q$. When $q=0$, inclusion of a copy of $X$ gives the lower bound $p=L_{d,p}(0)$, achieved by a singleton partner. Suppose $q>0$. If $\overline d_P(X\times Z)<S<\infty$, cover the product by countably many sets $A_i$ of upper box dimension at most $S$ and close them relative to $X\times Z$. For fixed $z\in Z$ the slices of the $A_i$ are a countable closed cover of compact $X$, so some slice contains a nonempty cylinder $U$. For each pair $(i,U)$ put
\[
 Z_{i,U}=\{z\in Z: U\times\{z\}\subset A_i\}.
\]
The family is countable, covers $Z$, and $\overline d_B(U\times Z_{i,U})\le S$. By (3), for every $0<q'<q$ there are $i,U$ with $\overline d_B(Z_{i,U})>q'$. At arbitrarily large times $t$, $\log C_{e^{-t}}(Z_{i,U})\ge q't$. For each such $t$, choose $k$ with $T_k<t\le T_{k+1}$ and write $x=t/T_{k+1}\in[d/p,1]$. Equation (7) and (4) give normalized product count at least $q'+d/x+o(1)$ at time $t$. At the second time $T_{k+1}+1$, use monotonicity of the $Z_{i,U}$ counts and the new $X$ jump to get a normalized count at least $p+q'x+o(1)$. These two diverging sequences of times therefore imply
\[
 S\ \ge\ \min_{d/p\le x\le1}\max\{q'+d/x,\ p+q'x\}.
\]
The formula is continuous in $q'$ (uniform Lipschitz control on the compact $x$ interval), so let $q'\uparrow q$ and then take the infimum over $S$. If the product has infinite packing dimension the lower bound is immediate.

For $q>0$ the minimum occurs at the unique interior crossing of the two terms: the first is strictly decreasing in $x$, the second strictly increasing, with the order reversed between the endpoints. Choose this $x$ and construct a compact homogeneous ultrametric $Z$ with jumps at $b_k=xT_{k+1}$ and products with logarithm $qb_k+O(1)$, ignoring finitely many initial $k$ if required for floor rounding. The jumps interleave as $T_k<b_k<T_{k+1}$. Immediately after an $X$ jump the sum of the normalized box-count exponents is asymptotic to $p+qx$; immediately after a $Z$ jump it is asymptotic to $q+d/x$. Between jumps the unnormalized log counts are constant and the time denominator grows, so the upper box dimension of the product is at most the maximum of these two values by (4). The packing dimension is at most this upper box dimension and the preceding lower bound gives equality; $\overline d_P(Z)=q$ by the cylinder/Baire argument. This proves the fixed-$q$ minimum (2).

For each $x<1$ the term $q+d/x$ is strictly greater than $q+d$, while for $x=1$ the term $p+q$ is strictly greater. Compactness of the interval makes the minimum strictly greater than $q+d$ for finite $q$. To see convergence of the gap to $d$, for sufficiently large $q$ take $x=1-(p-d)/q$, which is admissible. Then $p+qx=q+d$ and $d/x\to d$, proving the limit. Thus (1) can genuinely be an unattained infimum once the finite Assouad hypothesis is dropped.
