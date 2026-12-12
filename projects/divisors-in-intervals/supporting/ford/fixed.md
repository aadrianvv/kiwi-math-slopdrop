# Eliminating the integrals at every fixed power

Here is a finite rule for the order of $H_r(z^u,y,z)$, for **every** fixed $r\ge1$ and real $u\ge2$, with $y$ sufficiently large and $y^{10}\le z$. The output is a finite sum of monomials in
$$
      y,\qquad Y=\log y,\qquad \log Y,\qquad K=\log(\log z/Y),
$$
divided by $\log z$ for the normalized count. The exponents of $y$ are rational and all other powers are integers. The list depends only on $r$ and on **whether $u=2$ or $u>2$**. Comparison constants can depend on $u,r$. For uniformity as $u\downarrow2$ use the [integral theorem](../../p11b-long-intervals.md) instead.

For the overlap of the higher-power rule with de la Bretèche (2008) at large $x$, see the [detailed comparison](PRIORITY.md).

## The large-prime rule

Use the notation of the integral theorem. Start with $B=(\log Y)^{1+v_2(r)}$. For each $1\le D\le T\le r$ add the following terms, evaluating $A_{T,D}(y)$ by the small-prime rule below.

* If $u=2$, for every $j\ge1$ and unordered list $E$ of integers at least two with $j+\sum E\le r$ and $2^j R_E T-D=r$, add
$$
                     A_{T,D}(y)\,W_E K^j.
$$
* If $u>2$, whenever $h=(r+D)/T$ is an integer at least two, add
$$
                     A_{T,D}(y)\, K^{v_2(h)} .
$$

Write $F$ for the resulting sum. Then
$$
                  H_r(z^u,y,z)\asymp_{r,u}\frac{z^u}{\log z}\,F.   \tag{1}
$$

To prove this, first suppose $K$ is sufficiently large in terms of $r,u$. At $u=2$ the volume integral $V$ requires total weight at most one, so $h(s)=2^k$ and this region gives mass $\asymp_r K^k$, by allowing each weight up to $1/(2k)$. In the slice $U$ the total is two, so complementary subsets give $h(s)=2^{k-1}$ almost everywhere, and the mass is at most $K^{k-1}$. The case $k=1$ gives no slice. Thus each slice is bounded by an already included volume term.

For $u>2$, fix a value $h_0$ of $h(s)$ and put $j=v_2(h_0)$. Both the volume and the slice with this value have mass $O_r(K^j)$. In fact if the number of integrated coordinates is at most $j$ this is immediate. Otherwise let $t$ be the $(j+1)$st smallest integrated coordinate. The part with $t\ge1/(4r)$ satisfies the bound since only $j$ coordinates can be smaller. Below this threshold a subset of the remaining coordinates must have sum in $(1-(j+1)t,1]$. Otherwise grouping by those remaining coordinates makes the count divisible by $2^{j+1}$. In the slice, if the subset uses the dependent coordinate, its complement among the ordinary coordinates has sum in $[u-1,u-1+(j+1)t)$. Thus in either case some ordinary coordinate strictly larger than $t$ is bounded below by $1/(2r)$ and, after fixing the others, restricted to an interval of length $O_r(t)$. Indeed the first $j+1$ small coordinates together have sum at most $1/4$. The $j$ smallest coordinates cost at most $K^j$. On $2^{-l-1}<t\le2^{-l}$ the $t$ coordinate has bounded mass, and integrating the restricted coordinate and all other larger ones costs $O_r(2^{-l}(1+l)^r)$. Summation proves the bound.

Any repeated-prime factor $R_E$ may now be absorbed into $h=R_E h_0$, since $W_E\le1$ and $v_2(h)\ge j$. Conversely, for each required $h$ take $E$ empty. Write $h=2^j h'$ with $h'$ odd. Use the [subset construction](criterion.md) with $h'$ subsets below one and total strictly below $u-1$, with fixed margins. It uses $\lceil\log_2 h'\rceil$ coordinates (the list is empty for $h'=1$). Allow them to vary in fixed small open intervals. Adjoin $j$ further coordinates between $\rho$ and a sufficiently small fixed constant. They multiply the count by $2^j$ and give a factor $\gg_{r,u} K^j$. The number of positions is $\lceil\log_2 h\rceil\le h-1\le r$, since $(h-1)T\le r$. Thus $V$ attains the claimed order.

Finally, if $K$ is bounded in terms of $r,u$, each added term is $O_{r,u}(B)$ by the regular pair estimate in the integral theorem, since $T$ and $D$ cannot both be divisible by $2^{1+v_2(r)}$. Ford's fixed-power bounds apply and give (1).

## The small-prime rule

For each exponent pattern with $s$ positions in the [mass formula](mass.md), subdivide the unit cube in variables $v_i=t_i/Y$ by the hyperplanes $c\cdot v=1$ in that formula. Use the full-dimensional cells with the required count $D$, taking their closures for triangulation. Triangulate each into full-dimensional rational simplices, for instance by recursively coning from face barycenters. Write
$$
                     b(v)=\sum_i(f_i-1)v_i .
$$
For each simplex, let $m$ be the minimum of $b$ on its vertices. Let the vertices attaining $m$ span a face of dimension $d$ and let $q$ coordinates vanish identically on this face. For **each ordering** $w_0,\ldots,w_d$ of its vertices compute
$$
    n_i=\#\{j:(w_0)_j=\cdots=(w_{i-1})_j=0\}-q,\quad 1\le i\le d,
    \qquad
    \beta_i=n_i-(d+1-i).
$$
Include $\beta_{d+1}=0$ and put $M=\max_{1\le i\le d+1}\beta_i$, $p=\#\{i:\beta_i=M\}-1$. Add the monomial
$$
                  y^{-m} Y^{q-(s-d)+M}(\log Y)^p                     \tag{2}
$$
to the expression for $A_{T,D}(y)$. The empty pattern gives one when $T=D=1$.

Here is the justification. Put $\epsilon=1/Y$. After normalization, the integral on each whole cell is comparable to
$$
             \int e^{-Y b(v)}\prod_{i=1}^s\frac{dv_i}{v_i+\epsilon}.
$$
Indeed on $v_i\ge\epsilon$ the denominators are comparable to $v_i$. To recover the truncated integral from the displayed one, contract the whole cell towards a fixed interior point by a fraction $C\epsilon$ with $C$ sufficiently large. This puts all coordinates above $\epsilon$, changes each coordinate by $O(\epsilon)$, changes the exponential by a bounded factor and has Jacobian bounded away from zero.

On one simplex use barycentric coordinates. The $s-d$ coordinates of the vertices of cost greater than $m$ contribute a factor of order $Y^{-(s-d)}$ after extracting $e^{-Ym}$. More explicitly, on the region where their sum is at most $1/2$, normalize the remaining barycentric coordinates to have sum one. The Jacobian of this last change is bounded above and below by positive constants. For an upper bound ignore the positive contributions of the high-cost vertices to the denominators and integrate their exponential factors on the positive orthant. For a lower bound take each such barycentric coordinate at most $\epsilon/(2s)$ when $s>0$. There their contributions to the denominators are $O(\epsilon)$ and the extra exponential cost is bounded. The region with sum above $1/2$ is exponentially negligible even using $\epsilon^{-s}$ for the product of reciprocal denominators. The $q$ zero coordinates on the minimizing face contribute $Y^q$.

It remains to integrate on the minimizing face. Order its normalized barycentric coordinates $\lambda_0\ge\cdots\ge\lambda_d$ following the chosen order of the vertices. Each nonzero coordinate of the point on the face is comparable to the first $\lambda_i$ whose vertex has a positive entry there. The $\lambda_0$ terms are bounded away from zero. For $i\ge1$ let $a_i$ be the number of entries first appearing at $i$, so $\sum_{l=i}^d a_l=n_i$.

The remaining ordered integral is comparable to the integral of $\prod_{i=1}^d(\lambda_i+\epsilon)^{-a_i}$ over $1\ge\lambda_1\ge\cdots\ge\lambda_d\ge0$. This enlarged domain gives an upper bound and shrinking it by the constant factor $1/(2d+2)$ fits it in the true domain with $\lambda_0=1-\sum_{i\ge1}\lambda_i$, giving the reverse comparison. Use dyadic bands of indices $0\le l_1\le\cdots\le l_d\le N=\lfloor\log_2 Y\rfloor$, merging the last band with the whole tail down to zero. The integral is comparable to
$$
     \sum_{l_1\le\cdots\le l_d}2^{\sum_{i=1}^d(a_i-1)l_i}.
$$
Indeed ordering within any one band costs only a bounded factor. Increments $b_i=l_i-l_{i-1}$ with $l_0=0$ and $b_{d+1}=N-l_d$ transform this into
$$
     \sum_{b_i\ge0,\ \sum b_i=N}2^{\sum_{i=1}^{d+1}\beta_i b_i}
                  \asymp 2^{MN}(1+N)^p .
$$
For the lower bound use only maximizing positions. For the upper bound sum the geometric losses at all other positions, leaving at most $O((1+N)^p)$ choices for the tied positions. This proves (2), including $d=0$ by the empty-integral convention. It completes the finite rule.

## A bounded calculation even for variable $u$

There is also a way to evaluate the order **uniformly** without leaving any integrals. It is less simple than the fixed-power list above. Use the [uniform formula](../../p11b-long-intervals.md) with the small-prime rule (2). The following procedure computes each of $V,U$ up to constants depending only on $r$ using a bounded number of arithmetic operations, comparisons, logarithms and exponentials in the real arithmetic model. We give the details since constants degenerating with the shape of the polytopes would defeat uniformity near $u=2$.

Partition the domain in the integrated coordinates along all hyperplanes in the subset tests and triangulate the retained full-dimensional cells. The number of hyperplanes depends only on $r$. Vertices can be found by solving all independent systems of the requisite size and testing feasibility. Face barycenters and coning again suffice to triangulate, so both triangulations in this procedure have bounded size. Ignore null cells and treat dimension zero by direct evaluation.

On one simplex of dimension $n$ write $a_{ij}$ for coordinate $i$ of vertex $j$, so $\rho\le a_{ij}\le1$. Sum over the $n+1$ choices of a largest barycentric coordinate, relabeling it zero. Put $b_j=\lambda_j/\lambda_0$ for $j>0$ and $b_0=1$. The new domain is the unit cube. The Jacobian relative to the ordinary barycentric parameters is $(1+\sum_{j>0} b_j)^{-n-1}$, bounded above and below in terms of $n$. Thus the contribution is comparable to the original simplex volume times
$$
          \int_{[0,1]^n}\prod_{i=1}^n
                       (\max_{0\le j\le n} a_{ij}b_j)^{-1}\,db.
$$
This uses only the comparison of a positive sum with its largest summand. In particular no condition number enters.

Write $b_j=e^{-t_j}$ and $t_0=0$. Coordinates $t_j\ge K$ may be treated as fixed at $K$ since $a_{ij}e^{-K}\le\rho\le a_{i0}$. Split into the choices of these coordinates, integrating their exponential Jacobians from $K$ to infinity to give $e^{-K}$ each. The remaining integrand on the cube $[0,K]$ in the free coordinates, including those factors, is
$$
       \exp G(t),\qquad
       G(t)=-\sum_{j=1}^n t_j+
                    \sum_{i=1}^n\min_{0\le j\le n}(t_j-\log a_{ij}).
$$
Cut along the affine comparisons inside these minima and triangulate again, ignoring identical comparisons. On any resulting simplex of dimension $l$ with vertices $v_0,\dots,v_l$, take $G(v_0)$ maximal. Its integral is comparable to
$$
      \operatorname{vol}_l\, e^{G(v_0)}
        \prod_{j=1}^l(1+G(v_0)-G(v_j))^{-1},
$$
where the volume is that of this second simplex in the free coordinates. Indeed after pulling out the maximum exponential, integrate in the remaining barycentric parameters between the inner cube $[0,1/l]^l$ and the outer cube $[0,1]^l$ for $l>0$. Each one-dimensional integral has exactly the stated order. For $l=0$ use volume one. Sum these positive expressions, with the original simplex volume factor, over all the choices above. All comparison constants are dimension bounds, completing the uniform calculation.
