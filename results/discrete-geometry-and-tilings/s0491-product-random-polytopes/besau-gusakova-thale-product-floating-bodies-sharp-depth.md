# Sharp product halfspace depth and random hulls in products of convex bodies

Besau–Gusakova–Thäle [Conjecture 5.1, §5 p.33](https://arxiv.org/pdf/2411.19163#page=33) asks for the same orders of all expected face counts and the expected missing volume for a uniform random hull in a product of twice differentiable positively curved convex bodies as in the dimension-matched product of balls. We prove it, allowing arbitrary factors of positive generalized affine surface area and not assuming uniform curvature, continuous second derivatives or volume equality. The key is a global sharp comparison of halfspace depths for *all* convex products; no cap-by-cap smooth approximation is needed.

For a convex body \(L\) write \(\delta_L(x)\) for its probability halfspace depth under its uniform law, the least relative volume of a cap by a closed halfspace containing \(x\). Let \(K=\prod_{i=1}^m K_i\), with \(d_i=\dim K_i\ge1\) and \(d=\sum d_i\). Then for every \(x=(x_i)\in K\)
\[
 \prod_i\delta_{K_i}(x_i)\ \le\ \delta_K(x)\
 \le\ C_{\boldsymbol d}\prod_i\delta_{K_i}(x_i),\qquad
 C_{\boldsymbol d}=\frac{d^d}{d!}\prod_i\frac{d_i!}{d_i^{d_i}}.             \tag{1}
\]
The right constant is attained by products of simplices at points sufficiently near a vertex along the specified diagonal below.

## 1. Product depth

For the lower bound in (1), any halfspace through \(x\) has inequality \(\sum_i u_i\cdot(y_i-x_i)\ge0\). It contains the product of the one-block halfspaces \(u_i\cdot(y_i-x_i)\ge0\), interpreting a zero block as the whole factor. Each has probability at least \(\delta_{K_i}(x_i)\), and a cap containing \(x\) can be tightened through \(x\). This proves the bound. If a coordinate is on the boundary, both sides of (1) vanish by a supporting hyperplane in that block, so assume all coordinates interior.

Choose for each block a minimizing cap through \(x_i\); the minimum is attained by continuity in the compact normal sphere, since hyperplanes have zero volume. In its outward normal \(v_i\), write \(D_i(y_i)=h_{K_i}(v_i)-v_i\cdot y_i\), \(g_i=D_i(x_i)>0\), and \(F_i(r)=\Pr(D_i\le r)\). Thus \(F_i(g_i)=\delta_{K_i}(x_i)\). By Brunn–Minkowski, \(F_i^{1/d_i}\) is concave on \(r\ge0\) (the cap at interpolated height contains the interpolated cap bodies). It vanishes at zero and is strictly increasing until the full directional width, which exceeds \(g_i\). A supporting slope \(b_i\) at \(g_i\) therefore obeys \(0<b_i g_i\le F_i(g_i)^{1/d_i}\). With \(\lambda_i=b_i g_i/F_i(g_i)^{1/d_i}\in(0,1]\), we get
\[
  \frac{F_i(r)}{F_i(g_i)}
    \le \big[1+\lambda_i(r/g_i-1)\big]^{d_i},\qquad r\ge0.
\]
Let \(z_i=1+\lambda_i(D_i/g_i-1)\ge0\), and divide its law by \(F_i(g_i)\). The resulting measure has cumulative distribution at most \(z^{d_i}\) for \(z\ge0\), including \(z<1-\lambda_i\). The joint halfspace \(\sum_i d_i z_i\le d\) passes through \(x\). Its probability, after division by \(\prod_i F_i(g_i)\), is no greater than the integral over the same simplex of \(\prod_i d_i z_i^{d_i-1} dz_i\). Indeed, a cumulative-distribution upper bound bounds integrals of every nonnegative nonincreasing bounded-support function, by layer cake; apply successively in the separate coordinates of the downward-closed simplex. Its Dirichlet integral, after scaling \(z_i\) by \(d_i\), is \(C_{\boldsymbol d}\). This proves (1).

For sharpness let each \(K_i\) be the standard \(d_i\)-simplex in the positive orthant and \(x_i=\varepsilon(1,\ldots,1)\). We show simultaneously for a factor and the full product, in its ambient dimension \(k\), that the least **absolute** cap volume is \((k\varepsilon)^k/k!\) when \(\varepsilon\) is small. Each body contains \([0,c]^k\) for some \(c>0\), and is in the positive orthant. The positive equal-coefficient normal gives this exact cap already, since it is contained in the cube. Normalize a minimizing cap \(\{a\cdot y\le\varepsilon\sum_j a_j\}\) by \(\max_j |a_j|=1\). Along any sequence \(\varepsilon\downarrow0\), no limit \(a\) has a negative coordinate: otherwise a small open subset of the cube lies strictly below the limiting plane and the cap has positive volume uniformly. Thus every limit is nonnegative, with sum at least one, so for small \(\varepsilon\) the threshold is at least \(\varepsilon/2\). If any \(|a_j|\) tended to zero, the cap would contain the box with other coordinates in \([0,\varepsilon/(4k)]\), and coordinate \(j\) in \([0,\min(c,\varepsilon/(4|a_j|))]\), interpreting zero as an infinite quotient. Its volume divided by \(\varepsilon^k\) would tend to infinity, contradicting the equal-coefficient cap. Consequently all coefficients are positive and bounded below for sufficiently small \(\varepsilon\). The whole orthant cap is then inside the cube, and its volume is \((\varepsilon\sum a_j)^k/(k!\prod a_j)\ge(k\varepsilon)^k/k!\) by AM–GM. Dividing by each host body's volume cancels in the ratio of product depth to product of depths and proves equality with the right side of (1).

## 2. Wet-tail composition and the exact conjecture

Let \(Y_i\) be independent uniform points of \(K_i\). More generally assume their depth-distribution tails have orders
\[
 \Pr(\delta_{K_i}(Y_i)\le t)\asymp t^{\alpha_i}(1+\log(1/t))^{r_i}
 \quad(t\downarrow0),\qquad\alpha_i>0,\ r_i\ge0 .
\]
Then the wet part of \(K\), in relative volume, has order
\[
 \Pr(\delta_K(Y)\le t)\asymp t^\alpha(1+\log(1/t))^r,\quad
 \alpha=\min_i\alpha_i,\qquad
 r=\sum_{i:\alpha_i=\alpha}(r_i+1)-1.                    \tag{2}
\]
To see this using only the two-sided factor orders, set \(Z_i=-\log\delta_{K_i}(Y_i)\). For a sufficiently large fixed mesh \(L\), each bin \([kL,(k+1)L)\) for all large \(k\) has probability comparable to \(e^{-L\alpha_i k}(1+k)^{r_i}\): subtract the tail at \((k+1)L\) from that at \(kL\), choosing \(L\) so the second bound is at most half the first for large \(k\). The upper bound on a bin holds for every \(k\ge0\) by enlarging a constant. For the critical factors \(\alpha_i=\alpha\), the convolution over total bin index \(N\) has order \(e^{-L\alpha N}(1+N)^r\). The upper bound counts at most \(O((1+N)^{h-1})\) compositions for \(h\) critical factors; the lower restricts to indices each a fixed positive fraction of \(N\), giving the matching polynomial. Summing \(N\) above threshold does not change order. Noncritical factors have a finite moment at \(\alpha\), and conditioning on their sum \(W\ge0\) bounds the tail above by \(C e^{-\alpha z}(1+z)^r\mathbb E e^{\alpha W}\); for \(W>z\) this bound still majorizes the conditional probability one. They do not reduce the lower bound. Passing between the integer-bin sums and \(\sum Z_i\) introduces only a bounded threshold displacement. Finally (1) compares the joint depth with the product and also causes just a bounded shift. This proves (2).

The [Schütt–Werner floating body theorem, Theorem 1 and (12)–(13)](https://case.edu/artsci/math/werner/publications/ConvFloatB.pdf#page=3) gives \(\Pr(\delta_{K_i}(Y_i)\le t)\sim c_i t^{2/(d_i+1)}\) with \(c_i>0\) for any convex factor of positive generalized affine surface area. Using a strict rather than weak depth comparison makes no volume difference for small \(t\), as a floating body's boundary has measure zero (a fixed interior ball has depth bounded below); one could equally sandwich at two nearby levels. In dimension one the tail is \(2t\) for \(0<t<1/2\). Pointwise twice differentiability and positive Gaussian curvature as in the conjecture imply positive generalized affine surface area; no uniform bounds on its values are required. 
Put \(D_*=\max_i d_i\) and \(h=\#\{i:d_i=D_*\}\). Then the product wet part has order \(t^{2/(D_*+1)}(\log(1/t))^{h-1}\). Apply [Bárány–Larman 1988, Theorem 1](https://doi.org/10.1112/S0025579300015266) for the expected missing volume and [Bárány 1989, Theorem 1](https://www.renyi.hu/~barany/cikkek/34.pdf#page=3) for all the expected face counts, equivalently (1.5)–(1.6) of the BGT paper. For the uniform \(n\)-point hull \(P_n\),
\[
 \mathbb E |K\setminus P_n|\asymp n^{-2/(D_*+1)}(\log n)^{h-1},\qquad
 \mathbb E f_j(P_n)\asymp n^{(D_*-1)/(D_*+1)}(\log n)^{h-1}
 \quad (0\le j<d).
\]
These are the orders for the product of balls, proving both literal assertions. The comparison (2) also applies to mixed regular and polyhedral factors, inserting the classical polytope wet-tail exponents \((\alpha_i,r_i)=(1,d_i-1)\). Only two-sided orders for general factors are asserted here.