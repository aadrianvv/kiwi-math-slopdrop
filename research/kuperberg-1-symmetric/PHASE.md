# The sharp zero-rate transition is at one quarter

Research draft. Proposed proof, pending independent review. This companion uses the exact variational principle in [RATE.md](RATE.md). Two scalar inequalities in the overlap estimate have a short, exhaustive [rational arithmetic check](check_overlap.py); no sampled optimization is used.

## 1. Statement

With the 1-symmetric bodies and independent polar sampling of [the main theorem](PROOF.md), for \(0<c<1\) we have
\[
 \lim_n n^{-1}\log\sup_K p_K(c)
    =\lim_n n^{-1}\log\sup_K q_K(c)
    \begin{cases}
       =0,&0<c\le1/4,\\
       <0,&1/4<c<1 .
    \end{cases}                                                  \tag{1}
\]
In particular the ellipsoid scale misses even the distinction between exponential and subexponential decay. This is a statement about the optimal **exponential** rate, not an asymptotic equivalent for the probabilities. Kuperberg's second-moment and tail questions and Klartag's restricted suggestion are described in the main theorem.

For a positive nondecreasing finite step function \(F\) on \((0,1)\), define
\[
       P_F(t)=\int_t^1 F,\qquad
       r_F(t)=\int_0^t\frac{du}{P_F(u)},\qquad
       C(F)=\log 2-\int_0^1\log P_F .
\]
We use the same notation for \(G\). By [RATE.md, (1)–(3)](RATE.md), the common limit is a finite continuous nonpositive function \(\Lambda(c)\). It is the supremum of
\[
                         H(\pi)-C(F)-C(G)                        \tag{2}
\]
over these scores and bounded finite histogram laws \(\pi\) of \((U,V)\in\mathbb R^2\) satisfying
\[
 \mathbb E UV>c,\qquad \int f F,\quad\int g G,\quad
                  \int f g,\quad\int F G\quad\text{all }<1.      \tag{3}
\]
Here \(H\) denotes differential entropy and \(f,g\) are the increasing absolute-value quantiles of \(U,V\).

We first prove the sharp geometric inequality
\[
                \left(\int r_F r_G\right)\left(\int F G\right)
                            \ge \frac34 .                       \tag{4}
\]
All unlabelled integrals of rank functions are on \((0,1)\). The entropy argument will force (almost) the quantiles \(r_F,r_G\) at rate zero, except on sets of vanishing mass. Thus at most \(1/4\) of the rearranged product budget can be used by a common rare spike. The example will show this is sharp.

## 2. Reduction of (4) to concave profiles

Write \(A(x)=P_F(1-x),\ B(x)=P_G(1-x)\) for \(0\le x\le1\). These are increasing concave piecewise linear functions vanishing at zero. For any such functions \(a,b\) normalized by \(a(1)=b(1)=1\), put
\[
    \Phi(a)=\int_0^1 \frac{r}{a(r)}\,dr,\qquad
    J=\int_0^1 a'(r)b'(r)\,dr.
\]
We prove below that
\[
                       J(\Phi(a)+\Phi(b))\ge 3/2.                \tag{5}
\]
Indeed this suffices: Tonelli gives
\[
          \int r_F r_G
             =\int_0^1\int_0^1\frac{\min(x,y)}{A(x)B(y)}\,dx\,dy .
\]
Grouping \((x,y)\) and \((y,x)\) for \(0<x<y\), the inner integral over \(x\) is
\[
    \frac{y^2}{A(y)B(y)}\,(\Phi(a)+\Phi(b)),\qquad
          a(r)=\frac{A(yr)}{A(y)},\quad b(r)=\frac{B(yr)}{B(y)}.
\]
Since \(J=\frac{y}{A(y)B(y)}\int_0^y A'B'\) and \(\int FG\ge\int_0^y A'B'\), multiplying by \(\int FG\) gives at least \(3y/2\). Integration proves (4).

### 2.1. A one-parameter tangent test

Exchange \(a,b\) if necessary so \(\Phi(a)\le\Phi(b)\). Since \(r\le a(r)\le1\), let
\[
                  d=\Phi(a)-1/2\ge0,\qquad J=1+D .
\]
Here \(D\ge0\) by Chebyshev's integral inequality for the two nonincreasing derivatives of mean one. If \(d\ge1/4\) then (5) follows at once. In the remaining case \(0<d<1/4\) (strict positivity by continuity at zero) put \(\lambda=4d\in(0,1)\), \(M=1+2d=1+\lambda/2\). It suffices to show
\[
                        1-\Phi(b)\le d+M D,                      \tag{6}
\]
since then \(\Phi(a)+\Phi(b)\ge3/2-MD\) and also \(\Phi(a)+\Phi(b)\ge M\).

The function \(b\) is a convex combination of ramps \(b_s(r)=\min(r/s,1)\), \(0<s\le1\): the weights are each breakpoint \(s\) times the corresponding drop of slope, including the drop to zero at 1. They sum to \(b(1)=1\). For this combination, \(D\) is the same average of \(a(s)/s-1\). By the tangent bound for the concave function \(z\mapsto 1-r/z\) at \(z=\max(r,\sqrt{\lambda r})\),
\[
     1-\Phi(b)\le\frac{\lambda}{6}
                       +\int_0^1\frac{b(r)-r}{\max(r,\lambda)}\,dr.
\]
The constant is \(\int_0^\lambda(1-\sqrt{r/\lambda})^2dr\). The last integral for \(b=b_s\) is
\[
 J_\lambda(s)=
 \begin{cases}
  -\log s-(\lambda/2)(1/s-1),&\lambda\le s\le1,\\
  -\log \lambda+\lambda/2-s/(2\lambda),&0<s\le\lambda .
 \end{cases}
\]
Consequently (6) follows from
\[
                 J_\lambda(s)\le \lambda/12+M(a(s)/s-1)
                                      \qquad(0<s\le1).           \tag{7}
\]

### 2.2. Supporting line and scalar reduction

Take a supporting line of the concave function \(a\) at \(s\). It has nonnegative slope, intercept between zero and one, and value at 1 at least one. Thus it can be written \(1-p+pr/T\), \(0\le p\le1,\ 0<T\le1\) (the horizontal line uses \(p=0,\ T=1\)). We have
\[
  a(s)=1-p+ps/T,\qquad
  d\ge T^2 E(p),\qquad
  E(p)=\int_0^1\frac{r p(1-r)}{1-p(1-r)}\,dr
       =\sum_{j\ge1}\frac{p^j}{(j+1)(j+2)}.                       \tag{8}
\]
Indeed \(a(r)\le\min(1,1-p+pr/T)\); use this in \(\Phi(a)-1/2\), then substitute \(r/T\). Write \(P=Mp\).

The left side of (7) minus its right side is
\[
  1+11\lambda/12-P/T+
  \begin{cases}
   -\log s-(1+\lambda-P)/s,&s\ge\lambda,\\
   -\log\lambda-s/(2\lambda)-(M-P)/s,&s\le\lambda .
  \end{cases}                                                     \tag{9}
\]
Holding the line fixed, maximize over \(0<s\le1\); this can only increase the value. If \(P\le\lambda\) the maximum occurs at 1 and is \(P-\lambda/12-P/T\le0\). If \(\lambda\le P\le1\) it occurs at \(s=1+\lambda-P\), and for \(1\le P\le M\) at \(s=\sqrt{2\lambda(M-P)}\) (use the limit at zero for \(P=M\)). These claims follow by differentiating on both intervals. We need, respectively,
\[
\begin{split}
 P/T &\ge -\log(1+\lambda-P)+11\lambda/12
                                      &&(\lambda\le P\le1),       \tag{10}\\
 P/T &\ge 1-\log\lambda-\sqrt{2(M-P)/\lambda}+11\lambda/12
                                      &&(1\le P\le M).            \tag{11}
\end{split}
\]

### 2.3. The first range

By Jensen with probability density \(6r(1-r)\), \(E(p)\ge p/(6-3p)\). From (8),
\[
      P/T\ \ge\ \max(P,L(P)),\qquad
      L(P)=\sqrt{\frac{4P^3}{3\lambda(2+\lambda-P)}} .
\]
These branches meet at \(P_0=3\lambda(2+\lambda)/(4+3\lambda)\). Up to \(P_0\), write \(u=P-\lambda\), so \(0\le u\le 2\lambda/(4+3\lambda)=u_0\). Then
\[
       -\log(1-u)-u\le \frac{u^2}{2(1-u)}
                         \le\lambda/12 ,
\]
the last inequality following by substitution of \(u_0\) and \(0<\lambda\le1\). This proves (10) there.

If \(P_0<1\), on \([P_0,1]\) the difference between \(L(P)\) and the right side of (10) has derivative of the sign of
\[
                  L'(P)(1+\lambda-P)-1.
\]
The product before subtraction is log-concave on this interval. Indeed writing \(b=2+\lambda\), the product is proportional to
\(\sqrt P(3b-2P)(b-1-P)/(b-P)^{3/2}\).
Its log second derivative is
\[
     -\frac1{2P^2}-\frac{4}{(3b-2P)^2}
       -\frac1{(b-1-P)^2}+\frac{3}{2(b-P)^2}<0
\]
since \(0<b-1-P\le1\). Initially the product is at least \((3/2)(1-u_0)>1\). The minimum of the difference is therefore at an endpoint. We have already handled \(P_0\); at 1 it suffices, using \(-\log z\le(1-z)/\sqrt z\) for \(0<z\le1\) (equivalently \(\sinh x\ge x\) for \(x\ge0\)), to check with \(t=\sqrt\lambda\) that
\[
                \max(t,2/\sqrt{3(1+t^2)})
                              \ge1-t^2+11t^3/12.                \tag{12}
\]

### 2.4. The second range and the exact finite check

Write \(t=\sqrt\lambda,\ w=\sqrt{2(M-P)/\lambda}\in[0,1]\). Then
\[
           P=1+\tfrac12 t^2(1-w^2),\qquad
           p=1-\frac{t^2 w^2}{2+t^2}.
\]
The series in (8) yields
\[
       E(p)\ge E_0(p):=\frac p6+\frac{p^2}{12}+\frac{p^3}{20}
                          +\frac{p^4}{30(1-5p/7)} ,
\]
since the ratios of successive coefficients from degree four onwards are at least \(5/7\). Using \(T\le1\), (8) and the same logarithm bound as in (12), inequality (11) follows from
\[
       P\max(t,2\sqrt{E_0(p)})\ge t(1-w)+1-t^2+11t^3/12 .         \tag{13}
\]

Here is the full arithmetic procedure for (12)–(13), implemented in [check_overlap.py](check_overlap.py). On a closed box \(t\in[l,h],\ w\in[u,v]\) in the unit square take
\[
    R=h(1-u)+1-l^2+11h^3/12,\qquad
    P_-=1+l^2(1-v^2)/2,\qquad p_-=1-h^2v^2/(2+h^2).
\]
For (12) set \(u=v=1\). Both right sides are nonnegative and bounded above by \(R\). The quantities \(P_-,p_-\) are nonnegative lower bounds, and \(E_0\) is increasing. Starting with the full unit interval or square, accept a box if the corresponding strict rational comparison holds:
\[
 \begin{array}{ll}
   \max(l^2,4/(3(1+h^2)))>R^2 &\text{for (12)},\\
   P_-^2\max(l^2,4E_0(p_-))>R^2 &\text{for (13)}.
 \end{array}
\]
Otherwise bisect each active interval and test **all** children, failing at unresolved depth 14. With exact fractions the interval test terminates on 22 accepted boxes at maximum depth 7 and the square test on 655 accepted boxes at maximum depth 8. The boxes include their boundaries and cover the domains by construction. This proves (12)–(13), hence (7), (5), and (4).

## 3. Entropy stability for changing scores

Suppose that \(\Lambda(c)=0\), and choose a sequence of feasible data in (2)–(3) with objective tending to zero, suppressing the sequence index. For a histogram law write \(f\) for the quantile of \(|U|\) as before. It is piecewise affine with finitely many nonnegative jumps (including a possible initial offset). Its absolutely continuous derivative \(f'\) is strictly positive almost everywhere. Counting the sign separately,
\[
                  H(U)\le\log 2+\int_0^1\log f'.
\]
Indeed the integral is the entropy of \(|U|\), by change of variables on each linear piece. By Tonelli
\[
             \int P_F\,df=\int f F\le1 ,                         \tag{14}
\]
where \(df\) includes the initial offset at zero (choose right-continuous versions). Thus with \(z=P_F f'\),
\[
 \begin{split}
       C(F)-H(U)
        &\ge \left(\log 2+H(|U|)-H(U)\right)
               +\int(z-1-\log z)+1-\int z\ \ge0 .
 \end{split}                                                       \tag{15}
\]
In fact the first comparison is equality. The final two terms are individually nonnegative. The same applies to \(G,V\), and \(H(U)+H(V)-H(\pi)\ge0\) is the mutual information. Since (2) tends to zero, each of these nonnegative losses tends to zero. In particular
\[
    \int|P_F f'-1|=o(1),\qquad
    \int P_F\,(df-f'\,dt)=o(1),                                  \tag{16}
\]
and analogously for \(G,g\). For the first assertion use \(z-1-\log z\ge(\sqrt z-1)^2\) and Cauchy–Schwarz; the second follows from (14) and \(\int z\to1\). Also \(\pi\) approaches, in total variation, the product of the two symmetrized marginals. Indeed the relative entropy with respect to that product is the mutual information plus the two sign losses in (15), so Pinsker's inequality applies.

The change \(F\mapsto aF,\ G\mapsto G/a,\ U\mapsto U/a,\ V\mapsto aV\) preserves all the conditions and the objective for \(a>0\). Arrange that \(\int F=\int G=m\); then \(m\le1\) by monotonicity and (3). We also have
\[
       m\int f\ge\int_0^1(1-t)P_F(t) f'(t)\,dt=1/2+o(1),
\]
since \(P_F\le m\), and the same holds for \(g\). As \((\int f)(\int g)\le\int fg\le1\), we get \(m\ge1/2-o(1)\). Thus, for all sufficiently late data,
\[
          \tfrac13(1-t)\le m(1-t)\le P_F(t)\le1,
                  \qquad r_F(t)\le3[-\log(1-t)],                 \tag{17}
\]
using monotonicity for the lower bound on \(P_F\). The same bounds hold for \(G\).

For every fixed \(0<\varepsilon<1/2\), (16)–(17) now give
\[
          \sup_{t\le1-\varepsilon}|f(t)-r_F(t)|=o(1),
             \qquad
          \sup_{t\le1-\varepsilon}|g(t)-r_G(t)|=o(1).             \tag{18}
\]
Indeed integrate the difference of derivatives and include the jumps, dividing their weighted bounds by \(\varepsilon/3\). This accounts for scores that change along the sequence and need not be bounded uniformly at rank 1.

On the event \(|U|\le f(1-\varepsilon),\ |V|\le g(1-\varepsilon)\), the contribution to \(\mathbb E UV\) tends to zero by the total variation approximation: the integrand restricted to this product event is uniformly bounded for fixed \(\varepsilon\) by (17)–(18) and has zero mean under the independent symmetric law. The complementary event has mass at most \(2\varepsilon\); its absolute contribution is at most \(\int_{1-2\varepsilon}^1 f g\). For example, in the layer-cake integral for the product of magnitudes restricted to that event, the joint survival is at most the minimum of the two marginal survival functions and \(2\varepsilon\). Integrating that minimum gives precisely the displayed bound by using one common uniform rank in the top interval.

It follows by (3), (18), (17) and (4) that
\[
 \begin{split}
    c&\le 1-\int_0^{1-2\varepsilon} f g+o(1)\\
     &\le 1-\int_0^1 r_F r_G+
                  9\int_{1-2\varepsilon}^1\log^2(1-t)\,dt+o(1)\\
     &\le 1/4+9\int_{1-2\varepsilon}^1\log^2(1-t)\,dt+o(1).
 \end{split}
\]
First let the sequence tend to its limit, then let \(\varepsilon\downarrow0\). This proves strict negativity above \(1/4\).

## 4. A common spike realizes every smaller threshold

Fix \(0<c<b<1/4\). Take \(G=1\) and
\[
         F(t)=\varepsilon+
              \frac{1-\varepsilon}{\varepsilon}\,
                                \mathbf1_{\{t>1-\varepsilon\}} .
\]
Here \(\int F G=1\). As \(\varepsilon\downarrow0\), \(r_F(t)\to t\) on \(0<t<1\) and \(0\le r_F(t)\le r_G(t)=-\log(1-t)\). Thus \(\int r_F r_G\to3/4\), proving sharpness of (4). Choose a small **fixed** \(\varepsilon\) with \(\int r_F r_G+b<1\).

The symmetric one-dimensional law with absolute quantile \(r_F\) has entropy \(C(F)\) by change of variables and has \(\int r_F F=1\) by Tonelli. The same applies to \(G\). For small \(\theta>0\), form a mixture as follows:
* With mass \(1-\theta\), take independent symmetric samples with these two quantiles, each using an independent rank uniform on \((0,1-\theta^2)\).
* With mass \(\theta\), take a uniform pair on \([M,M+1]^2\), \(M=\sqrt{b/\theta}\).

For small \(\theta\) the two ranges are disjoint in each coordinate since the first magnitudes are \(O(\log(1/\theta))\). The expectation of the product tends to \(b\). The joint entropy tends to \(C(F)+C(G)\): the mixing entropy tends to zero and the individual truncated entropy integrals converge, since \(\log r_F'=-\log P_F\) and its analogue for \(G\) are integrable, with the rank-normalization adjustment \(\log(1-\theta^2)\) tending to zero.

For the marginal absolute quantiles \(f,g\), on \(0<t<1-\theta\) they are \(r_F((1+\theta)t)\) and \(r_G((1+\theta)t)\); on the remaining interval they are between \(M\) and \(M+1\). On the first interval the product integral tends to \(\int r_F r_G\) by the substitution \(u=(1+\theta)t\). The analogous integrals against \(F,G\) tend to one by the same substitution and dominated convergence, since the scores are fixed bounded step functions. The last interval contributes \(o(1)\) to either weighted marginal budget, but \(b+o(1)\) to the product. Thus \(\int fg\to\int r_F r_G+b<1\), while \(\int f F,\int g G,\int FG\) tend to one.

Scale all four variables \(U,V,F,G\) by a common factor strictly below one tending to one slowly enough to give every budget in (3) strict slack, retaining \(\mathbb E UV>c\). This changes (2) by a quantity tending to zero. Each resulting law at fixed \(\theta\) has bounded, piecewise continuous density of bounded support (the truncated quantiles have derivatives bounded above and below by positive constants for each fixed truncation). Approximating the density on a sufficiently fine rectangular grid by its cell averages preserves the strict inequalities and approximates the entropy arbitrarily closely: use bounded convergence for the density times its log and \(L^2\) convergence of bounded marginal quantiles. These admissible histograms show \(\Lambda(c)=0\). Continuity gives the endpoint \(c=1/4\).

This proves (1). In particular a zero exponential rate does not assert positive limiting probability: even the second-moment estimate [proved in the main theorem](PROOF.md) gives a uniform \(O(1/n)\) upper bound at each fixed positive threshold.
