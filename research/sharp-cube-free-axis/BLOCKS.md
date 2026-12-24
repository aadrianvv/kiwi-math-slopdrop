# Sharp symmetric slicing for two blocks in arbitrary dimensions

Research draft. Proposed proof, pending independent review. Companion to [the one-block and free-axis theorem](PROOF.md), using its one-block inequality. The finite low-dimensional certificate [check_blocks.cpp](check_blocks.cpp) is a required part of this proof.

## 1. Results

Write \(D=\sum_{i=1}^r d_i\) with positive integer block sizes. Suppose the convex body \(K\subset\mathbb R^D\) is invariant under **independent signed permutations within each block**. There is no assumption on symmetries between blocks or that the body was constructed as a sum or product.

**Theorem.** For \(D\ge3\),
\[
                 L_K=\frac{(\det\operatorname{Cov}X)^{1/(2D)}}{|K|^{1/D}}
                  \le\frac1{\sqrt{12}},\qquad X\sim{\rm Unif}(K),       \tag{1}
\]
in either of the following regimes:

* \(r=2\), with **all** block sizes;
* \(r\ge3\) and \(\min_i d_i\ge 4r e^{2(r-1)}\).

Equality holds exactly for products of blockwise 1-symmetric parallelepipeds. In a block of dimension at least three the only such factor is a coordinate cube up to scale.

**Entropy consequence.** For any 1-symmetric log-concave probability density on \(\mathbb R^d\) with random vector \(Y\) and differential entropy \(h\),
\[
                    h(Y)\ \ge\ \tfrac12\log\det(12\operatorname{Cov}Y).
                                                                    \tag{2}
\]
The constant is attained by the cube.

These are restricted statements. The question is the symmetric strong slicing conjecture [Kipp, (1.2)](https://arxiv.org/pdf/2407.01353#page=2), [Klartag–Lehec, introduction](https://arxiv.org/pdf/2412.15044#page=3), not the sharp simplex problem. In particular, two blocks of arbitrary sizes here are not the same as a fully unrestricted two-dimensional subspace and one symmetric block. Neither all unconditional bodies nor all symmetric log-concave densities are covered.

## 2. Replacing block sections by cubes

Fix one block, and for each point of the projection on the remaining coordinates replace the section in that block by a centered coordinate cube of equal volume (a point if the volume vanishes). This gives a convex body: the side length is concave by Brunn–Minkowski, and upper semicontinuous by compactness and outer continuity of volume. The operation preserves the symmetries and the joint distribution of all remaining coordinates for the uniform measure. All covariances are diagonal; each block has a scalar covariance. In every positive-volume section the common coordinate variance is at most the squared side length of the replacing cube divided by 12, by [the one-block theorem and its planar base](PROOF.md), or by the interval formula. Thus \(L_K\) does not decrease.

After cubifying a block the membership test depends on its coordinates only through their maximum absolute value. This property persists when another block is cubified, since the sections to be replaced coincide at equal maxima of the first block. We arrive at a body described by
\[
  (x_1,\ldots,x_r)\in\Omega,\qquad
  x_i=\|X^{(i)}\|_\infty ,
\]
where \(\Omega\) is a compact convex subset of the positive orthant (including zero coordinates), with nonempty interior and closed under coordinate decreases there. Conversely every such set defines a body of the required form. Define
\[
     A(\mathbf d)=\int_\Omega\prod_{i=1}^r d_i x_i^{d_i-1}\,dx,\qquad
     A_i=A(\mathbf d+2e_i),\qquad A=A(\mathbf d).
\]
The volume is \(2^D A\); the common coordinate variance in block \(i\) is \(A_i/(3A)\), by integrating the second moment in each cube fiber. Thus (1) becomes
\[
                      \prod_i A_i^{d_i}\le A^{D+2}.                  \tag{3}
\]
We will prove strictness unless \(\Omega\) is a box.

This equality criterion transfers back through the replacements. In reversing one step, if the replaced block has constant section volume throughout the interior of its projection, the original block sections have that same constant volume. They are all contained in the section over zero by sign symmetry and convexity, so they coincide. Taking closures gives a product. Equality in the replaced block forces a 1-symmetric parallelepiped by the one-block and planar results. Reversing in order gives the stated product criterion, starting from a box. Every such product gives equality. When a block has size one and \(r=2\), all conclusions also follow directly from [the free-axis theorem](PROOF.md); we use it for that case.

## 3. Entropy and the large blocks

Assume \(r\ge2\) and work with the normalized probability in (3). Put \(S_i=d_i\log x_i\). The vector \(S\) has density
\[
          A^{-1}e^{\sum_i s_i}\mathbf 1_{\mathcal C}(s),\qquad
          \mathcal C=\{s:(e^{s_i/d_i})_i\in\Omega\},
\]
a log-concave density since \(\mathcal C\) is convex by coordinate monotonicity. For each \(i\) write \(U_i=U_i(S_{-i})\) for the upper endpoint allowed in coordinate \(S_i\) given all others. Each \(U_i\) is a concave function of those other coordinates on the interior of the projection. Conditionally,
\[
                 S_i=U_i-E,\quad E\sim{\rm Exp}(1)
\]
with \(E\) independent of \(S_{-i}\). Thus
\[
 h(S_i\mid S_{-i})=1,\qquad
 {\rm Var}\,S_i=1+{\rm Var}\,U_i,\qquad
 A_i/A=\mathbb E e^{2U_i/d_i}.
\]
All entropy expressions here are finite: the variables are bounded above and the joint density is bounded by a fixed multiple of a product of left exponential tails, as are the marginals. For example the square roots of these density bounds are integrable, controlling the negative part of the density times its logarithm. The endpoints have finite second moments by the same representation.

Set \(v=\max_i{\rm Var}\,U_i\) and
\[
   I=h(S)-r=\log A-\sum_i\mathbb E U_i,\qquad
   C_i=\frac{d_i}{2}\log\mathbb E e^{2(U_i-\mathbb E U_i)/d_i}.
\]
The desired (3) is exactly \(I\ge\sum_i C_i\). In the entropy chain rule put any coordinate \(i\) first, using conditioning on all other coordinates as a lower bound on each remaining conditional entropy. By [Melbourne–Nayar–Roberto, Theorem 1.1](https://arxiv.org/pdf/2309.01840#page=1) applied to the log-concave marginal \(S_i\),
\[
                 I\ge\max_i(h(S_i)-1)\ge\tfrac12\log(1+v).         \tag{4}
\]

Two upper bounds on the corrections will be used.

**Bound A.** One has \(\sum_i C_i<r-1\). To see this, in the original Euclidean projection to the other \(D-d_i\) coordinates let \(a\) denote the permitted radius in the \(i\)-th cube block. This is concave. The law of the other coordinates is proportional to \(a^{d_i}\), and \(U_i=d_i\log a\). The normalized-moment concavity theorem of Borell (see [Fradelizi–Li–Madiman, Theorem 3.1](https://arxiv.org/pdf/1512.01490#page=5), \(s=1\)) gives concavity in \(p>0\) of
\[
                     \log\int a^p +\sum_{j=1}^{D-d_i}\log(p+j).
\]
Extend by zero off the projection. The moments can be differentiated twice for positive \(p\) by boundedness and finite support. For \(\theta\ge0\), taking \(p=d_i(1+\theta)\), this implies
\[
 \frac{d^2}{d\theta^2}\log\mathbb E e^{\theta U_i}
   \le d_i^2\sum_{j=1}^{D-d_i}(d_i+j)^{-2}
   <d_i^2\int_{d_i}^D x^{-2}\,dx
   =d_i(D-d_i)/D .
\]
Integration to \(2/d_i\) gives \(C_i<(D-d_i)/D\), as required.

**Bound B.** Write \(F(z)=-\log(1-z)-z\). When \(2\sqrt v<d_i\),
\[
                   C_i\le\frac{d_i}{2} F(2\sqrt v/d_i).             \tag{5}
\]
Indeed the survival function of \(U_i\) is log-concave: integrate the log-concave marginal of \(S_{-i}\) over the hypograph of \(U_i\) by Prékopa's theorem. For any nonconstant variable with log-concave survival, standardize it to \(Z\) of mean zero and variance one. Its survival minus that of \(E-1\) is nonpositive below \(-1\), and the set of strict positivity above \(-1\) is an interval, by comparing the log survival to an affine function. The difference has integrals zero against 1 and against the identity by the first two matched moments (tail integration, separately on either side of zero). Consequently, unless the difference vanishes almost everywhere, this interval has finite endpoints: a single sign change would contradict the two integrals by testing against an affine function. For \(0<u<1\), the exponential \(e^{ut}\) lies below its secant on that interval and above its extended secant elsewhere. Integration therefore gives nonpositive integral against the difference. Tail integration gives \(\mathbb E e^{uZ}\le e^{-u}/(1-u)\). Here upper tails cause no convergence problem since the endpoints \(U_i\) are bounded above. This proves (5) by monotonicity of \(F\), including zero-variance coordinates by direct inspection.

If \(r=2\) and both sizes are at least 17, Bound A and (4) suffice for \(v\ge13/2\) since \(e^2<15/2\). For \(0<v\le13/2\), the right side of (5) divided by \(v\) is nondecreasing in \(v\) and nonincreasing in \(d_i\), by the positive power series for \(F\). At \(v=13/2\) the sum of these bounds is at most
\[
       17F(2\sqrt{13/2}/17)
       < 17\big((3/10)^2/2+(3/10)^3/[3(1-3/10)]\big)<1 .
\]
Since \(\log(1+v)/v\) decreases, (4) gives strictness on that whole range.

For \(r\ge3\), put \(H=e^{2(r-1)}\), \(m=\min_i d_i\ge4rH\). Bound A suffices at \(v\ge H-1\). Otherwise \(2\sqrt v/m<1/2\), so \(F(z)\le z^2\) on the needed range and \(\sum_i C_i\le2rv/m\le v/(2H)<\tfrac12\log(1+v)\) for positive \(v\). If \(v=0\), all endpoints are constant almost surely, hence throughout the interior of their projected domains by continuity and positive density there. Every block can then be set independently to any strictly positive radius below its fixed endpoint, starting at an interior point; taking closures gives a box.

## 4. Two blocks when the smaller size is at most 16

Write \(2\le d\le16,\ k\ge d\) for the block sizes. In the two-dimensional radius domain let \(a(s)\) be the permitted radius in the \(k\)-block at radius \(s\) of the \(d\)-block, on the projection interval \([0,b]\). This is nonincreasing and concave; use limiting values at the ends. For any profile \(f\), write
\[
               M_j(f)=j\int_0^b s^{j-1} f(s)\,ds .
\]
Then (3) asks, for \(f=a^k\), that
\[
   B^d C^k\le A^{d+k+2},\qquad
   A=M_d(f),\quad B=M_{d+2}(f),\quad C=M_d(f^{1+2/k}).              \tag{6}
\]

For \(d\le k\le17\) we prove (6) directly. For \(k\ge18\) we prove (6) with **exponent parameter 18** and **every bounded nonincreasing log-concave \(f\) of bounded support**, positive in the interior. This suffices: with respect to \(d\,s^{d-1}ds\), (6) says
\[
                       e^{H_{1+2/k}(f/A)}\ge (B/A)^{d/2}.
\]
The left side is nondecreasing with \(k\) by Hölder's inequality, and \(a^k\) is log-concave. In both arguments equality will require a profile constant throughout its positive interval.

### Reduction to a plateau and one tail

In the finite power cases the [one-dimensional variation in the free-axis proof](PROOF.md) applies with just a change of weights. For clarity, normalize \(a(0)=b=1\) by the two independent rescalings; the ratio is invariant. A maximizer exists by compactness on interior intervals, the chord bound \(1-s\le a(s)\le1\) and dominated convergence. Write
\[
                 a(s)=a(0)-\int_{[0,b)}(s-u)_+\,d\mu(u)
\]
with \(\mu\) the nonnegative slope-drop measure including the initial slope. If its support has two points, use two disjoint relatively compact positive restrictions to generate two hinge integrals as in this formula, together with the constant function. These three independent functions give a nonzero bounded combination \(h\) for which the variations of \(A,B\) under the linear perturbation \(a^k+\epsilon a^{k-1}h\) vanish. For either sign and small \(\epsilon\), \(a+\epsilon h\) is still concave and nonincreasing. Use instead \(f_\epsilon=a^{k-1}(a+\epsilon h)_+\), whose \(k\)-th root is concave on its positive interval by the weighted geometric mean. The clipping changes \(A,B\) by \(O(|\epsilon|^{k+1})\) since it occurs where \(a=O(|\epsilon|)\), of length \(O(|\epsilon|)\) by the chord bound. Convexity of \(z\mapsto (z_+)^{1+2/k}\), with a strictly positive quadratic improvement over the tangent on an interior interval where \(a,|h|\) are bounded below, gives \(C_\epsilon\ge C+\ell\epsilon+c\epsilon^2\) with \(c>0\). Choosing \(\ell\epsilon\ge0\) contradicts maximality, since \(k\ge2\).

For the log-concave argument fix \(A=B=1\) by rescaling and allow supports in \([0,R]\) for any fixed \(R\) large enough for the particular normalized input. A maximizer of \(M_d(f^{10/9})\) exists. To see the required uniform bound, if \(M=f(0)\) tends to infinity, the radius \(s_0\) where \(f\) first falls to \(M/e\) (or the support endpoint if earlier) satisfies \(s_0^d\le e/M\) by \(A=1\). Beyond it \(f\le M e^{-s/s_0}\) by log-concavity, or the support has ended. Thus \(B=O_d(Ms_0^{d+2})\to0\), impossible. Bounded monotone profiles on \([0,R]\) have subsequences converging at all continuity points of a monotone limit. Log-concavity passes to its representative on the positive interval: first pass the three-point inequalities at continuity points, and take right limits simultaneously at the three points, then use continuity of a finite concave logarithm in the interior. Dominated convergence gives the constraints and objective.

For such a maximizer use now the slope-drop measure of \(\log f\). With two support points the same three-dimensional space gives nonzero \(h\) such that \(f_\epsilon=f(1+\epsilon h)\) preserves \(A,B\) exactly. It remains log-concave and nonincreasing for either sign and small \(\epsilon\): on the positive interval the second derivative of \(\log(1+\epsilon h)\) is
\[
       \frac{\epsilon}{1+\epsilon h}\,h''
          -\frac{\epsilon^2(h')^2}{(1+\epsilon h)^2},
\]
in the distributional sense by the product rule for the bounded-variation first derivative. The first measure is dominated in absolute value by \(O(|\epsilon|)\mu\), and the initial right slope is controlled in the same way. Strict convexity of the objective along this variation is impossible at a maximum.

Thus, apart from constant profiles, by scaling to tail length and plateau height one it remains to check the following functions on \([0,x+1]\), \(x\ge0\), with value 1 on \([0,x]\):
\[
 \begin{array}{ll}
      f(x+z)=(1-(1-e^{-t})z)^k,\quad 0\le z\le1,
          &0<t\le\infty,\quad d\le k\le17,\\
      f(x+z)=e^{-tz},\quad 0\le z\le1,
          &0<t<\infty,\quad \text{exponent parameter }18 .
 \end{array}                                                       \tag{7}
\]
This includes the initial slope case \(x=0\) and arbitrary positive truncations.

## 5. Complete low-dimension certificate

For either row of (7) let \(K_0\) be the exponent parameter (\(k\) or 18), \(N=d+K_0+2\), and use \(A,B,C\) of (6) with this parameter, so \(C=M_d(f^{10/9})\) in the log case. These are polynomials in \(x\). Use descending powers so index zero means the top power:
\[
   M_j(f)=\sum_{i=0}^j\binom ji x^{j-i}m_i(t),\qquad
   m_0=1,\quad m_i=i\int_0^1 z^{i-1}f(x+z)\,dz\quad(i>0).
\]
For \(A,B\) the respective coefficients in the two rows are
\[
 \begin{split}
   m_i(t)&=\binom{i+k}k^{-1}\sum_{j=0}^k\binom{i+j-1}j e^{-jt},\\
   m_i(t)&=e^{-t}\sum_{j=0}^\infty t^j i!/(i+j)! .
 \end{split}                                                       \tag{8}
\]
These follow by expanding \(((1-z)+ze^{-t})^k\) or \(e^{-t}e^{t(1-z)}\) and integrating. For \(C\) use \(k+2\) in the first row or \(10t/9\) in the second. For each \(1\le i\le dN\), let \(L(t)\), \(R(t)\) be the corresponding coefficients of \(x^{dN-i}\) in \(A^N\), \(B^d C^{K_0}\), respectively. Index zero agrees identically. Every coefficient is a Laplace transform of a finite nonnegative measure, by the integral or the finite sum and closure under sums and products. Thus \(L,R\) are positive, nonincreasing, convex and log-convex on \(t\ge0\).

Here are the three tests in [the integer-only checker](check_blocks.cpp). Each comparison is made separately at every required coefficient.

1. Let \(h=2^{-21}\). On \([0,h]\), \(R(0)=L(0)\) and the checker verifies \(R(h)<L(0)+hL'(0)\). The upper chord of \(R\) and lower tangent of \(L\) give \(R<L\) for \(0<t\le h\). The derivative uses \(m_i'(0)=-ki/(i+1)\) or \(-i/(i+1)\) in the two rows, respectively.
2. Split \([h,64]\) into successive doubling intervals, bisecting further as necessary. For each interval \([l,u]\) with midpoint \(m\), check
   \[
                  R(l)L(u)<L(m)^2,\qquad R(u)L(l)<L(m)^2.
   \]
   Indeed the difference between the chord of \(\log L\) and \(\log L\) is nonnegative concave and vanishes at the endpoints; its maximum is at most twice its midpoint value, by joining a point of maximum to the farther endpoint. The displayed inequalities say that at both ends the gap \(\log L-\log R\) exceeds that upper bound. Now use the upper chord of \(\log R\) to get \(R<L\) throughout.
3. For \(t\ge64\) in the finite cases check \(R(64)<L(\infty)\), using \(m_i(\infty)=1/\binom{i+k}k\). This includes \(t=\infty\) by continuity. In the log case multiply the compared coefficients of index \(i\) by \(t^i\); both become nondecreasing, since the factors \(t^j m_j(t)\) are integrals of \(j u^{j-1}e^{-u}\) up to \(t\), and analogously with exponential rate \(10/9\) for \(C\). Check that the scaled \(L\) at 64 exceeds the scaled \(R\) limit, using \(j!\) for \(B\) and \(j!(9/10)^j\) for \(C\).

These are strict tests also for the constant coefficient in \(x\), so they imply strictness for every nonconstant profile (7). Equality holds for constant profiles, completing (6).

**Replay and arithmetic.** Use GCC or Clang with unsigned 128-bit integer support and assertions enabled:
```sh
c++ -std=c++17 -O3 check_blocks.cpp -o check_blocks
./check_blocks
```
The output gives \(d\), the number of accepted middle intervals for all finite cases at that \(d\), and the corresponding number for the single log case. The counts are
```
2 645 50
3 615 53
4 602 53
5 574 54
6 537 56
7 500 58
8 474 60
9 431 62
10 388 66
11 347 69
12 306 71
13 263 74
14 218 77
15 173 82
16 116 96
PASS 7170
```
No floating-point operations are needed. Nonnegative bounds are stored as zero or \(m2^e\), \(2^{60}\le m<2^{61}\). Addition shifts the smaller mantissa down or up as appropriate before adding. Multiplication shifts the exact mantissa product down by 60 bits with the chosen rounding; division shifts the numerator up by 61 bits before integer division, adding denominator minus one for an upper bound. Renormalization by further one-bit shifts rounds in the same direction. All unshifted products and shifted numerators fit in 128 bits; the pre-normalization mantissas are at most \(2^{62}\). The ordinary binomial recurrences only require indices up to 40; even the pre-division products are below \(40\cdot2^{40}\). The exponent range is also small: each series has at most 300 steps with arguments either zero or between \(2^{-25}\) and 72, divisors at most 318, and all polynomial products have at most 36 input factors. Even bounding each nonzero series term between \(2^{-11000}\) and \(2^{2100}\), intermediate exponents stay within signed 32-bit range.

The series in (8) are summed through index 300. The omitted tail is bounded above by one more copy of term 300 since the later ratios are below \(72/301<1/2\). Reciprocating the \(i=0\) exponential series with opposite rounding encloses \(e^{-t}\) (also at the scaled argument). All later convolutions are positive. Acceptance compares upper bounds on the smaller side with lower bounds on the larger side; an undecided middle test requires **both** child intervals, and exhausted dyadic depth would fail the verification. This exhausts the continuous parameter, not just a grid.

## 6. Entropy consequence

Let the 1-symmetric log-concave density be proportional to \(e^{-V}\), with \(V\) convex, lower semicontinuous and of minimum zero. We use the usual representative up to boundary null sets. Its sublevel sets are bounded and \(V\) has a linear lower bound outside a ball: a positive sublevel containing an interior ball has finite volume by integrability, hence is bounded, and one applies convexity on rays from zero beyond a containing ball. In particular all required polynomial moments of \(|Y|\) and of \(V(Y)\) are finite.

For an integer \(m\ge2\) lift to the convex body in dimension \(d+m\)
\[
               V(y)\le m,\qquad \|z\|_\infty\le1-V(y)/m .
\]
It has the two-block symmetries. Set \(q_m=(1-V/m)_+^m\) (zero where \(V=\infty\)), \(A_m=\int q_m\), \(Y_m\) of density \(q_m/A_m\). The volume is \(2^m A_m\); the last \(m\) variances are each \(\mathbb E(1-V(Y_m)/m)^2/3\) and cross covariances vanish. Thus (1) yields
\[
        \tfrac12\log\det(12\operatorname{Cov}Y_m)
             \le \log A_m-\frac m2\log\mathbb E(1-V(Y_m)/m)^2 .
\]
Dominated convergence by \(q_m\le e^{-V}\) gives convergence of the covariances, the normalizations, and the first two moments of \(V(Y_m)\). The right side tends to \(\log\int e^{-V}+\mathbb E V(Y)=h(Y)\), proving (2).
