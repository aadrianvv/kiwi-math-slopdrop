# Sharp symmetric slicing with arbitrarily many blocks of bounded minimum size

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r413.md). This is not peer review or formal verification.

Companion to the [one-block theorem](ONE-BLOCK.md) and [two-block and large-block results](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/sharp-cube-free-axis/BLOCKS.md). The one-block inequality in the former (including its finite low-dimensional proof) is a dependency. The argument here does not use a general sharp entropy or simplex theorem.

## 1. Result

Take a decomposition of \(\mathbb R^D\) into coordinate blocks of dimensions \(d_1,\ldots,d_r\), with no restriction on \(r\).

**Theorem.** Suppose \(K\) is a convex body invariant under independent signed permutations within each block. If
\[
                             \min_i d_i\ge 1000,
\]
then for \(X\) uniform on \(K\)
\[
              L_K=\frac{(\det\operatorname{Cov}X)^{1/(2D)}}{|K|^{1/D}}
                         \le\frac1{\sqrt{12}}.                       \tag{1}
\]
Equality holds exactly for products of centered coordinate cubes, one per block, with arbitrary side lengths. Every log-concave probability density with the same symmetries satisfies
\[
                  h(X)\ge\tfrac12\log\det(12\operatorname{Cov}X),      \tag{2}
\]
where \(h\) is differential entropy, with equality attained by those uniform laws.

This concerns the centrally symmetric sharp slicing problem, see [Kipp, (1.2)](https://arxiv.org/pdf/2407.01353#page=2). It replaces the size hypothesis \(4r e^{2(r-1)}\) of the earlier many-block argument by an absolute constant. The two-block result with arbitrary sizes still needs the separate argument there. We make no assertion here about general unconditional bodies, which would require allowing blocks of size one.

The main tool is a lower bound on entropy excess by a **sum** of variance contributions, rather than by the largest one. Use a diagonal Gaussian heat flow in logarithmic variables. The conditional laws before heating are shifted exponentials, and the excess at each noise scale is measured by the error in estimating their scores. A weighted Poincaré estimate gives a lower bound for the error. Clipping for the score comparison must be relative even when a variance is arbitrarily small.

## 2. Reduction to logarithmic coordinates

As in [the two-block proof, §2](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/sharp-cube-free-axis/BLOCKS.md), replace each section in one block (at fixed remaining coordinates) by a centered coordinate cube of the same volume. The section side lengths are concave by Brunn–Minkowski, upper semicontinuous by compactness, and define a convex body; a nonempty section of zero volume is replaced by a point. The other coordinates retain their joint law, and the symmetries keep covariance diagonal and scalar on each block. In each positive-volume section the common second moment increases weakly by the one-block theorem. So \(L_K\) cannot decrease. Repeating, the membership test is solely in terms of the block maxima \(x_i\) of absolute coordinates: a dependence only on such a maximum persists because equal maxima give identical sections in every remaining block.

Thus \((x_1,\ldots,x_r)\) is uniform with weights on a compact convex set \(\Omega\subset[0,\infty)^r\) with nonempty interior, closed under coordinate decreases. Put
\[
       A=\int_\Omega\prod_{i=1}^r d_i x_i^{d_i-1}\,dx,\qquad
       S_i=d_i\log x_i.
\]
The volume is \(2^D A\), and \(S\) has density
\[
         A^{-1}\exp(\textstyle\sum_i s_i)\,\mathbf1_{\mathcal C}(s),
       \qquad \mathcal C=\{s:(e^{s_i/d_i})_i\in\Omega\}.
\]
The set \(\mathcal C\) is convex and closed under coordinate decreases. Let \(U_i\) be the top endpoint in \(S_i\) at the remaining coordinates \(S_{-i}\). Then
\[
                         S_i=U_i-E_i,
\]
where \(E_i\) has the mean-one exponential law and is independent of \(S_{-i}\). No joint independence of the \(E_i\)'s is needed. All moments of \(S\), hence of the \(U_i\), are finite by the density bound on a translated negative orthant. Each block has coordinate variance \(\mathbb E e^{2U_i/d_i}/3\), by the uniform cube law conditional on the remaining blocks. So (1) amounts to
\[
   I:=h(S)-r=\log A-\sum_i\mathbb E U_i
        \ \ge\ \sum_i C_i,\qquad
    C_i:=\frac{d_i}2\log\mathbb E\exp\!\left(\frac{2(U_i-\mathbb E U_i)}{d_i}\right).
                                                               \tag{3}
\]
Write \(v_i=\operatorname{Var}U_i=\operatorname{Var}S_i-1\).

## 3. Three elementary estimates for \(S\)

First, we have the weighted Poincaré inequality
\[
        \operatorname{Var}g(S)\le\sum_i b_i\mathbb E|\partial_i g(S)|^2,
        \qquad b_i=\frac{d_i^2}{d_i-1}.                           \tag{4}
\]
Indeed in \(x\) coordinates the negative log density has Hessian \(\operatorname{diag}((d_i-1)/x_i^2)\); use Brascamp–Lieb on the convex domain and the chain rule. One can apply [Kolesnikov–Milman, Theorem 1.2(1), \(N=\infty\)](https://arxiv.org/pdf/1310.2526#page=5) first on smooth compact convex subdomains in the interior approaching \(\Omega\) from inside. Such approximations follow, for example, by smoothing the convex gauge about an interior point, adding a vanishing positive quadratic, and taking sublevels just below 1. Passing to the limit for finite second moment and energy follows by dominated convergence. In particular \(1+v_i\le b_i\).

Second, the concavity of \(U_i\) and log-concavity of the law of \(S_{-i}\) make the survival function of \(U_i\) log-concave by Prékopa. This gives, as in [the two-block proof, §3](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/sharp-cube-free-axis/BLOCKS.md),
\[
     C_i\le \frac{v_i}{d_i(1-2\sqrt{v_i}/d_i)} .                    \tag{5}
\]
For completeness, standardize a nonconstant \(U_i\) to mean zero and variance one. Subtract the survival function of \(E_i-1\) from its survival function. The difference is nonpositive below \(-1\), and its positive set above \(-1\) is an interval by log-concavity. The integrals against \(1\) and the identity vanish by moment matching; thus unless the difference vanishes a.e., the positive interval has finite endpoints, since a single sign change is impossible. For \(0<a<1\) compare \(e^{ax}\) to its secant through those endpoints. Its integral against the difference is nonpositive, so the standardized moment generating function is at most \(e^{-a}/(1-a)\) by tail integration. Apply at \(a=2\sqrt{v_i}/d_i<1\), using \(-a-\log(1-a)\le a^2/(2(1-a))\). The constant case is immediate.

Third, uniformly even for small \(v_i\),
\[
               \mathbb E (U_i-\mathbb E U_i)^4\le 12v_i+9v_i^2.    \tag{6}
\]
Indeed for a log-concave real random variable \(T\), let \(W=T-T'\) for an independent copy. Then \(W\) is symmetric log-concave. Its absolute value has log-concave survival, starting at 1 in the nondegenerate case. Compared to an exponential with the same second moment, the survival difference is nonnegative and then nonpositive, by concavity of its log ratio and second-moment matching. Integrating against \(x^3\) rather than \(x\) therefore gives \(\mathbb E W^4\le6(\mathbb E W^2)^2\). Expansion gives \(\mathbb E(T-\mathbb E T)^4\le9(\operatorname{Var} T)^2\). Apply this to \(S_i\), using the independent exponential summand: the left side is \(\mathbb E(U_i-\mathbb E U_i)^4+6v_i+9\).

## 4. Heating the conditional exponentials

Let \(N\) be a vector of independent standard normals independent of \(S\). At scale \(s>0\) set
\[
    t_i=s b_i,\qquad Y_i=S_i+\sqrt{t_i}N_i,\qquad Z_i=Y_i-U_i.
\]
For each \(i\), \(Z_i\) is independent of \((S_{-i},Y_{-i})\) and has the law of \(-E_i+\sqrt{t_i}N_i\). Write \(\psi_t\) for the logarithmic derivative (score) of this scalar density with variance parameter \(t\) for the added Gaussian. Conditional on \(S_{-i},Y_{-i}\), \(Y_i\) has that density shifted by \(U_i\). Differentiating the mixture thus gives
\[
     \partial_i\log f_Y(Y)=\mathbb E[\psi_{t_i}(Z_i)\mid Y].
\]
Define
\[
             R_i(s)=\mathbb E\operatorname{Var}(\psi_{t_i}(Z_i)\mid Y).
\]
Then
\[
            I=\frac12\sum_i \int_0^\infty b_i R_i(s)\,ds .         \tag{7}
\]
Indeed by the heat equation and integration by parts (de Bruijn's identity), the derivative of \(h(Y)-\sum_i h(Z_i)\) in \(s\) is \(-\sum_i b_i R_i(s)/2\). At positive scales in compact intervals the densities and their first two derivatives have exponential decay by convolution, and their logarithms grow at most quadratically by restriction to bounded original inputs of positive probability. Thus differentiation and integration by parts are justified, with the score square integrable also by the Gaussian conditional-mean formula below. At zero the entropies converge by the uniform exponential upper bounds and a.e. convergence of the smoothed densities. At infinity the entropy difference tends to zero: for each term the entropy lies between that of the Gaussian noise (conditioning on the input) and that of the Gaussian with the actual covariance, differing by \(o(1)\) for fixed input law and dimension.

Two lower bounds will be useful. For any square-integrable \(H=H(S)\),
\[
        \mathbb E\operatorname{Var}(H\mid Y)
                           \ge \frac{s}{1+s}\operatorname{Var}H.    \tag{8}
\]
To see this put \(m(Y)=\mathbb E[H\mid Y]\) and \(a(S)=\mathbb E[m(Y)\mid S]\). First take \(H\) bounded. By differentiating the Gaussian convolution and Bessel's inequality for the conditional orthonormal system \(N_j\),
\[
           s\sum_j b_j|\partial_j a(S)|^2
                    \le \operatorname{Var}(m(Y)\mid S).
\]
Thus (4) gives \((1+s)\operatorname{Var}a\le\operatorname{Var}m\). Now \(\operatorname{Var}m=\operatorname{Cov}(H,a)\), giving (8) by Cauchy–Schwarz. Truncation extends the result by \(L^2\) convergence.

Also,
\[
             t_i^2 R_i(s)
            =\mathbb E\operatorname{Var}(S_i\mid Y)
                -\mathbb E\operatorname{Var}(E_i\mid Z_i).           \tag{9}
\]
In fact \(\partial_i\log f_Y(Y)=-\mathbb E[\sqrt{t_i}N_i\mid Y]/t_i\) by differentiation, and \(\psi_{t_i}(Z_i)\) has the analogous expression conditioning only on \(Z_i\). Subtract their mean squares in the order scalar minus joint, using total variance for the noise. This proves (9).

## 5. Integrating the score deficits

Fix \(i\) and abbreviate \(v_i,b_i,d_i,t_i,U_i,Z_i\) to \(v,b,d,t,U,Z\). The term in (7) before the factor \(1/2\) is
\[
                 J=\int_0^\infty R_i(t/b)\,dt.
\]
We prove \(J>2C_i\) for \(v>0\). If \(v=0\) both quantities vanish.

**Case \(v\ge20\).** By (8)–(9), \(t^2 R_i(t/b)\ge (tv-b)/(t+b)\). Integrating on \(t\ge b/v\) gives
\[
                 J\ge \frac vb\left[(1+1/v)\log(1+v)-1\right].
\]
The bracket is increasing and at \(20\) exceeds \(2.19\). On the other hand by (5)
\[
     \frac{2b C_i}{v}\le \frac{2d}{d-1}\frac1{1-2/\sqrt{d-1}}<2.15
                        \qquad(d\ge1000).
\]

**Case \(0<v<20\).** Use only \(t\ge b/10\ge100\). We first verify the score comparison
\[
       -t\psi_t'(z)\ge0\quad\text{everywhere},\qquad
       -t\psi_t'(z)\ge1-\frac4t\quad(z\ge-t/2).                      \tag{10}
\]
The first follows by log-concavity of the convolution. Differentiating the Gaussian mixture twice gives \(-t\psi_t'(z)=1-\operatorname{Var}(E_i\mid Z=z)/t\). For \(z\ge-t/2\) the posterior on \(u\ge0\) is proportional to
\[
                 e^{-(1+z/t)u-u^2/(2t)}.
\]
By decreasing likelihood ratio it is stochastically bounded by a rate-\(1/2\) exponential. Its variance is at most its mean squared: for a log-concave survival \(G\) on the positive half-line with \(G(0)=1\) we have \(G(x+y)\le G(x)G(y)\); integrating gives the second moment at most twice the squared mean. This proves (10).

Let \(B(U)\) be \(U-\mathbb E U\) clipped to \([-t/8,t/8]\). With \(L=t/8\) and \(Q=U-\mathbb E U\),
\[
 \begin{split}
  \operatorname{Var} B(U)
     &\ge v-2\mathbb E[|Q|(|Q|-L)_+]\\
     &\ge v-\frac8{27L^2}\mathbb E Q^4
      \ \ge\ v(1-3641/t^2).
 \end{split}                                                       \tag{11}
\]
Indeed the first line drops a nonnegative variance, the next uses \((x-1)/x^3\le4/27\) for \(x\ge1\), and the last uses (6).

Take a conditionally independent copy \(U'\) given \(Y\), and put \(Z'=Y_i-U'\). Unless **both** \(Z,Z'<-t/4\), (10) gives
\[
               t|\psi_t(Z)-\psi_t(Z')|
                    \ge(1-4/t)|B(U)-B(U')|.
\]
Indeed one can integrate the derivative from the larger argument towards the smaller for length at least \(\min(|U-U'|,t/4)\) within \(z\ge-t/2\), and the clipping has range of length \(t/4\). On the exceptional event the contribution to half the expected squared clipped difference is at most \(2v\,p_t\), where \(p_t=\Pr(Z<-t/4)\). This uses the bound \(2(Q^2+(U'-\mathbb E U)^2)\) for the squared difference and **unconditional** independence of each copy of the endpoint from its own noise \(Z\) or \(Z'\). Consequently (8), (11) give
\[
 \begin{split}
      t^2 R_i(t/b)
       &\ge (1-4/t)^2
                \left[\frac{t}{t+b}\operatorname{Var} B(U)-2v p_t\right]\\
       &\ge v\left[\frac{t}{t+b}\left(1-\frac8t-\frac{3641}{t^2}\right)
                                                           -2p_t\right].
 \end{split}                                                       \tag{12}
\]
For the tail, integrating over the Gaussian first in the sum of an independent exponential and a centered Gaussian of variance \(t\) gives
\[
    p_t=\bar\Phi(\sqrt t/4)+e^{t/4}\bar\Phi(3\sqrt t/4)
           \le \frac{16}{3\sqrt{2\pi t}} e^{-t/32}
           \le 0.22 e^{-t/32},
\]
with \(\bar\Phi\) the standard normal upper tail.

After division by \(t^2\), integration of (12) from \(b/10\) to infinity gives
\[
          \frac{b J}{v}
           \ \ge\ \log 11-\frac{80}{b}
                    -\frac{3641\cdot50}{b^2}
                    -\frac{0.44\cdot3200}{b} e^{-b/320}>2.06 .
\]
Here \(b/(b+t)\le1\) suffices for the two algebraic errors and \(t^{-2}\le100/b^2\) for the tail error. The numerical bound uses \(b\ge1000,\ \log11>2.39,\ e^{-1000/320}<0.045\). In contrast,
\[
         \frac{2b C_i}{v}
                 \le\frac{2d}{d-1}\frac1{1-2\sqrt{20}/d}<2.03
\]
by (5). This completes both cases and proves (3).

## 6. Equality and the entropy statement

If equality holds, every \(U_i\) is a.s. constant. Each is concave and continuous on the interior of its projection, on which the marginal is positive, so these constants are actual top endpoints there. Equivalently, in \(\Omega\) the fiber in any single coordinate is a fixed interval whenever the remaining coordinates are interior. Starting at any positive interior point, the coordinates may be replaced one by one by arbitrary values strictly inside those intervals, preserving interior at every step. Closure gives a box. Thus the final body is a product of centered cubes.

Reverse the replacements of §2 one at a time. If the resulting body is a product of cubes then the previous block sections over interior points of the remaining projection had constant volume, hence were identical: all lie in the section over zero by sign symmetry and convexity. Equality for that common section in the one-block inequality forces a coordinate cube since its dimension is at least three. Closure recovers the preceding product, proving necessity throughout. Sufficiency is direct.

Finally, as in [the two-block proof, §6](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/sharp-cube-free-axis/BLOCKS.md), write the log-concave law with density proportional to \(e^{-V}\), taking a lower semicontinuous convex potential with minimum zero, allowing \(+\infty\). The sublevel sets are bounded by integrability and convexity, and the potential grows at least linearly outside a ball, by comparison along rays with a bounded positive sublevel containing an interior ball. For integers \(m\ge1000\) form the convex body
\[
                       V(x)/m+\|z\|_\infty\le1,
                            \qquad z\in\mathbb R^m .
\]
Its new block has all signed permutations. The marginal \(X_m\) on the original coordinates has density \(q_m/A_m\), \(q_m=(1-V/m)_+^m,\ A_m=\int q_m\), and each new coordinate has variance \(\mathbb E[(1-V(X_m)/m)^2]/3\). Applying (1) gives
\[
          \tfrac12\log\det(12\operatorname{Cov} X_m)
             \le \log A_m-\frac m2\log\mathbb E[(1-V(X_m)/m)^2].
\]
By \(q_m\le e^{-V}\) and dominated convergence, the covariances and the first two moments of the potential converge; passing to the limit gives (2).
