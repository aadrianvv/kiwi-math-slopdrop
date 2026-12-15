# Kuperberg's polar inner product with all the symmetries of the cube

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r499.md). This is not peer review or formal verification.



## 1. Statement and antecedents

Let \(K\subset\mathbb R^n\) be a convex body invariant under all coordinate sign changes and permutations (a **1-symmetric** body). Put \(K^\circ=\{y:x\cdot y\le1\text{ for all }x\in K\}\). Let \(X,Y\) be **independent**, uniform on \(K,K^\circ\), respectively. Write
\[
 \begin{split}
 \phi(K)&=\mathbb E(X\cdot Y)^2,\\
 p_K(c)&=\mathbb P(X\cdot Y\ge c),\\
 q_K(c)&=\mathbb P(X\cdot Y\ge c\|X\|_K\|Y\|_{K^\circ}).
 \end{split}
\]
Here \(\|\cdot\|_K\) is the gauge. Write \(B^n\) for the Euclidean unit ball and \(\bar\Phi\) for the upper standard normal tail.

[Kuperberg, Conjecture 5.1 and the two proposals following it](https://arxiv.org/pdf/math/0610904#page=10) asked whether ellipsoids maximize these quantities for centrally symmetric bodies. For \(\phi\) the proposed bound was \(n/(n+2)^2\), attained by the ball and its linear images. **The general conjecture was already refuted.** [Klartag, Proposition 1.5 and §5](https://arxiv.org/pdf/1710.08084#page=5) produced an unconditional body with \(\phi\) bounded below by an absolute positive constant, using a distinguished axis. On the same page he pointed out that the \(O(1/n)\) order and approximate Gaussian behavior do hold with full cube symmetry, suggesting that the precise conjecture or even the stronger versions might survive there. The \(\ell_p^n\) unit balls satisfy the normalized second-moment bound by [Alonso-Gutiérrez, Theorem 1.1 (2008)](https://arxiv.org/pdf/0710.5907#page=2). [AIM 2010 Problem 17, p. 3](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=3) restates the variance question and lists separate unnormalized integral and level-set variants. The unnormalized second-moment integral inequality for unconditional bodies is credited to [Ball (1988)](https://doi.org/10.1007/BFb0081743) by Alonso-Gutiérrez. The assertions below concern the normalized second moment and the two probabilities \(p_K,q_K\) defined above, not those other variants, Mahler volume, or slicing.

**Theorem.** In the class of 1-symmetric bodies, the sharp asymptotic is
\[
                  \lim_{n\to\infty}\ \sup_K n\phi(K)
                                  =\frac{32}{27}.                 \tag{1}
\]
For every fixed \(t>0\),
\[
 \lim_{n\to\infty}\ \sup_K p_K(t/\sqrt n)
       =\lim_{n\to\infty}\ \sup_K q_K(t/\sqrt n)
       =\bar\Phi\!\left(\sqrt{27/32}\ t\right).                   \tag{2}
\]
One sequence \(K_n\) realizes these limits and, for **every fixed** \(0<c<1\), satisfies
\[
       \liminf_{n\to\infty}\frac1n
          \log\frac{p_{K_n}(c)}{q_{B^n}(c)}>0.                    \tag{3}
\]
Since \(q_K(c)\ge p_K(c)\) in this range, both tail comparisons with ellipsoids fail exponentially, even when the threshold is fixed away from the central-limit scale. The threshold in (3) is fixed before taking the limit; no claim of uniformity up to the endpoints is intended.

The exact constant comes from the angle of the uniform and exponential quantile functions. The upper bound uses full permutation symmetry in conjunction with polarity; the lower bound puts almost the whole volume of a cube and of a scaled cross-polytope in one polar pair.

## 2. A sharp angle inequality

Let \(u(t)=t,\ v(t)=-\log(1-t)\) on \(0<t<1\). Write
\(\cos(f,g)=\int fg/(\|f\|_2\|g\|_2)\) for nonzero real \(L^2(0,1)\) functions.

**Lemma.** Suppose \(f,g\) are the quantiles of absolute values of two nondegenerate symmetric log-concave real random variables. Then
\[
             \cos(f,g)\ \ge\ \cos(u,v)=\frac{3\sqrt6}{8}=:a.     \tag{4}
\]

In fact their positive quantiles are locally absolutely continuous. Each, say \(f\), has \(f/u\) nondecreasing and \(f/v\) nonincreasing. For the first assertion the positive half-density is nonincreasing, so the distribution function of the absolute value is concave, its inverse convex and zero at zero. For the second, the survival function of the absolute value is log-concave by integration of the log-concave density on the positive half-line (Prékopa's theorem). Thus the negative log survival is convex and zero at zero. Its inverse is \(s\mapsto f(1-e^{-s})\), concave and zero at zero. The local regularity follows also from convexity of the quantiles inside the interval.

Construct \(F,G>0\) with
\[
   (\log F)'=\min((\log f)',(\log g)'),\qquad
   (\log G)'=\max((\log f)',(\log g)')
\]
by integration from \(1/2\), choosing initial values with \(FG=fg\). Both logarithmic derivatives are between \((\log u)'\) and \((\log v)'\) almost everywhere. In particular \(F,G\) are nondecreasing and at most a constant times \(v\) near 1, hence in \(L^2\). The ratios \(F/u,\ G/F,\ v/G\) are nondecreasing. For any \(s,t\in(0,1)\),
\[
 |\log(f/g)(s)-\log(f/g)(t)|
       \le |\log(F/G)(s)-\log(F/G)(t)|.
\]
Indeed the latter integrates the absolute difference of the logarithmic derivatives. Multiplying the cosh comparison by \(f(s)g(s) f(t)g(t)\) and integrating gives
\[
            \|f\|_2^2\|g\|_2^2\le\|F\|_2^2\|G\|_2^2 .
\]
Thus \(\cos(f,g)\ge\cos(F,G)\). If \(B/A\) and \(C/B\) are nondecreasing for positive \(L^2\) functions, then
\[
          \cos(A,C)\le\cos(A,B)\cos(B,C).
\]
This is the nonpositive covariance of \(A/B\) and \(C/B\) under the probability measure proportional to \(B^2\), by opposite monotonicity. Applying it successively along \(u,F,G,v\) gives \(\cos(u,v)\le\cos(F,G)\). Finally \(\int uv=3/4,\ \|u\|_2^2=1/3,\ \|v\|_2^2=2\). This proves (4).

## 3. Order statistics and the upper bound

We record the needed concentration with the uniformity in the varying body made explicit. If \(Z\) is uniform in a 1-symmetric convex body, scaled so \(\mathbb E Z_1^2=1\), let \(f\) be the quantile of \(|Z_1|\), and \(f_Z\) the step function on \(n\) equal intervals of its coordinate magnitudes **in increasing order**. Then
\[
                       \mathbb E\|f_Z-f\|_2^2=o(1)               \tag{5}
\]
along every sequence of these bodies.

Indeed, for a Lipschitz \(b\) on the positive half-line, use [Klartag, Theorem 1.3, \(k=2\), unconditional test functions](https://arxiv.org/pdf/1104.2791#page=3), the weighted Poincaré inequality
\(\operatorname{Var}(F(Z))\le4\mathbb E\sum_i Z_i^2|\partial_i F(Z)|^2\).
The uniform density is log-concave and unconditional; its negative log on the positive orthant is increasing in each variable and remains convex after coordinate squaring. Thus
\[
     \operatorname{Var}\left(\frac1n\sum_{i=1}^n b(|Z_i|)\right)
                           \le 4\,\operatorname{Lip}(b)^2/n .     \tag{6}
\]
The scalar marginal is symmetric log-concave by Prékopa's theorem. Its absolute-value survival at 2 is at most \(1/4\) by the second moment, hence at \(r\ge2\) at most \(4^{-r/2}\) by log-concavity. In particular all fixed positive moments are bounded uniformly.

To verify (5), take any subsequence, extracting a further one on which the marginal laws of the magnitudes converge weakly, necessarily with convergence of their second moments by the tail bound. The empirical laws converge weakly in probability to the same limit by (6), for instance by a countable convergence-determining family of bounded Lipschitz functions and subsequence extraction. Their second moments converge in probability to one as well: apply the same weighted inequality to \(n^{-1}\sum Z_i^2\), with variance at most \(16\mathbb E Z_1^4/n\). On a further subsequence both convergences hold almost surely. In one dimension weak convergence and convergence of second moments give convergence of quantiles in \(L^2(0,1)\): the quantiles converge at continuity points of the limiting quantile, their bounded \(L^2\) norms give weak \(L^2\) convergence, and the norms converge. This applies to both laws. Finally \(\|f_Z\|_2^2=n^{-1}\sum Z_i^2\) has bounded second moment, so the conclusion holds in expectation. The subsequence argument proves (5).

Return to \(X,Y\). Set \(\alpha^2=\mathbb E X_1^2,\ \beta^2=\mathbb E Y_1^2\) and \(Z=X/\alpha,\ W=Y/\beta\). The polar is again 1-symmetric. Since its coordinate magnitudes may be arbitrarily permuted and signed, polarity gives
\[
             n\alpha\beta\int_0^1 f_Z(t) f_W(t)\,dt\le1.         \tag{7}
\]
By (5) and Cauchy–Schwarz the expected integral differs by \(o(1)\) from the inner product of the two marginal quantiles. Their norms are one, so (4) gives
\[
           n\alpha\beta\le (a-o(1))^{-1},\qquad
              n\phi(K)=(n\alpha\beta)^2\le 32/27+o(1).           \tag{8}
\]
The moment identity uses independence and the scalar covariance matrices.

## 4. Simultaneously retaining the two typical sets

Put
\[
          C_n=[-\sqrt3,\sqrt3]^n,\qquad
          D_n=\{z:\|z\|_1\le n/\sqrt2\},\qquad
          f_*=\sqrt3\,u,\quad g_*=v/\sqrt2 .
\]
For uniform \(x\in C_n,\ z\in D_n\) their magnitude quantiles \(f_x,f_z\) tend in probability in \(L^2\) to \(f_*,g_*\), respectively. For the cube this follows from the ordinary law of large numbers for empirical laws and second moments. For the cross-polytope take independent standard exponential variables \(E_0,\ldots,E_n\) and independent uniform signs \(\varepsilon_i\). Then
\[
                    z_i=\frac{n\varepsilon_i E_i}
                                  {\sqrt2\sum_{j=0}^n E_j}       \tag{9}
\]
is uniform on \(D_n\): the normalized exponential vector is uniform on the simplex by the change to sum and proportions, whose Jacobian is the \(n\)-th power of the sum. Apply the same law of large numbers and note that \(n/\sum E_j\to1\). In particular \(\|f_*\|_2=\|g_*\|_2=1\) and \(\int f_*g_*=a\).

Choose any deterministic \(\eta_n>0\) decreasing to zero slowly enough that the sets
\[
    T_n=\{x\in C_n:\|f_x-f_*\|_2\le\eta_n\},\qquad
    S_n=\{z\in D_n:\|f_z-g_*\|_2\le\eta_n\}
\]
have respective relative volumes tending to one. Such a common sequence follows by taking tolerance \(1/k\) once both failure probabilities are below \(1/k\) for all subsequent dimensions. Set
\[
 \begin{split}
     b_n&=(a+2\eta_n+\eta_n^2)^{-1},\qquad
     L_n=(b_n/n)D_n,\\
     K_n&= C_n\cap\{x:x\cdot(b_n z/n)\le1\ \text{for all }z\in S_n\}.
 \end{split}                                                     \tag{10}
\]
The bodies are 1-symmetric by the definition of the sets. By rearrangement and Cauchy–Schwarz, every \(x\in T_n,\ z\in S_n\) satisfies
\[
             \frac{x\cdot z}{n}\le\int f_x f_z
                               \le a+2\eta_n+\eta_n^2.
\]
Consequently \(T_n\subset K_n\). Conversely \((b_n/n)S_n\subset K_n^\circ\). For all sufficiently large \(n\), \(L_n^\circ=[-\sqrt2/b_n,\sqrt2/b_n]^n\subset C_n\) because \(b_n\to1/a\). This smaller cube satisfies every constraint in (10), so \(K_n^\circ\subset L_n\). In particular
\[
       \frac{|K_n|}{|C_n|}\to1,\qquad
       \frac{|K_n^\circ|}{|L_n|}\to1.                             \tag{11}
\]

For the unit-scale cube the coordinate variance is one; for \(D_n\) it is \(n^2/((n+1)(n+2))\to1\) by (9), with uniformly bounded fourth moment by the same simplex integration (the fourth moment is \(6n^4/\prod_{k=1}^4(n+k)\)). Hence conditioning on subsets of relative volume tending to one preserves these limits, by Cauchy–Schwarz. Therefore the coordinate variances for \(K_n,K_n^\circ\) are \(1+o(1)\) and \((b_n/n)^2(1+o(1))\). This gives \(n\phi(K_n)\to a^{-2}=32/27\), proving (1).

## 5. Central-scale tails

For completeness, the approximate Gaussian behavior in this symmetry class can be seen directly in the same notation. With standardized \(Z,W\) as in §3,
\[
                     n^{-1/2}\sum_i Z_i W_i
                          \ \Longrightarrow\ N(0,1)              \tag{12}
\]
along every sequence. The signs of the products are independent uniform signs conditionally on the magnitudes. Their conditional normalized variance is \(V_n=n^{-1}\sum_i Z_i^2W_i^2\). We have \(V_n\to1\) in probability. Indeed by permutation symmetry insert an independent uniform random permutation of the \(W_i\). Given both arrays before permutation the conditional expectation is the product of the two empirical second moments, tending to one by §3. The conditional variance is
\[
 \frac{1}{n-1}
    \left(\frac1n\sum_i(Z_i^2-\overline{Z^2})^2\right)
    \left(\frac1n\sum_i(W_i^2-\overline{W^2})^2\right)
\]
by sampling without replacement, where the bars denote empirical means. Its expectation is \(O(1/n)\) by independence and the fourth-moment bounds. Also \(\mathbb E[n^{-2}\sum_i Z_i^4W_i^4]=O(1/n)\). Conditional on magnitudes, expanding the product of cosines at each fixed Fourier argument thus gives convergence in probability to the standard normal characteristic function (the fourth-order error sum tends to zero and so does the largest coefficient). Boundedness gives the same convergence after averaging. This proves (12).

Now \(\sqrt n X\cdot Y\) is the left side of (12) times \(n\alpha\beta\). Both gauges in the denominator for \(q_K\) converge to one in probability, since each has distribution function \(r^n\) on \([0,1]\). Along a subsequence with \(n\alpha\beta\to b\), both tail probabilities at threshold \(t/\sqrt n\), \(t>0\), therefore tend to \(\bar\Phi(t/b)\) for \(b>0\) and to zero for \(b=0\). Equation (8) bounds every such limit by \(\bar\Phi(at)\); (10) attains it. Taking subsequences of approximate maximizers gives (2).

## 6. Fixed positive thresholds

Let \(\Phi\) be the standard normal distribution function, with density \(\varphi\). Write \(U\) for the increasing map from the standard normal to the uniform distribution on \([-\sqrt3,\sqrt3]\), and \(V\) for the increasing map to the centered Laplace distribution of variance one. Thus
\[
                U(g)=\sqrt3(2\Phi(g)-1),\qquad
       V(h)=-\frac{\operatorname{sgn}(h)}{\sqrt2}
                               \log(2\bar\Phi(|h|)).
\]
For standard Gaussian \(G,H\) of correlation \(r\in[0,1]\) set \(F(r)=\mathbb E[U(G)V(H)]\). Then \(F(0)=0,\ F(1)=a\), the latter by the same quantile integral as in §4. We claim
\[
                             F(r)>ar\quad(0<r<1).                \tag{13}
\]
In fact \(F\) is continuous on this closed interval and strictly concave. For \(0<r<1\),
\[
                F'(r)=\mathbb E[U'(G)V'(H)].
\]
This follows by the identity \(\partial_r\varphi_r=\partial_g\partial_h\varphi_r\) for the joint normal density, by direct differentiation and two integrations by parts. Here \(U'=2\sqrt3\,\varphi\), while \(V'(h)=\varphi(h)/(\sqrt2\,\bar\Phi(|h|))\) is strictly increasing in \(|h|\), since \(\bar\Phi(s)/\varphi(s)=\int_0^\infty e^{-st-t^2/2}\,dt\) is strictly decreasing for \(s\ge0\). Restricting that integral to \([0,(1+s)^{-1}]\) shows \(V'\) grows at most linearly, justifying the integrations and continuity (use \(H=rG+\sqrt{1-r^2}\,G'\) for an independent standard normal \(G'\)). Weighting by \(U'(G)\) and normalizing makes \(G\) normal of variance \(1/2\) and leaves the conditional law of \(H\) given \(G\) unchanged. Thus \(F'(r)\) is a fixed positive constant times
\(\mathbb E V'(\sqrt{1-r^2/2}\,G')\), strictly decreasing. This proves (13).

Fix \(0<c<1\). By (13) choose \(0<r<c\) such that \(F(r)>ca\). Take \(n\) independent pairs \(G_i,H_i\) with this correlation and an extra independent standard exponential \(E_0\). Denote this law by \(\mathbb P_r\) and the law with zero correlation by \(\mathbb P_0\). In both cases let
\[
        x_i=U(G_i),\qquad
        z_i=\frac{n V(H_i)}{E_0+\sum_j\sqrt2\,|V(H_j)|},
                      \qquad y=b_n z/n.
\]
The marginals of \(x,z\) are uniform on \(C_n,D_n\) by (9), and under \(\mathbb P_0\) they are independent. Under \(\mathbb P_r\) the law of large numbers gives
\[
                  x\cdot y\ \longrightarrow\ F(r)/a>c
                              \quad\text{in probability}.
\]
Also \(\mathbb P_r(x\in T_n,z\in S_n)\to1\) by the marginal laws. Thus the event
\(\mathcal E_n=\{x\in K_n,\ y\in K_n^\circ,\ x\cdot y\ge c\}\)
has \(\mathbb P_r\)-probability tending to one.

The normalized log likelihood \(n^{-1}\log(d\mathbb P_r/d\mathbb P_0)\) converges under \(\mathbb P_r\) to \(I(r)=-\tfrac12\log(1-r^2)\) by the law of large numbers: the expectation of the difference of quadratic terms in the two Gaussian log densities is zero. Restricting to log likelihood at most \(n(I(r)+\varepsilon)\) therefore gives
\[
                    \liminf_n n^{-1}\log\mathbb P_0(\mathcal E_n)
                            \ge -I(r).
\]
Under \(\mathbb P_0\) the uniform product law on \(C_n\times L_n\), conditioned on \(K_n\times K_n^\circ\), is precisely the required uniform product. Hence \(p_{K_n}(c)\ge \mathbb P_0(\mathcal E_n)\) for all sufficiently large \(n\).

Finally \(q_{B^n}(c)\) is the upper tail of the first coordinate of a uniform unit vector. Its density is proportional to \((1-t^2)^{(n-3)/2}\) for \(-1<t<1\), so \(n^{-1}\log q_{B^n}(c)\to-I(c)\) (integrate also over \([c,c+\varepsilon]\) for the lower bound; the normalizing factor has subexponential growth). Thus the liminf in (3) is at least \(I(c)-I(r)>0\), as asserted.
