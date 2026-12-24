# The Frieze–Pegden–Tkocz simplex threshold is \(e^\gamma\), with a Gaussian critical profile

**Exact source.** [Frieze–Pegden–Tkocz, *Random Volumes in d-Dimensional Polytopes*, Discrete Analysis 2020:15, after Theorem 1.7](https://arxiv.org/pdf/2002.11693v2#page=3) prove that \(\exp((\gamma-\varepsilon)d)\) samples capture asymptotically zero fraction of a simplex, and explicitly conjecture that \(e^\gamma\) is the sharp base. Their upper result is exponential for a larger unspecified base (the preprint Remark 1.6 gives \(300\)). Their half-space transfer Lemma 3.1 is used below. Their [Lemmas 3.2–3.3 and the following calculation, printed pp. 14–15](https://arxiv.org/pdf/2002.11693v2#page=14) already isolate the logarithmic-coordinate score: with \(m\) orthogonal-simplex coordinates \(x_i\), they bound \(\Lambda^*(x)\) below by \(\sum_{i\le m}\psi(m x_i)-\log m\), where \(\psi(t)=t-1-\log t\). On appending the slack as the \((m+1)\)-st barycentric coordinate, this agrees with our \(J_{m+1}\) up to an \(O_{\mathbb P}(1)\) term for a uniform point, since \(m\) times the slack converges to a mean-one exponential. The new comparison uses all barycentric coordinates, gives the exact upper bound \(q\le e^{-J}\) throughout the interior and a matching polynomial-loss lower bound, then identifies the Gaussian volume profile. [Pafis (August 2026)](https://arxiv.org/abs/2608.29972) proves a general pointwise \(O(\log d)\) comparison of uniform convex-body depth to that body's Cramér transform, but does not calculate the simplex transform distribution or state this threshold. Our direct homogeneous exponential comparison does not need that theorem. Targeted searches for this exact conjecture and its critical profile found no exact prior.

Let \(\Delta_{d-1}=\{y\ge0:\sum_{i=1}^{d}y_i=1\}\) and write \(\mu_d\) for its uniform probability measure. Let \(P_N\) be the convex hull of \(N\) independent \(\mu_d\)-samples. Define \(\gamma\) to be Euler's constant, and \(\sigma^2=\pi^2/6-1\). **Theorem.** For any \(s\in\mathbb R\), if
\[
      \log N=\gamma d+s\sqrt d+o(\sqrt d),
\]
then
\[
         \mu_d(P_N)\ \longrightarrow\ \Phi(s/\sigma)
\tag{1}
\]
in probability and in all finite \(L^q\) (\(\Phi\) is the standard normal cdf). The same proof gives the limits 0 or 1 whenever \((\log N-\gamma d)/\sqrt d\to-\infty\) or \(+\infty\), respectively. In particular this proves the proposed \(e^\gamma\) threshold. Replacing the ambient barycentric count \(d\) by the simplex dimension \(d-1\) changes the critical centering only by \(O(1)\). Affine invariance gives the assertion for every simplex.

## 1. Uniform logarithmic depth

For interior \(y\in\Delta_{d-1}\), put
\[
         J_d(y)=-\sum_{i=1}^d \log(d y_i),\qquad
         q_d(y)=\inf_{H\ni y}\mu_d(H),
\]
where the infimum is over closed affine half-spaces of the simplex's affine hull. We prove
\[
        \frac{c}{d}\,e^{-J_d(y)}\ \le q_d(y)\le e^{-J_d(y)}
\tag{2}
\]
with absolute \(c>0\). It suffices to take half-spaces whose bounding hyperplane contains \(y\). If \(Y=E/\sum_i E_i\) with independent mean-one exponentials \(E_i\), then \(Y\) is uniform by the Gamma–Dirichlet change of variables, and
\[
 P(v\cdot Y\ge0)=P(v\cdot E\ge0),\qquad v\cdot y=0.
\]
This homogeneous equivalence keeps the exact dependent simplex coordinates without approximating them by independent ones.

For \(w_i<1\) and \(w\cdot y=0\), \(\mathbb E e^{w\cdot E}=\prod_i(1-w_i)^{-1}\). Moreover
\[
 \sup_{w_i<1,\ w\cdot y=0}\sum_i\log(1-w_i)=J_d(y).
\tag{3}
\]
Indeed \(c_i=d y_i(1-w_i)>0\) sum to \(d\), so \(\sum\log(1-w_i)=J_d(y)+\sum\log c_i\le J_d(y)\) by the arithmetic-geometric mean inequality. Equality is attained by \(w_i=1-(d y_i)^{-1}\). Markov's inequality at this vector proves the upper bound in (2), and if \(w=0\) the bound is just \(q_d\le1\).

For the lower bound fix a nonzero \(v\) with \(v\cdot y=0\); it has coordinates of both signs. The scalar \(v\cdot E\) has a log-concave density by independence, scaling and convolution. If its mean is nonnegative, the probability of being nonnegative is at least the mass above its mean, at least \(1/e\) by the one-dimensional Grünbaum inequality. Otherwise tilt by \(t v\) for the unique \(t>0\) making the tilted mean zero: the log mgf \(-\sum_i\log(1-t v_i)\) is strictly convex, its initial derivative is negative, and its derivative tends to \(+\infty\) as \(t\uparrow1/\max v_i\). Put \(w=t v\) and \(a_i=w_i/(1-w_i)>-1\). Under the tilt the coordinates are independent rate-\((1-w_i)\) exponentials, and
\[
      Z=w\cdot E\quad\text{has}\quad
      \mathbb E_{\rm tilt}Z=\sum_i a_i=0,\qquad
      \operatorname{Var}_{\rm tilt} Z=\sum_i a_i^2\le4d^2.
\]
The last bound uses \(\sum |a_i|=2\sum_{a_i<0}|a_i|\le2d\). The tilt law of \(Z\) is again nondegenerate log-concave. Any centered real log-concave variable with standard deviation \(b>0\) places at least \(c/(1+b)\) mass on \([0,1]\): rescale to variance one and use the absolute lower density bound in a fixed neighborhood of zero (e.g. Lemma 5.5(b) and Theorem 5.14(a), \(n=1\), of [Lovász–Vempala](https://faculty.cc.gatech.edu/~vempala/papers/logcon.pdf)). Changing back from the tilt, restricting to \(0\le Z\le1\), yields
\[
 P(v\cdot E\ge0)=\mathbb E e^{w\cdot E}\,\mathbb E_{\rm tilt}[e^{-Z}1_{\{Z\ge0\}}]
 \ge \frac{c}{d}\prod_i(1-w_i)^{-1}
 \ge \frac{c}{d}e^{-J_d(y)}
\]
by (3). This proves (2) in all directions with no boundary regularity assumption on the test point beyond strictly positive coordinates. Boundary points have zero \(\mu_d\)-measure.

## 2. The Gaussian depth window and the random hull

For a uniform \(Y\) represented by \(E\) as above, put \(\bar E=d^{-1}\sum E_i\). Then
\[
 \frac{J_d(Y)-\gamma d}{\sqrt d}
 =\frac1{\sqrt d}\sum_{i=1}^d\big(E_i-1-\log E_i-\gamma\big)+o_{\mathbb P}(1).
\tag{4}
\]
Indeed \(J_d(Y)=d\log\bar E-\sum\log E_i\), and \(d(\log\bar E-\bar E+1)=O_{\mathbb P}(1)\). The summand has mean zero and variance \(\pi^2/6-1\): \(\operatorname{Var}(\log E_i)=\pi^2/6\) and \(\operatorname{Cov}(E_i,\log E_i)=1\) follow by differentiating the Gamma integral. The ordinary iid CLT gives (4)'s normal limit.

For clarity fix the critical range \(\log N=\gamma d+O(\sqrt d)\). Let \(A_-\) and \(A_+\) be the deterministic sets \(J_d\le\log N-6\log d\) and \(J_d\le\log N+6\log d\). For \(y\notin A_+\), if \(y\in P_N\) then some sample lies in every closed half-space containing \(y\), so (2) and the union bound give \(P(y\in P_N)\le N e^{-J_d(y)}\le d^{-6}\). For \(y\in A_-\), its depth is at least \(c d^5/N\). The usual random-hull estimate in affine dimension \(d-1\), [Frieze–Pegden–Tkocz Lemma 3.1 and its pointwise proof](https://arxiv.org/pdf/2002.11693v2#page=14), is
\[
 P(y\notin P_N)
   \le 2\binom{N}{d-1}(1-q_d(y))^{N-d+1}.
\]
Indeed on the complement of the hull a facet separates \(y\), almost surely defined by \(d-1\) affinely independent samples. Given them, one of the two half-spaces they delimit contains \(y\), and has mass at least \(q_d(y)\); the other samples must all miss it. Boundary coincidences have probability zero under the continuous simplex law. For \(y\in A_-\), the logarithm of this bound is at most \(O(d\log N)-c' d^5\), tending uniformly to \(-\infty\).

Integration shows \(\mathbb E\,\mu_d(A_-\setminus P_N)=o(1)\) and \(\mathbb E\,\mu_d(P_N\setminus A_+)=o(1)\). In fact the random hull has vanishing symmetric-difference mass in probability from the deterministic entropy sublevel set \(\{J_d\le\log N\}\), since (4) makes the intervening deterministic strip of width \(12\log d=o(\sqrt d)\) have mass \(o(1)\). Equation (4) then gives (1). Boundedness gives all finite \(L^q\). Finally couple sample sizes by initial segments of one infinite sequence: if the normalized logarithmic size tends to either infinity, comparison to arbitrary fixed \(s\) in (1), followed by \(s\to\pm\infty\), gives the endpoint limits without any further rate restriction.
