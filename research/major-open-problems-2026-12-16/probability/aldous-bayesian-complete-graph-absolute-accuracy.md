# The absolute-accuracy threshold for Aldous's dense Bayesian graph gap

Same-package companion to [the random posterior observation window](aldous-bayesian-complete-graph-posterior-crossover.md) for [Aldous's graph-Laplacian question](https://www.stat.berkeley.edu/~aldous/Research/OP/gap_ion.html), referring to [Aldous–Li, 2018](https://doi.org/10.1007/s10955-017-1838-3). The population is exactly the proper independent rate-one exponential prior on the unrescaled weighted \(K_n\), not deterministic unknown rates or another graph family. The base note's natural Gumbel-fluctuation scale differs from absolute error on these raw weights. The new statement is a conditional normal approximation and the exact threshold for absolute accuracy in this population. We use the base note's exponential degree estimates and Schur proof, crediting there the earlier marginal Laplacian edge results, and use [Tropp, 2012, §6](https://arxiv.org/pdf/1004.4389#page=24) for matrix concentration. The scope is one-time posterior laws for deterministic \(t_n\); no multi-time coupling of posterior draws is claimed.

## 1. Statement

Observe independent Poisson rate-\(W_e\) counts through time \(t=t_n\), with true weights \(W_e\) iid \(\mathrm{Exp}(1)\). Write \(\widehat W_e=(1+N_e)/(1+t)\) for the conditional mean edge weight, \(\widehat\gamma=\gamma(\widehat W)\) for the gap of the posterior-mean-weight graph, and \(\gamma=\gamma(W)\) for the true gap. All Laplacians and gaps use the raw edge weights. If
\[
 t_n/(\log n)^3\longrightarrow\infty,
\]
then the conditional law given the counts of
\[
 \sqrt{t_n/n}\,(\gamma-\widehat\gamma)
 \tag{1}
\]
converges **in probability in Kolmogorov distance** to standard normal. Hence for each fixed \(x\ge0\), over all count-based estimators (even independently randomized),
\[
 \sup_{\widetilde\gamma}
 \Pr\bigl(|\gamma-\widetilde\gamma|\le x\sqrt{n/t_n}\bigr)
   \longrightarrow 2\Phi(x)-1,
 \tag{2}
\]
and the gap of the posterior-mean-weight graph attains this limit.

In particular, \(t_n/n\to\infty\) is necessary and sufficient for some estimator to have raw absolute error \(o_{\mathbb P}(1)\). If \(t_n/n\to \kappa\in(0,\infty)\), the limit of the best success probability at any fixed raw error tolerance \(R>0\) is \(2\Phi(R\sqrt\kappa)-1\). If \(t_n/n\to0\), the best success probability at each such tolerance tends to zero, with no restriction on the growth of \(t_n\). In the linear window the raw error of a proper posterior draw tends to \(\mathrm N(0,2/\kappa)\). A draw from the normalized flat-prior rule at that same time, on the same true exponential population, instead has raw signed error tending to \(\mathrm N(1/\kappa,2/\kappa)\). Both rules give absolute consistency when \(t_n/n\to\infty\). Dividing all edge weights by \(n\) and restoring physical Poisson time changes raw gap tolerance \(R\) here to \(R/n\) and changes the exposure to physical time divided by \(n\); this is not a claim that constant tolerance for the order-one normalized gap needs this long.

## 2. Two separated low eigenvalues and localization

Use \(m=n-1\), \(a_n=\sqrt{2\log n}\), \(b_n=a_n-(\log\log n+\log(4\pi))/(2a_n)\), and let \(M=D+A\) be the base note's centered fluctuation matrix for \(W\). Here \(D_i=(m-\sum_{j\ne i}W_{ij})/\sqrt m\) and \(A_{ij}=(W_{ij}-1)/\sqrt m\), with \(A_{ii}=0\). The ordered \(D_{(1)}\ge D_{(2)}\) satisfy
\[
 \big(a_n(D_{(1)}-b_n),a_n(D_{(2)}-b_n)\big)\ \Longrightarrow\
 (\xi_1,\xi_2),
 \tag{3}
\]
the first two points in decreasing order of a Poisson point process of intensity \(e^{-z}dz\). To see this directly, use the base note's §2 with one replica and finitely many disjoint score intervals \((x_j,x_{j+1}]\), possibly ending at infinity. Each one-row interval has limiting intensity given by the difference of the corresponding tail intensities. Conditioning on the internal edges of a fixed number of rows yields a product to relative first order, by the same uniform threshold squeeze at both finite endpoints and the \(o(n^{-k})\) internal exceptional probability. Mixed factorial moments of the disjoint counts tend to those of independent Poisson counts. The latter determine their joint law: factorial moments equal ordinary integration of polynomials, moments of each fixed power are uniformly integrable by a higher moment, and the independent Poisson law has an mgf around the origin. Counts in \((y,x]\) and \((x,\infty)\) identify the joint cdf in (3) for \(x\ge y\); for \(x<y\) only the highest score constraint matters. In particular \(\xi_1-\xi_2>0\) almost surely.

We show why the same proof controls the second eigenvalue and localization, not only the top eigenvalue. Fix \(K>0\) and consider all \(q\) in \([b_n-K/a_n,b_n+K/a_n]\). Use \(I,J\) and the two-level threshold sets of the base note's §3. With probability tending to one the \(J\)-block \(qI_J-M_{JJ}\) is positive definite on this interval. In that proof the same deterministic bounds apply uniformly in \(q\): \(q/a_n\to1\) uniformly, the two inverse norms are \(O_\eta(a_n^{-1})\), the central diagonal-resolvent error is at most \(C\delta/a_n\), and the exceptional block estimate is independent of \(q\). Thus taking the same \(n\)-then-\(\delta\) limit,
\[
 \sup_q\bigl\|D_I+A_{II}+A_{IJ}(qI_J-M_{JJ})^{-1}A_{JI}
              -(D_I+a_n^{-1}I_I)\bigr\|=o_{\mathbb P}(a_n^{-1}).
 \tag{4}
\]
On this event the number of eigenvalues of \(M\) strictly above \(q\) is the corresponding number for the Schur effective matrix preceding the subtraction in (4), by the inertia law for \(qI-M\). Consequently it lies between the numbers of \(D_i+a_n^{-1}\) strictly above \(q+\epsilon/a_n\) and \(q-\epsilon/a_n\) if the uniform error is at most \(\epsilon/a_n\); all these diagonal entries are in \(I\) since \(q\sim a_n\). Using the random test levels \(D_{(j)}+a_n^{-1}\pm2\epsilon/a_n\) for \(j=1,2\), taking \(K\) large by (3), and then \(\epsilon\downarrow0\), proves
\[
 \lambda_j(M)=D_{(j)}+a_n^{-1}+o_{\mathbb P}(a_n^{-1}),\qquad j=1,2.
 \tag{5}
\]
Both top eigenvalues are positive with probability tending to one. Hence the spacing \(\Delta\) between the first two eigenvalues of \(L(W)\) restricted to \(\mathbf1^\perp\) obeys \(\Delta^{-1}=O_{\mathbb P}(a_n/\sqrt n)\), interpreting the inverse of zero as infinity.

Let \(i_*\) maximize \(D_i\) and choose a unit vector \(v\) of the smallest eigenvalue of \(L(W)|_{\mathbf1^\perp}\), equivalently the largest eigenvalue \(\ell=\lambda_1(M)\) on the good event. The \(J\)-part of the eigenequation gives \(v_J=(\ell I_J-M_{JJ})^{-1}A_{JI}v_I\), so its norm tends to zero. On \(I\) substitute \(q=\ell\) in (4); \(\ell\) is in a tight window on the indicated scale by (5), and the residual of \((D_I+a_n^{-1}I_I-\ell I_I)v_I\) is \(o_{\mathbb P}(a_n^{-1})\). On the coordinates other than \(i_*\) the diagonal magnitudes are bounded below by \(D_{(1)}-D_{(2)}-o_{\mathbb P}(a_n^{-1})\), whose inverse is \(O_{\mathbb P}(a_n)\) by (3). Thus the mass off \(i_*\) tends to zero: \(|v_{i_*}|\to1\) in probability.

## 3. Perturbation by the conditional gamma noise

Let \(W'\) be an independent posterior replica given the counts. On one edge the usual exponential–Poisson integral gives \(\Pr(N=k)=t^k/(1+t)^{k+1}\) including the degenerate \(t=0\) interpretation. Summing the conditional gamma moment generating functions gives, for \(u,v\) in a neighborhood of zero,
\[
 \mathbb E e^{uW_e+vW'_e}=(1-u-v+uv/(1+t))^{-1}.
\]
Thus \(R_e=\sqrt{1+t}(W_e-W'_e)\) are independent symmetric unit-scale Laplace variables, of density \(e^{-|r|}/2\). For \(B_e=(e_i-e_j)(e_i-e_j)^\top\), the matrices \(R_e B_e\) meet Tropp's Theorem 6.2 with growth bound \(2\) and variance-proxy matrices \(4B_e\): \(B_e^p=2^{p-1}B_e\), while the scalar odd moments are zero and the even \(p\)-th moments are \(p!\). Since \(\sum_e B_e=nI-\mathbf1\mathbf1^\top\), the variance bound is \(4n\); using both signs and integrating the Bernstein tail (or using Tropp's Remark 6.5) gives \(\mathbb E\|\sum_e R_eB_e\|=O(\sqrt{n\log n})\). Conditional Jensen given \(W\) and the data, using that \(\mathbb E[W'\mid N,W]=\widehat W\), consequently gives
\[
 \|H\|=O_{\mathbb P}(\sqrt{n\log n/(1+t)}),\qquad
 H=L(W)-L(\widehat W).
 \tag{6}
\]
Markov's inequality suffices for (6) from the expectation bound.

Under the assumption of §1, \(\|H\|/\Delta=O_{\mathbb P}(\log n/\sqrt{1+t})=o_{\mathbb P}(1)\). Weyl's inequality yields the same spacing bound \(\widehat\Delta^{-1}=O_{\mathbb P}(a_n/\sqrt n)\) for \(L(\widehat W)|_{\mathbf1^\perp}\). Its unit lowest eigenvector \(\widehat v\), chosen measurably, has distance \(o_{\mathbb P}(1)\) from \(v\) up to sign: indeed project the eigenequation to \(v^\perp\) within \(\mathbf1^\perp\), where the inverse for the displaced \(L(W)\)-eigenvalue is \(O_{\mathbb P}(1/\Delta)\), and use (6). In particular \(|\widehat v_{i_*}|\to1\) in probability. On the high-probability event \(\|H\|\le\widehat\Delta/4\) the elementary simple-eigenvalue expansion gives
\[
 \left|\gamma-\widehat\gamma-\sum_e (W_e-\widehat W_e)(\widehat v_i-\widehat v_j)^2\right|
 \le 2\|H\|^2/\widehat\Delta.
 \tag{7}
\]
For example decompose the perturbed unit eigenvector as \(\alpha\widehat v+w\) with \(w\perp\widehat v\); Weyl and the complementary eigenequation yield \(\|w\|\le2|\alpha|\|H\|/\widehat\Delta\), with \(\alpha\ne0\). The \(\widehat v\) equation gives (7). Multiplying by \(\sqrt{t/n}\), the right side is \(O_{\mathbb P}((\log n)^{3/2}/\sqrt t)=o_{\mathbb P}(1)\).

Conditionally on \(N\), the linear term in (7) is a sum of independent centered gamma noises times fixed coefficients \(r_e=(\widehat v_i-\widehat v_j)^2\). The sums obey \(\sum_e r_e=n\), by the complete graph Laplacian on \(\mathbf1^\perp\), and \(0\le r_e\le2\). The normalized conditional variance is
\[
 \frac{t}{n(1+t)}\sum_e \widehat W_e(\widehat v_i-\widehat v_j)^4
 \ \longrightarrow\ 1 \quad\text{in probability}.
 \tag{8}
\]
Indeed, \(\max_e\widehat W_e=O_{\mathbb P}(\log n)\) by the exponential mgf and conditional Jensen, and \(\max_i |n^{-1}\sum_j\widehat W_{ij}-1|=o_{\mathbb P}(1)\) by the gamma row bounds for \(W\) and (6) controlling every diagonal difference. Among the edges incident to \(i_*\), put \(\widehat v_{i_*}^4\) in place of the fourth power at a total cost of \(O_{\mathbb P}(\log n)\sum_j O(|\widehat v_j|)=o_{\mathbb P}(n)\); the main term is \(n(1+o_{\mathbb P}(1))\). On other edges use \((u-v)^4\le8(u^4+v^4)\), the uniform degree bound \(O_{\mathbb P}(n)\), and \(\sum_{i\ne i_*}|\widehat v_i|^4=o_{\mathbb P}(1)\).

A centered \(\mathrm{Gamma}(k,1+t)\) with \(k\ge1\) has third absolute moment at most \(C k^{3/2}/(1+t)^3\), by its fourth centered moment \((3k^2+6k)/(1+t)^4\). Using \(k=(1+t)\widehat W_e\), the normalized Lyapunov sum in (7) is at most \(C n^{-3/2}(\max_e\widehat W_e)^{3/2}\sum_e r_e^3=O_{\mathbb P}((\log n)^{3/2}/\sqrt n)\). Conditional Berry–Esseen and (8) prove the Kolmogorov convergence in probability for the normalized linear term. For the remainder, its conditional probability of exceeding any fixed \(\epsilon>0\) in normalized magnitude tends to zero in probability, since the unconditional probability tends to zero by (7). The cdf squeeze with a shift of \(\epsilon\), then \(\epsilon\downarrow0\) and uniform continuity of \(\Phi\), transfers the conclusion to (1).

## 4. Decision consequences at all absolute-accuracy horizons

Uniform conditional cdf convergence bounds every conditional probability of an interval of fixed normalized radius \(x\) by the largest such Gaussian mass plus \(o_{\mathbb P}(1)\), uniformly over interval centers; left limits cause no problem since the limit cdf is continuous. That largest mass is \(2\Phi(x)-1\), achieved at the centered interval for the estimate \(\widehat\gamma\). Taking expectations gives (2). The same squeeze works when the radius tends to a finite limit; this proves the formula for a fixed raw tolerance if \(t_n/n\to\kappa\in(0,\infty)\). Conditional independence and (1) also imply joint convergence of any fixed number of centered normalized posterior replica errors to independent standard normals. Subtracting two yields the stated proper-draw law in the linear window; for the flat draw add \(\gamma(W')/t\), which tends to \(1/\kappa\) by the base note's relative gap limit. For \(t_n/n\to\infty\), multiplying the tight normalized errors by \(\sqrt{n/t_n}\) gives absolute consistency, and the flat correction also tends to zero.

To exclude every estimator at **all** sublinear horizons, couple the Poisson experiments by retaining their full histories, and compare \(t_n\) to \(T_n=\max(t_n,\sqrt n)\). Count sufficiency holds at every deterministic horizon, since arrival times conditional on the counts have laws independent of the rates. For fixed \(R>0\), partition the real line into half-open intervals \(B_j\) of length \(R\), and let \(q_j(s)=\Pr(\gamma\in B_j\mid\text{observations through }s)\). Conditional Jensen and the tower property give
\[
 \mathbb E\sum_j q_j(t_n)^2\le
 \mathbb E\sum_j q_j(T_n)^2
 \le \Pr(|\gamma_1(T_n)-\gamma_2(T_n)|\le R),
 \tag{9}
\]
where the gaps at right are two conditional independent posterior draws at the later time. Here \(T_n/n\to0\) and \(T_n/(\log n)^3\to\infty\), so (1) jointly for two replicas implies the last bound tends to zero: normalized difference converges to \(\mathrm N(0,2)\) and the normalized interval radius \(R\sqrt{T_n/n}\) vanishes. Every interval of radius \(R\) meets at most four of the \(B_j\)'s, so at the earlier time its posterior probability is at most \(4(\sum_j q_j(t_n)^2)^{1/2}\), uniformly over its center. By (9) its unconditional success bound tends to zero, for every count-based estimator or independently randomized output. Finally, if \(t_n/n\) does not diverge, take a subsequence on which it tends to a finite positive limit or zero. The corresponding sharp success limit precludes error \(o_{\mathbb P}(1)\). This finishes the absolute-error statement without imposing the technical CLT lower time bound on the impossibility direction.
