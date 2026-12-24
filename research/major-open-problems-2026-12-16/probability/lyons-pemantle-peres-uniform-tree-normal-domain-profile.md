# The Gaussian lookahead window extends to the whole normal domain of attraction

This supplements the [finite-variance Gaussian profile](lyons-pemantle-peres-uniform-tree-critical-optimal-profile.md) for the online model motivated by [Lyons–Pemantle–Peres, Question 3.6](https://rdlyons.pages.iu.edu/pdf/opentree7.pdf#page=10). The target is a uniformly chosen leaf of the depth-\(n\) Galton–Watson tree. At depth \(j\) a policy may see the entire tree up to depth \(\min(n,j+r+1)\), then choose the next edge irreversibly. The objective is expected conditional total variation, not a quenched profile or an unrestricted query bound.

**Theorem.** Suppose the nonconstant offspring variable \(Z\ge1\) has finite mean \(m>1\), and \(X=Z-m\) is in the domain of attraction of the normal law. Write \(L(t)=\mathbb E[X^2\mathbf 1_{\{|X|\le t\}}]\) and
\[
 b_N=\frac{L(mN)}{m^2N}.
\]
Define \(b_x\) by the same formula for real \(x>0\). If \(n b_{m^r}\to\tau\in[0,\infty]\), then the optimal error tends to \(2\Phi(\sqrt\tau/2)-1\), interpreted as 0 and 1 at the two endpoints. Proportional short-frontier sampling attains the limit. The result includes infinite variance. It gives the same leading \(\log_m n\) radius as finite variance, but with the exact slowly varying correction determined by \(n L(m^{r+1})/(m^{r+2})\).

## 1. Scalar asymptotics

By the [normal-domain criterion, Feller XVII.5; Bingham–Goldie–Teugels Theorem 8.3.1(i)](https://www.cambridge.org/core/books/regular-variation/A71D6C4A65CFC1806E1DB7109128A358), \(L\) is slowly varying and \(t^2\mathbb P(|X|>t)=o(L(t))\). We may floor \(L\) by a fixed small positive constant where needed, without altering it at large \(t\), and keep the same notation. This makes all \(b_N>0\). Potter bounds give finite moments of \(Z\) of every order strictly between 1 and 2, in particular the \(L\log L\) condition. Let \(x=mN\), \(V_N=(X_1+\cdots+X_N)/x\). For any continuous function \(F\) (possibly complex) on \([1/m-1,\infty)\) with \(F(y)=a y^2+o(y^2)\) near zero and \(F(y)=O(1+y^p)\) for some \(0<p<2\) at positive infinity,
\[
 \mathbb E F(V_N)/b_N\ \longrightarrow\ a.
 \tag{1}
\]
To prove this fix \(\epsilon>0\) and truncate each \(X_i\) to \(X_i1_{\{X_i\le\epsilon x\}}\), using that the negative tail is bounded. The full and truncated sums coincide off an event of probability \(N P(X>\epsilon x)=o(b_N)\). Integrating the tail using the little-o tail criterion and Potter bounds gives \(N\mathbb E[X;X>\epsilon x]/x=o(b_N)\) for each fixed \(\epsilon\). The truncated normalized sum has second moment \((1+o(1))b_N\) since \(L(\epsilon x)/L(x)\to1\), and its fourth moment is at most \(C\epsilon^2 b_N+O(b_N^2)+o(b_N)\). For the latter, center each summand, bound its fourth moment by its variance times \((\epsilon x+O(1))^2\), and expand the fourth power by independence. For fixed \(\delta>0\) the truncated normalized second moment on magnitudes greater than \(\delta\) is at most this fourth-moment bound divided by \(\delta^2\). The truncated second-moment contribution on the exceptional large-jump event is \(o(b_N)\) by Cauchy–Schwarz and its probability \(o(b_N)\). Consequently the full second moment on \(|V_N|\le\delta\), divided by \(b_N\), approaches 1 by \(N\to\infty\) followed by \(\epsilon\downarrow0\); the event where the two sums differ costs at most \(\delta^2 o(b_N)\) for the restricted full second moment.

On any compact set away from zero the full sum has probability \(o(b_N)\) in the same limit, by the exceptional-event bound and the truncated fourth moment. Uniformly for \(y\ge1\), splitting at a jump \(X_i>yx\) and using the variance bound for the remaining sum with nonpositive mean gives
\[
 \mathbb P(V_N>y)\le C N L(yx)/(yx)^2\le C_\zeta b_N y^{-2+\zeta}.
\]
Here the first term for an actual jump obeys the same bound by the tail criterion, uniformly once \(x\) is large. Choose \(0<\zeta<2-p\) and integrate to remove the large-\(y\) part for tests of the indicated growth. The negative values are uniformly bounded. These bounds and the Taylor expansion on \(|y|\le\delta\), followed by \(\delta\downarrow0\), prove (1).

Let \(U_N=1+V_N\). Under the ordinary law (minus) and the law tilted by \(U_N\) (plus), (1) with \(F(y)=(1+y)^{a_0+it}-1-(a_0+it)y\), \(a_0=0,1\), gives respectively
\[
 \mathbb E_\pm e^{it\log U_N}
 =1+b_N(-t^2\pm it)/2+o(b_N).
 \tag{2}
\]
The linear term vanishes by \(\mathbb EV_N=0\). The same test with \((\sqrt{1+y}-1)^2\), \((1+y)\log(1+y)-y\), and \((1+y)\log^2(1+y)\) respectively gives \(1-\mathbb E\sqrt{U_N}\ge c b_N\), \(0\le \mathbb E_+\log U_N\le Cb_N\), and \(\mathbb E_+(\log U_N)^2\le Cb_N\). The inequalities extend to all finite smaller \(N\) by strict Jensen, nonconstancy, \(b_N>0\), and the \(p\)-moments above.

## 2. Branching clock and optimal error

Use the notation and transition identities of the [logarithmic-lookahead companion](lyons-pemantle-peres-uniform-tree-log-lookahead.md): \(k=n-r\), \(W_j=Z_j/m^j\), \(N_j\) is the local frontier width before reveal \(j<k\), and \(u_j\) is the normalized revealed offspring sum. Under an actual policy the reveal is ordinary, and under \(Q_n=m^{-n}\mathbb P_{\rm GW}(dT)\,1_{\{v\in T_n\}}\) it is tilted by \(u_j\). The infinite-spine realization has marginal \(\widehat Q_{\rm tree}=W\,\mathbb P_{\rm GW}\) with \(W_j\to W>0\) and \(\mathbb E W=1\) by [Kesten–Stigum as stated in Lyons–Pemantle–Peres, Theorem A](https://arxiv.org/pdf/math/0404083). In particular the law of \(N_j\) under \(Q_n\) is size-biased \(Z_r\).

Under \(\widehat Q\), \(b_{Z_r}/b_{m^r}=W_r^{-1} L(mZ_r)/L(m^{r+1})\to1/W\) almost surely. Its tilted means equal \(\mathbb E_{\rm GW}[L(mZ_r)/L(m^{r+1})]\), which converge to 1: the ratio tends to 1 almost surely, is bounded by 1 for \(W_r\le1\) by monotonicity of \(L\), and by \(C_\eta W_r^\eta\) for \(W_r>1\) by Potter, with \(0<\eta<1\). These bounds imply uniform integrability from \(\mathbb E_{\rm GW}W_r=1\). The tilted limit has mean 1 as well, so tilted \(L^1\) convergence follows by nonnegativity. The triangular-spine averaging argument from the Gaussian companion then gives
\[
 (k b_{m^r})^{-1}\sum_{j<k}b_{N_j}\longrightarrow1
 \quad\text{in }L^1(\widehat Q)
\]
when \(r,k\to\infty\). Widths below \(K_n=\max(1,\lfloor m^{r/2}\rfloor)\) contribute a vanishing fraction in this normalized \(L^1\) calculation, by the same uniform integrability and \(Z_r/m^r\to W>0\). A bounded radius instead gives a divergent clock by ergodic averaging of \(b_{Z_r}>0\) along the spine. Since \(b_x\) varies with index \(-1\), \(r=O(\log n)\) and \(k\sim n\) whenever \(n b_{m^r}\) is bounded away from zero.

For a vanishing clock, the reverse relative-entropy calculation for the proportional policy bounds the \(W_n\)-weighted mean relative entropy by \(C\sum_j\mathbb E_{Q_n}b_{N_j}\le C'n b_{m^r}\), using the uniformly bounded tilted means computed above. Pinsker and \(W_n\to W>0\) finish. For a divergent clock, the Hellinger supermartingale of the logarithmic companion has compensator \(c\sum b_{N_j}\) by (1). Split it at a fixed clock cutoff and send the cutoff to infinity; the tilted affinity vanishes uniformly in all policies and removing \(\sqrt{W_n}\) is legitimate by \(W_n\to W>0\). This gives error one.

For a finite positive clock limit \(\tau\), use the stopped test of the Gaussian companion, with clock increments \(b_{N_j}\) instead of \(1/N_j\). For completeness, on retained widths at least \(K_n\), (2) is uniform up to \(o(b_{N_j})\), and the maximum clock increment tends to zero. At a clock bounded by a constant, telescoping the compensated characteristic exponent gives a score limit \(N(\pm c/2,c)\) when the clock tends to \(c\), by exactly the bounded-clock calculation in the companion. This holds under any fixed initial density \(1/W_J\) on the reference space, so \(L^1\) approximation of \(1/W_n\) by these densities transfers the plus result to ordinary-tree uniform sampling. For the all-policy converse stop at a deterministic \(0<c<\tau\); accept only if the real clock crosses and score is nonnegative. It crosses with probability tending to one under uniform. Under any policy, if needed append ordinary dummy reveals of width \(K_n\) solely to bound the test probability; they make its clock converge to \(c\) and do not enter the score on the event accepted by the real test. The gap between plus and minus Gaussian nonnegative probabilities gives \(2\Phi(\sqrt c/2)-1\); send \(c\uparrow\tau\).

For attainment the full proportional-policy log likelihood is \(\log(W_r/W_n)+\sum_{j<k}\log u_j\). The first term tends to zero, and discarded widths contribute a vanishing score in probability by the conditional first- and second-moment bounds following (2). The retained clock tends to \(\tau\); cap it at \(2\tau\) for the compensated characteristic proof and then remove the cap, costing a vanishing probability. Thus the log likelihood tends to \(N(\tau/2,\tau)\) under ordinary-tree uniform. The bounded test \((1-e^{-x})_+\) gives exactly \(2\Phi(\sqrt\tau/2)-1\), as in the finite-variance proof.

The proof concerns the exact sampling window, not the classical marginal offspring domain-of-attraction theorem. Searches using uniform leaf sampling, Galton–Watson lookahead, and normal-domain infinite variance did not find an earlier instance of this window.