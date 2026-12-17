# The Denisov–Wachtel one-big-jump formula in a cone

Research draft, 17 December 2026. Independent proof audit passed; final priority checking remains separate. This addresses the explicit conjecture in Denis Denisov and Vitali Wachtel, [Random walks in cones](https://arxiv.org/pdf/1110.1254#page=6), *Annals of Probability* 43 (2015), pp. 992–1044, p. 996. The previous lower bound already used a single jump of order \(\sqrt n\). The new estimate suppresses survival with _only_ jumps smaller than an arbitrarily small multiple of \(\sqrt n\), on the correct rare-event scale. This paper concerns heavy tails of finite variance, not an attraction domain with a stable index below 2.

## Theorem

Let \(K=\{r\theta:r>0,\theta\in\Sigma\}\subset\mathbb R^d\), where \(d\ge2\) and \(\Sigma\) is a connected proper Lipschitz domain in \(S^{d-1}\), with complement of \(\overline\Sigma\) having nonempty interior. Define \(p=p(K)>0\) by
\[
p(p+d-2)=\lambda_1(\Sigma),
\]
where \(\lambda_1\) is the lowest Dirichlet eigenvalue of \(-\Delta_{S^{d-1}}\). Let the increments \(X_i\) be independent copies of a centered vector \(X\) of identity covariance, with multivariate regular variation of index \(\alpha\in(2,p)\) in the normalization
\[
 F(r)=\mathbb P(|X|>r),\quad F(ar)/F(r)\to a^{-\alpha},\qquad
 \frac{\mathbb P(X/r\in\cdot)}{F(r)}\xrightarrow{\rm vague}\nu
 \quad\text{on }\mathbb R^d\setminus\{0\}.
\]
Thus \(\nu\) is homogeneous of exponent \(-\alpha\), with \(\nu(|z|>a)=a^{-\alpha}\); in particular spheres of positive radius have zero \(\nu\)-mass.

For every fixed \(x\in K\), put \(Y_j=x+X_1+\cdots+X_j\), \(Y_0=x\), and \(\tau=\inf\{j\ge1:Y_j\notin K\}\). For standard Brownian motion starting at \(z\), put
\[
s(z)=\mathbb P_z(B_t\in K\ \text{for all }0\le t\le1),\qquad
\Theta=\int s(z)\,\nu(dz).
\]
Then \(\mathbb E_x\tau<\infty\), \(0\le\Theta<\infty\), and
\[
\boxed{\quad \lim_{n\to\infty}\frac{\mathbb P_x(\tau>n)}{F(\sqrt n)}
     =\mathbb E_x\tau\,\Theta .\quad}
\]
Moreover, \(\Theta>0\) if and only if \(\nu(K)>0\). Thus in the intended radial–angular power-law setting with positive interior tail mass, this proves the proposed \(n^{-\alpha/2}\mathbb E_x\tau\) asymptotic and gives its constant. For example, independence of \(R\) and \(\xi\) in \(X=R\xi\) with \(R\ge0\), \(|\xi|=1\), and \(\mathbb P(R>r)\sim Cr^{-\alpha}\) yields such a tail measure with angular distribution the law of \(\xi\); under the stated centering and covariance normalization the leading coefficient is \(C\Theta\). Positive angular mass of the unconditioned direction alone does not ensure interior tail mass if angle and radius are dependent. The original convex cones and \(C^2\) sections have the indicated Lipschitz boundary regularity. Neither convexity nor an analytic extension of the original spherical eigenfunction is needed here.

## 1. Widened spherical Lyapunov functions

Fix \(\alpha<\beta<p\). There is a smooth spherical domain \(U\) containing a neighborhood of \(\overline\Sigma\) with \(\lambda_1(U)>\beta(\beta+d-2)\). Indeed, smooth outer approximations \(U_l\) can be taken between \(\overline\Sigma\) and its \(1/l\)-neighborhood, by regular level sets of smooth approximations to distance, using the connected component containing \(\overline\Sigma\). To see \(\lambda_1(U_l)\to\lambda_1(\Sigma)\), extend their normalized first eigenfunctions by zero on the sphere and take a weak \(H^1\), strong \(L^2\) subsequence along a lower limit. The limit vanishes off \(\overline\Sigma\), has norm one, and belongs to \(H^1_0(\Sigma)\) by the Lipschitz boundary and zero-extension characterization. Its energy bounds the lower limit from below by \(\lambda_1(\Sigma)\); the reverse bound is domain monotonicity. The same \(U\) works at exponent 2.

Use the positive first eigenfunction \(m_U\) and a smooth angular cutoff \(0\le\eta\le1\) compactly supported in \(U\), equal to 1 in an open neighborhood of \(\overline\Sigma\). For \(\gamma=\beta\) or \(\gamma=2\), let
\[
 f_\gamma(y)=1+\chi(|y|)|y|^\gamma \eta(y/|y|)m_U(y/|y|),
\]
with a smooth radial cutoff \(\chi=0\) on \([0,1]\), \(\chi=1\) on \([2,\infty)\), \(0\le\chi\le1\). Extend the angular factor by zero off \(U\). The resulting \(f_\gamma\) is smooth and nonnegative on all of \(\mathbb R^d\), bounded above by \(C(1+|y|)^\gamma\) everywhere and below by \(c(1+|y|)^\gamma\) on \(K\). For \(y\in K\), \(r=|y|\ge 2\),
\[
 \Delta f_\gamma(y)
   =[\gamma(\gamma+d-2)-\lambda_1(U)]r^{\gamma-2}m_U(y/r)
   \le-c r^{\gamma-2}.
\]
Choose \(0<h<1/4\) so the ball \(\{|w-y|\le hr\}\) has directions in the neighborhood where \(\eta=1\), for all \(y\in K\). For \(r\ge4\), the first three derivatives there are bounded by \(C r^{\gamma-1},C r^{\gamma-2},C r^{\gamma-3}\), respectively.

Let \(P_M f(y)=\mathbb E[f(y+X);\,y+X\in K,\ |X|\le M]\). For all large \(r=|y|\) with \(y\in K\), centered finite-variance Taylor expansion on \(\{|X|\le hr\}\) gives
\[
 \mathbb E[f_\gamma(y+X);\, |X|\le hr]-f_\gamma(y)
      \le \tfrac12\Delta f_\gamma(y)+o(r^{\gamma-2})
      \le-c' r^{\gamma-2},
\]
uniformly in direction. In detail the missing zero-order term is nonpositive. The correction to the centered linear term is bounded by \(C r^{\gamma-1}\mathbb E[|X|;\,|X|>hr]\), which is \(o(r^{\gamma-2})\) by the tail second moment. The missing covariance contribution is \(o(r^{\gamma-2})\) by the same tail moment. The Taylor remainder divided by \(r^{\gamma-2}\) is bounded by
\(\mathbb E[C|X|^2\min(|X|/r,1);\,|X|\le hr]=o(1)\).
If \(M<hr\), dropping the cutoff from \(M\) to \(hr\) only increases the expectation, since \(f_\gamma\ge0\). If \(M\ge hr\), the extra term is bounded by \(C \mathbb E[|X|^\gamma;\ hr<|X|\le M]\), using \(r\le |X|/h\) there. Dropping the spatial killing throughout is also an upper bound. For bounded \(y\), the global growth estimate alone bounds the increment above by \(C(1+\mathbb E[|X|^\gamma;\ |X|\le M])\).

In particular, at \(\gamma=2\), \(M=\infty\), the extra term tends to zero as \(r\to\infty\). Thus \(P_\infty f_2-f_2\le -c_0\) on \(K\setminus D\) for \(D=K\cap\{|y|\le R\}\) and some \(R,c_0>0\). Stopping the killed chain at its first entrance in \(D\) or exit from \(K\), and first stopping at time \(N\), summing this drift and using \(f_2\ge0\) gives an expected waiting time at most \(f_2(y)/c_0\) for \(y\notin D\). Some fixed integer \(L\) gives exit by time \(L\) with probability at least \(\eta_0>0\) from every \(y\in D\): take a ball whose closure lies off \(\overline K\), use the central limit theorem for \(S_L/\sqrt L\) in a smaller ball there, and choose \(L\) so \(|y|/\sqrt L\) is smaller than the margin for every \(y\in D\). Each attempt from \(D\) consists of \(L\) steps (or exit), followed if necessary by the next wait to return to \(D\) or exit. Its conditional expected duration is bounded by \(L+\sup_{y\in D}\mathbb E f_2(y+S_L)/c_0<\infty\); its conditional chance of exit is at least \(\eta_0\). Summing the geometric number of attempts proves
\(\mathbb E_x\tau\le C(1+|x|)^2<\infty\).

## 2. A uniform estimate for walks with truncated jumps

With \(H(M)=1+\mathbb E[|X|^\beta;\,|X|\le M]\), the same calculation at \(\gamma=\beta\) yields
\[
 P_M f_\beta-f_\beta\le C H(M)\qquad\text{on }K
\]
for every finite \(M\ge0\), with constant independent of \(M\). Write \(G_j(M)=\{\tau>j,\ \max_{1\le i\le j}|X_i|\le M\}\) and \(A_j(M)=\mathbb P_x(G_j(M))\), with the empty maximum condition at \(j=0\). Iterating the previous inequality, using the sub-Markov operator \(P_M\), bounds the surviving weighted mass at all \(j\):
\[
 \mathbb E_x[f_\beta(Y_j);G_j(M)]\le f_\beta(x)+C H(M)\sum_{0\le i<j}\mathbb P_x(G_i(M))
 \le f_\beta(x)+C H(M)\mathbb E_x\tau=:W(M).
\]

We use an elementary invariance-principle fact, also needed below. Brownian motion starting on the boundary of \(K\) hits the open complement of \(\overline K\) immediately almost surely. At a nonzero boundary point use the local exterior-cone condition from a spherical Lipschitz graph; at the apex use an exterior open cone from \(\Sigma^c\). At each small scale there is a uniform positive lower bound on being in that local exterior cone at a prescribed small time, and the Brownian germ zero–one law implies immediate entrance. The strong Markov property gives the same immediate entrance after the first boundary hit. If the starting point is in \(K\), the probability of hitting \(\partial K\) for the first time exactly at the observation time is zero, since the boundary is Lebesgue-null and the Brownian marginal has a density. Consequently survival to any fixed positive time, with the convention that time zero must be in \(K\), has the following continuity test. A Brownian surviving path is compactly inside \(K\); a non-surviving path almost surely has a point in the open exterior before the observation time. For a sequence of uniformly converging paths with observation mesh tending to zero, these two cases settle all sufficiently fine mesh-survival events. This applies to polygonal interpolations whose survival event is checked only at their original vertices; convexity is not needed. Donsker's principle therefore gives the Brownian survival limit uniformly in starting points scaled into any compact set (otherwise pass to a convergent subsequence of those starting points and apply this path test). The same path test shows continuity in the scaled starting point for the Brownian survival function itself.

By Brownian regularity at zero and this uniform convergence, choose a fixed \(a>0\) and \(q<3^{-\beta/2}\) such that, for all sufficiently large \(n\),
\[
 \sup_{y\in K,\ |y|\le a\sqrt n}
 \mathbb P_y(\tau>n-\lfloor n/2\rfloor)\le q.
\]
At \(k=\lfloor n/2\rfloor\) split according to \(|Y_k|>a\sqrt n\), remove future restrictions when bounding the latter event, and use the Markov property and the preceding estimates. This gives
\[
 A_n(M)\le C_a W(M)n^{-\beta/2}+q A_{\lfloor n/2\rfloor}(M).
\]
Since \(n/\lfloor n/2\rfloor\le3\) for \(n\ge2\) and \(W(M)\ge1\), induction from finitely many \(n\) gives
\[
 A_n(M)\le C W(M)n^{-\beta/2},\qquad n\ge1,\ M\ge0.
\]
Now \(M=\delta\sqrt n\) with fixed \(\delta>0\). The truncated-moment Karamata formula, or integration of the regularly varying tail followed by Karamata's integral theorem, yields
\[
 \mathbb E[|X|^\beta;\,|X|\le M]\sim\frac{\alpha}{\beta-\alpha}M^\beta F(M)
 \qquad(M\to\infty).
\]
Indeed the truncated moment is \(\beta\int_0^M u^{\beta-1}F(u)\,du-M^\beta F(M)\). Thus
\[
 \limsup_{n\to\infty}\frac{\mathbb P_x(\tau>n,\ \max_{i\le n}|X_i|\le\delta\sqrt n)}
 {F(\sqrt n)}
 \le C_x\delta^{\beta-\alpha}.
 \tag{1}
\]

We can show the required Brownian integrability without invoking precise Brownian heat-kernel asymptotics. Let \(f^0_\beta(y)=|y|^\beta\eta(y/|y|)m_U(y/|y|)\), given value zero at \(y=0\). It is nonnegative, \(C^2\) even at zero since \(\beta>2\), comparable to \(|y|^\beta\) in \(K\), and superharmonic in \(K\). Itô's formula, stopping on compact sets and using nonnegativity and Fatou's lemma, bounds \(\mathbb E_x[f^0_\beta(B_t);\,\theta_K>t]\le f^0_\beta(x)\), where \(\theta_K\) is Brownian exit time. Brownian scaling and regularity at zero give the same splitting bound at \(t/2\) for any \(t>0\), with first term \(C_a |x|^\beta t^{-\beta/2}\) and remaining multiplier \(q\) on survival to \(t/2\), where \(q2^{\beta/2}<1\). Iterate at \(t=1,1/2,\ldots\) and bound residual probabilities by 1. Therefore \(s(x)\le C|x|^\beta\) for small \(|x|\). Since \(\beta>\alpha\), the defining integral for \(\Theta\) converges at zero, and it converges at infinity by \(s\le1\). Positivity in the interior follows by positive Brownian probability of staying within a ball about the starting point in \(K\), and \(s=0\) off \(K\).

## 3. The first large jump and its asymptotic weight

Fix \(\delta>0\). For \(n\ge1\) let \(J^\delta_n\) be the first \(j\le n\) with \(|X_j|>\delta\sqrt n\), or \(\infty\) if there is none. For each fixed \(j\ge1\), condition on the walk through time \(j-1\), at position \(y=Y_{j-1}\). The step-\(j\) and future contribution, divided by \(F(\sqrt n)\), is
\[
 I_{n,j}(y)=\frac{1}{F(\sqrt n)}\int_{|w|>\delta\sqrt n}
  \boldsymbol 1_{\{y+w\in K\}}\mathbb P_{y+w}(\tau>n-j)\,\mathbb P(X\in dw).
\]
For each fixed \(y\), uniformly on compact sets of \(w/\sqrt n\), the integrand other than the tail restriction converges to \(s(w/\sqrt n)\). Here the Brownian clock has length tending to 1 as \(j\) is fixed, \(y/\sqrt n\to0\), and the previous mesh-survival argument also handles the boundary or outside starting point. Vague convergence and continuity of \(s\) give convergence over \(\delta<|w/\sqrt n|\le R_1\), with radius endpoints carrying no \(\nu\)-mass. The absolute bound on the discarded integrals is \(F(R_1\sqrt n)/F(\sqrt n)\to R_1^{-\alpha}\). Letting \(R_1\to\infty\) shows
\[
 I_{n,j}(y)\longrightarrow \Theta_\delta:=\int_{|z|>\delta}s(z)\,\nu(dz).
\]
This holds for every fixed \(y\), and \(I_{n,j}(y)\le F(\delta\sqrt n)/F(\sqrt n)\) uniformly in \(j,y\). In the outer history, for fixed \(j\) the restriction to jumps of size at most \(\delta\sqrt n\) up to time \(j-1\) increases to the whole space. Dominated convergence therefore gives
\[
 \frac{\mathbb P_x(\tau>n,\ J^\delta_n=j)}{F(\sqrt n)}
 \longrightarrow \mathbb P_x(\tau\ge j)\,\Theta_\delta.
\]
The bound on \(I\) times \(\mathbb P_x(\tau\ge j)\) is a summable dominating sequence, since the latter sum equals \(\mathbb E_x\tau\). Consequently the sum over \(j\le n\) has limit \(\mathbb E_x\tau\,\Theta_\delta\). Equation (1) controls the remaining paths at cost \(C_x\delta^{\beta-\alpha}\), so letting \(\delta\downarrow0\) proves the theorem.

## 4. Conditional surviving paths and the jump clock

If \(\Theta>0\), condition on \(\tau>n\). Let \(J_n\) be the first time attaining \(\max_{i\le n}|X_i|\), and let \(W_n\) be the polygonal interpolation of the post-jump positions \(Y_{J_n+i}/\sqrt n\) over \(0\le i\le n-J_n\), parametrized on \([0,1]\) (constant if \(J_n=n\)). The joint law of \((J_n,\ X_{J_n}/\sqrt n,\ W_n)\), on \(\mathbb N\times\mathbb R^d\times C([0,1],\mathbb R^d)\), converges to the probability measure
\[
 \frac{\mathbb P_x(\tau\ge j)}{\mathbb E_x\tau}
 \ \frac{\nu(dz)\,\mathbb P_z(B_\bullet\in d\omega,\ \theta_K>1)}{\Theta}.
\]
Indeed two jumps above \(\delta\sqrt n\) on a surviving path have probability bounded by
\(\mathbb E_x\tau\, F(\delta\sqrt n)\, n F(\delta\sqrt n)\): charge their first candidate time \(j\) while the walk is alive, then any later large jump. This is \(o(F(\sqrt n))\) for fixed \(\delta\) because \(\alpha>2\). Hence on the preceding large-jump event the first and maximal jump indices can be equated at negligible cost. In the fixed-\(j\) integral one can insert any bounded continuous test function of \((w/\sqrt n,W_n)\). The same invariance principle and mesh-survival continuity work for these tests: along any converging sequence of scaled proposed jumps, the post-jump polygons converge weakly to the corresponding Brownian path and the mesh indicator converges except at the null cases excluded above. Brownian expectations of such tests are continuous in \(z\), by coupling Brownian paths with common increments and using the same path test. Compact-annulus convergence, the same summable bound over \(j\), and (1) then give convergence for every bounded continuous test after letting \(\delta\downarrow0\). The limiting \(j\) is independent of the displayed Brownian marked-path law. This post-jump formulation avoids claiming a path limit continuous at time zero for the original unshifted trajectory.

## Prior-work boundaries

- [Denisov–Wachtel 2015, p. 996](https://arxiv.org/pdf/1110.1254#page=6) explicitly posed the one-big-jump exact equivalent and proved the lower bound. Their Gaussian-regime Theorems 1 and 3 assume a finite \(p\)-moment when \(p>2\); the interior jumps here have infinite \(p\)-moment.
- [Ordered random walks with heavy tails, Denisov–Wachtel 2012](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/view/1719.html) derives exact asymptotics in Weyl chambers when individual independent coordinates carry the heavy tails. In its nontrivial high-rank regime the angular tail measure is supported on coordinate directions, with no mass in the strict chamber. A single jump to its boundary does not initiate a fixed positive Brownian survival probability, and those finer boundary-tail laws are not obtained by the present positive-interior formula.
- [Random walks in cones revisited, Denisov–Wachtel 2024](https://arxiv.org/abs/2112.10244) treats exact asymptotics in the finite harmonic-moment regime. [Stable random walks in cones, Cygan–Denisov–Palmowski–Wachtel](https://arxiv.org/abs/2409.18200) concerns scaling by a stable process rather than the finite-variance Brownian and rare-jump mixture here. The recent [Random Walks in Weyl Chambers](https://doi.org/10.1007/s10959-026-01550-0) uses big-jump lower bounds to explain optimal moment hypotheses in specific chambers, not the general equivalent above. Initial targeted searches found no direct prior for the stated interior multivariate-regular-variation regime; priority is distinct from proof correctness and remains subject to further search.
