# Cooperative stochastic approximation converges without Lyapunov pinching

Proposed proof; not externally refereed.

**Benaïm's Conjecture 2.3.** Under Hypotheses 1.1–1.2 and the noise nondegeneracy condition (i) of Theorem 2.1 in [Benaïm, *Convergence with probability one of stochastic approximation algorithms whose average is cooperative*, Nonlinearity 13 (2000), pp. 601–616](https://doi.org/10.1088/0951-7715/13/3/305), the conclusion of that theorem holds without its Lyapunov-exponent pinching condition (ii). See [the exact original conjecture on p. 603, PDF page 5](https://libra.unine.ch/server/api/core/bitstreams/f6b5bc2f-91fe-40a6-80c5-e211940c1311/content#page=5). More explicitly, the limit is almost surely either infinity, or an ordered arc of linearly nonunstable equilibria, allowing a point; for real analytic \(F\) the arc is a point. No claim that a linearly nonunstable equilibrium must be a nonlinear sink is needed.

The new ingredient below is nonconvergence to a compact normally repulsive set carried by a merely \(C^1\) manifold, for arbitrary deterministic \(\gamma_n\to0\), \(\sum_n\gamma_n=\infty\), bounded martingale-difference noise and uniform local nondegeneracy. It uses the *actual variance per ODE-time block*, a subsequence of tail maxima, and a tracking tolerance that grows with deterministic normal expansion. There is no noise CLT and no assumption of a shape or decay rate for the step sizes. The closest prior, [Benaïm–Faure, AAP 22 (2012), §§3–4](https://doi.org/10.1214/11-AAP816), proves the required deterministic repeller decomposition and a partial stochastic answer under its Hypothesis 3.6. Their discrete specialization is the step size \(1/(n+1)\) in their equation (1) and Theorem 3.12/Corollary 4.6, with a continuous positive-definite conditional covariance field (Hypothesis 3.11); see [published pp. 2133, 2142–43 and 2148](https://libra.unine.ch/server/api/core/bitstreams/5ad91710-db44-47bf-b096-c68f160fd5ec/content#page=10). Their diffusion case and the earlier \(C^{1+\alpha}\) repeller theorem are also distinct. Targeted searches for the exact conjecture and later repeller avoidance theorems did not find this full step-size and local-noise scope.

## 1. A geometric nonconvergence setting

Consider the recursion
\[
 X_{n+1}=X_n+\gamma_{n+1}\bigl(F(X_n)+U_{n+1}\bigr)
 \tag{1}
\]
with deterministic nonnegative step sizes tending to zero, infinite total sum, \(F\) locally \(C^2\), and uniformly bounded martingale differences \(U_i\) for \(\mathcal F_i\). Let \(K\) be a compact invariant set that is normally repulsive on a locally invariant \(C^1\) submanifold \(S\), exactly in the sense of Benaïm–Faure Definition 3.1: a continuous invariant transverse bundle is uniformly exponentially expanded by the flow derivative. Assume conditional covariance \(\mathbb E(U_{n+1}U_{n+1}^{T}\mid\mathcal F_n)\succeq c I\) whenever \(X_n\) is in some neighborhood of \(K\). We prove
\[
 \Pr\{\operatorname{dist}(X_n,K)\longrightarrow0\}=0. \tag{2}
\]
In particular this local result does not need the global summability condition on exponential step-size tails.

Use the \(C^1\) approximate transverse bundle and its tube \(H(p,v)=p+v\), as in [Benaïm–Faure, pp. 2143–44, (6)–(7) and Lemma 3.13](https://libra.unine.ch/server/api/core/bitstreams/5ad91710-db44-47bf-b096-c68f160fd5ec/content#page=11). Define \(V(H(p,v))=\|v\|\). Near \(K\) this is locally Lipschitz and comparable to distance to \(S\). On a finite collection of tube charts choose orthonormal \(C^1\) frames for the approximate bundle; \(V\) is the Euclidean norm of the resulting \(C^1\) transverse coordinate \(v(x)\), whose differential has full rank. There are a fixed \(T>0\), \(\rho>1\), and a small \(e_0>0\) such that for \(x\) in a sufficiently small neighborhood \(N\) of \(K\),
\[
 V(\Phi_h(x))\ \ge\ \rho V(x),\qquad T\le h\le T+e_0 .
 \tag{3}
\]
Indeed, take \(T\) with expansion factor greater than four on the true transverse bundle over \(K\). At time \(T\) the derivative of the transverse-coordinate flow in the fiber direction is the flow derivative followed by projection along the tangent space of \(S\). Choosing the approximate bundle close enough gives a minimum singular value greater than two on \(K\), then uniformly greater than \(\rho>1\) for nearby base points and nearby times. The transverse coordinate of the flow is zero on the zero section by local invariance. Its uniform first-order expansion from that section gives (3), after shrinking the tube. The orbit \(\Phi_{[0,T+e_0]}(N)\) lies in a slightly larger compact tube inside the noise nondegeneracy neighborhood; this follows by compactness and invariance of \(K\). Choose finite tube charts with margins there. On this compact tube \(V\) has a uniform Lipschitz bound for pairs in common smaller charts, and hence for all sufficiently close pairs. Only the continuity of the first derivatives of the tube coordinates is required.

## 2. Two estimates on one ODE-clock block

Write \(t_n=\sum_{i=1}^n\gamma_i\). Choose deterministic block indices \(n_j\) by \(n_{j+1}=\min\{n>n_j:t_n-t_{n_j}\ge T\}\). Denote the block duration and variance scale by
\[
 h_j=t_{n_{j+1}}-t_{n_j}=T+o(1),\qquad
 \sigma_j^2=\sum_{i=n_j+1}^{n_{j+1}}\gamma_i^2>0 .
\]
Then \(\sigma_j\to0\), since \(\sigma_j^2\le h_j\max_{n_j<i\le n_{j+1}}\gamma_i\). These scales are deterministic and we do not impose any monotonicity on them.

For a block starting at \(x=X_{n_j}\in N\), put \(z=\Phi_{h_j}(x)\). We describe the usual local Euler estimates explicitly. Replace \(F\) by a bounded \(C^2\) field with bounded derivatives that agrees on the larger tube. With the original innovations, the resulting auxiliary process agrees with (1) up to exit from that tube. For the nondegenerate-noise estimate only, one may further replace the innovations outside the given nondegeneracy neighborhood by independent bounded centered innovations of positive-definite covariance. Precisely, use the original \(U_{i+1}\) when the **original** \(X_i\) is in that neighborhood, and otherwise use a fresh independent symmetric sign vector; retain the original filtration and adjoin the extra vectors as they are drawn. The innovations remain bounded martingale differences and now have a uniform covariance lower bound. The auxiliary path with this replacement also agrees with the original until first departure from a fixed larger tube. The deterministic orbit starting in \(N\) has a uniform margin to that departure, so the probability of disagreement on the block is \(o(1)\), by the tracking bound below. We use the replacement only on the single blocks where a covariance lower bound is needed, not to assume any independence in the original recursion.

Let \(y_i\) be the deterministic Euler recursion over the block from \(x\), using the truncated field, and \(e_i=\widehat X_i-y_i\) the auxiliary error. The block deterministic Euler error is \(O(\sigma_j^2)\), by summing the local \(O(\gamma_i^2)\) errors and discrete Gronwall. Discrete Gronwall also bounds \(\sup_i\|e_i\|\) by a constant times the maximum of the vector partial sums \(\sum\gamma_i\widehat U_i\) in the block. Bounded martingale differences and the coordinatewise maximal Azuma bound give, conditionally on \(\mathcal F_{n_j}\),
\[
 \Pr\!\left(\sup_i\|e_i\|>u\mid\mathcal F_{n_j}\right)
 \le C\exp(-c u^2/\sigma_j^2).
 \tag{4}
\]
Constants are uniform over the starting state in \(N\). In particular conditional probabilities of excursions out of the larger tube on this block are \(o(1)\).

For the auxiliary process with the uniformly elliptic replacement, linearize around \(y_i\). If \(m=n_{j+1}\), bounded second derivatives and the deterministic Euler error give
\[
 \widehat X_m-z=\sum_{i=n_j+1}^{m}\gamma_i A_i\widehat U_i+E_j,\qquad
 \|E_j\|\le C\left(\sigma_j^2+\sup_i\|e_i\|^2\right).
 \tag{5}
\]
Here \(A_i\) is the deterministic linearized Euler transport from step \(i\) to \(m\), measurable with respect to \(\mathcal F_{n_j}\). All \(A_i\) and their inverses are uniformly bounded, since they are products of \(I+\gamma_\ell DF(y_{\ell-1})\) over a bounded amount of ODE time and \(\max\gamma_\ell\to0\). This also verifies the quadratic-error term in (5) by summing \(C\gamma_i\|e_{i-1}\|^2\) through the bounded products. By (4) the remainder is \(o_{\Pr}(\sigma_j)\) conditionally and uniformly.

Choose a transverse-coordinate chart with a fixed margin around \(z\) and write \(e=v(z)/\|v(z)\|\), using any unit vector when \(v(z)=0\). The scalar
\[
 Y_j=\sigma_j^{-1}\,e^T Dv(z)\sum_{i=n_j+1}^m\gamma_i A_i\widehat U_i
\]
has conditional mean zero, conditional variance uniformly bounded below by a positive constant, and bounded conditional fourth moment. Indeed, \(Dv(z)^T e\) has norm bounded below on our finite compact charts, the transport is uniformly invertible, the innovation covariance is uniformly bounded below, and the squared coefficients sum at scale \(\sigma_j^2\). For the upper fourth moment, the scalar martingale increments are bounded by \(C\gamma_i/\sigma_j\), so Azuma gives a uniform sub-Gaussian tail. These facts imply constants \(a,p>0\) such that \(\Pr(Y_j>2a\mid\mathcal F_{n_j})\ge2p\). For example \( \mathbb E(|Y_j|\mid\mathcal F_{n_j})\ge (\mathbb E(Y_j^2\mid\mathcal F_{n_j}))^{3/2}/(\mathbb E(Y_j^4\mid\mathcal F_{n_j}))^{1/2}\), and the positive part has half of this mean; a Cauchy–Schwarz bound on its tail above a sufficiently small threshold gives the claim.

The \(C^1\) chart Taylor error is \(o_{\Pr}(\sigma_j)\): (4)–(5) give tight normalized displacements, and the derivative is uniformly continuous in the finitely many charts. Since \(\|v(\widehat X_m)\|\ge e^T v(\widehat X_m)\), (3) then gives, after transfer back to the original process, for all sufficiently late blocks started in \(N\),
\[
 \Pr\!\left(\text{exit from }N\text{ in the block, or }
     V(X_m)\ge \rho V(x)+a\sigma_j\ \middle|\ \mathcal F_{n_j}\right)\ge p .
 \tag{6}
\]
When there is no exit, the endpoint is in the tube and the coordinate is defined. The comparison transfers because disagreement with the auxiliary process and landing outside the chosen chart for this estimate have conditional probability \(o(1)\) uniformly. This is a signed projection estimate, not a Gaussian limit or a full-dimensional small-ball assertion.

## 3. Escaping the repeller at arbitrary schedules

There is a deterministic subsequence \(j_\ell\to\infty\) of tail maxima of the variance scales: \(\sigma_i\le\sigma_{j_\ell}\) for every \(i\ge j_\ell\). Choose a maximum of each successive remaining tail, possible since the positive scales tend to zero. Put \(\sigma_*=\sigma_{j_\ell}\) for one such start. On the event of the favorable alternative of (6) in a fixed number \(q\) of consecutive blocks, either the path has already exited \(N\), or its transverse size is at least \(\rho^{q-1}a\sigma_*\). In particular, for any fixed \(M\), take \(q\) so this is at least \(M\sigma_*\). The conditional probability of this exit-or-growth event is at least \(p^q\). No lower bound on the later variance scales is needed.

Fix \(1<\rho_1<\rho\). Starting at this transverse size, track successive deterministic block evolutions at spatial tolerances \(c_1 M\sigma_*\rho_1^i\), \(i=0,1,\ldots\), with \(c_1\) sufficiently small compared with the Lipschitz bound of \(V\) and \(\rho-\rho_1\). On no exit from \(N\), if the block errors are within these tolerances, (3) yields inductively \(V\ge M\sigma_* \rho_1^i\) at the corresponding checkpoints. This is impossible indefinitely since \(V\) is bounded on \(N\). The conditional probability of any violation before exit is at most
\[
 \sum_{i\ge0} C\exp\!\left(-c M^2\rho_1^{2i}\right).
\]
Indeed, on blocks remaining inside \(N\), use the auxiliary truncated recursion with original bounded innovations, without any covariance requirement, and (4) plus the \(O(\sigma_{\rm block}^2)\) deterministic Euler error; \(\sigma_{\rm block}\le\sigma_*\) and the Euler errors are absorbed in the tolerance for all late starts. Sum the conditional estimates with the tower property, restricting to blocks before the first exit. Lipschitz comparisons may be restricted to small tolerances: shrink \(N\) so the maximum needed tolerance before the geometric threshold exceeds \(\sup_N V\) is inside a common chart margin, or use the uniform Lipschitz bound on the compact tube. Take \(M\) large enough for the sum to be at most \(1/2\). Thus the chance of a future exit from \(N\), from every late tail-maximum start in \(N\), is at least \(p^q/2\) conditionally on the past.

For a deterministic \(J\), let \(E_J=\{X_n\in N\ \forall n\ge J\}\). On \(E_J\) all sufficiently late tail-maximum starts are in \(N\), so the preceding result bounds \(\mathbb P(E_J\mid\mathcal F_{n_{j_\ell}})\le1-p^q/2\). Conditional martingale convergence makes the left side tend to \(\mathbf 1_{E_J}\); hence \(\mathbb P(E_J)=0\). Convergence in distance to \(K\) implies some \(E_J\). This proves (2).

## 4. Applying the original deterministic and limit-set reduction

In the cooperative conjecture, noise nondegeneracy in Theorem 2.1(i) near the global attractor implies the uniform covariance bound used in (2): the conditional positive-part mean of each unit projection is bounded below, so its conditional second moment is bounded below by its square. The original Hypothesis 1.2 includes bounded martingale differences, \(\sum\gamma_n=\infty\) and \(\sum_n\exp(-c/\gamma_n)<\infty\) for each \(c>0\), in particular \(\gamma_n\to0\). We use its full strength only to apply the [original Theorem 3.1, p. 606](https://libra.unine.ch/server/api/core/bitstreams/f6b5bc2f-91fe-40a6-80c5-e211940c1311/content#page=8): almost surely the iterates tend to infinity or their limit set is compact internally chain recurrent. In the latter case the iterates approach the limit set in distance. The compact internally chain-recurrent set is connected and internally chain-transitive in the terminology of the deterministic theorem used below: for fixed positive error and minimum flight time, endpoints reachable from a point by strict internal chains form a relatively open and relatively closed subset. Openness follows by perturbing the last endpoint; openness of its complement follows by prepending the same strict recurrent loop at a nearby reachable endpoint, using continuity of its first step. Indeed their increments tend to zero by Hypothesis 1.2(a) and bounded noise; if they had a compact nonempty limit set but an unbounded subsequence, they would cross infinitely often shells of arbitrarily large fixed radii, giving limit points of arbitrarily large radii. Once bounded, distance convergence to the limit set is automatic.

The [Benaïm–Faure Theorem 4.2 and Remark 4.3, pp. 2147–48](https://libra.unine.ch/server/api/core/bitstreams/5ad91710-db44-47bf-b096-c68f160fd5ec/content#page=15) give the deterministic alternatives: an internally chain-recurrent limit set is an ordered arc in the linearly nonunstable equilibria, or is contained in one of the countably many compact invariant normally repulsive sets \(R'_p\) on \(C^1\) hypersurfaces. Compactness of \(R'_p\) is also explicit in the original pp. 607–608: the nonunstable equilibria on each restricted hypersurface are attractors for its restricted flow and are removed by deleting their open basins from its chain-recurrent set. All the compact invariant sets lie in the global attractor. The second alternative has probability zero by (2) for each \(R'_p\) and countability. Real analyticity reduces the first alternative to a single point by the cited deterministic result of Jiang. This proves the exact conclusion of Theorem 2.1 without condition (ii), as conjectured.
