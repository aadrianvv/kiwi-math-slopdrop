# Two partitions of the same integer: a genuine two-price bridge

**Scope and dependency.** This is an analysis on paper, not a fully replayed Lean proof. The only rare-event input for the initial pieces is the [marked low-slope law](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/df8608da344d6982a6ef445337ff46f824d054bf/formalization/R007-MARKED-LOW-SLOPE-LAW.md), including its uniform polynomial bound for arbitrary favorable slopes. That input presently relies on paper-level endpoint gluing. The argument below proves the subsequent two-charge conditioning; it neither assumes a bivariate *conditioned* lattice local limit nor mistakes unconditioned dominance tests for dominance of equal-area diagrams. The scalar consecutive-weight LLT, the actual Gibbs disintegration, the equal-area common-cut criterion and the Durfee-side asymptotics are the established earlier ingredients.

## Target and normalization

Write \(M=\sqrt{n/\kappa}\), \(b=\log2\), \(\kappa=b^2+2\int_0^b x/(e^x-1)\,dx=\pi^2/6\), \(q=e^{-1/M}\). Sizes of the two independent Gibbs partitions will be fixed **separately** at the same integer \(n\). Choose one \(a\in(0,b)\) once and put \(L=\lfloor aM\rfloor\). For a diagram of Durfee side \(d\), its independent row and column multiplicities \(X_i\), \(1\le i\le d\), have mean \(\mu_i=(e^{i/M}-1)^{-1}\), variance \(h(i/M)\) with \(h(y)=e^y/(e^y-1)^2\); its area is \(d^2+\sum i(X_i^{R}+X_i^{C})\).
Let \(K_k(X)=\sum_i\min(i,k)X_i\). At equal area, diagram \(\lambda\) dominates diagram \(\gamma\) if and only if, for all \(1\le k\le\min(d_1,d_2)\),
\[
 K_k(R_\lambda)-K_k(R_\gamma)+k(d_1-d_2)\ge0,\quad
 K_k(C_\gamma)-K_k(C_\lambda)-k(d_1-d_2)\ge0.
\]
There are no untested inequalities inside the reserved bands. The Gaussian persistence exponent is the same \(\theta>0\) as in the one-pair analysis.

## 1. Exact split and the limiting records

On \(i\le L\), consider the two independent oriented wing pairs indexed \(1=(R_\lambda,R_\gamma)\), \(2=(C_\gamma,C_\lambda)\). Write \(V_i=(i/M)(X_i-\mu_i)\) and record from each pair
\[
 e=(T,U,V),\qquad T=\min_{1\le k\le L}{\sqrt L\over k}\sum_{i\le L}\min(1,k/i)(V_i^+-V_i^-),
 \quad (U,V)={1\over\sqrt L}\sum_{i\le L}(V_i^+,V_i^-).
\]
Here the third coordinate \(V\) of \(e\) is the recorded negative-wing total, not a single \(V_i\). Denote by \(\nu_a\) the limiting locally finite measure of these three coordinates, from the linked marked low-slope law, with normalization \((L+1)^\theta\). On \(T\ge-R\) it is a finite weak limit with no mass at the restricting boundary, positive total mass for every finite \(R\), and total mass bounded by a fixed polynomial of \(1+R\), uniformly already for the finite measures. Take the product of those two early laws *before* imposing either area.

For \(k\le L<i\), \(\min(k,i)=k\): each early test sees the late arrays only through their total counts multiplied by \(k\). For \(i\le L<k\), \(\min(k,i)=i\): each late test sees an early oriented pair only through \(U-V\). The area of either full partition sees its two early wing totals. This is an exact deterministic reduction. Given the early arrays, the two complete late *shapes* are independent. If \(S,T'\) are the sets of late shapes with the demanded residual area and \(E\) the joint event of all remaining inequalities (including both early slope tests), the exact conditional numerator is
\[
 \mu(S)\eta(T')\,(\mu(\cdot\mid S)\otimes\eta(\cdot\mid T'))(E).
\]
It is zero if either fiber is empty. The late row and column of the *same* shape need not be independent after conditioning.

Fix a typical sequence \((d_j-bM)/\sqrt M\to s_j\in\mathbb R\). For each of the four late wings the centered count path is
\(Y_M(x)=M^{-1/2}\sum_{L<i\le Mx,\ i\le d_j}(X_i-\mu_i)\), with linear interpolation and constant continuation past \(d_j/M\). Its ordinary joint limit consists of independent Brownian paths \(Y\) on \([a,b]\), started at 0, with clock \(v(x)=\int_a^x h(y)\,dy\). For compactly bounded early records and side coordinates the two centered late area targets in units \(M^{3/2}\) converge to
\[
 r_1=-4b s_1-\sqrt a(U_1+V_2),\qquad r_2=-4b s_2-\sqrt a(V_1+U_2).
\]
Indeed \(n=M^2\kappa\); the side-\(d\) mean area is its Riemann integral times \(M^2\) up to \(O(M)\) uniformly near \(b\) (the integrand \(x/(e^x-1)\) is smooth at zero), and the derivative of \(z^2+2\int_0^z y/(e^y-1)\,dy\) at \(b\) is \(2b(1+\mu(b))=4b\).

Set \(Z_1=Y_{R_\lambda}-Y_{R_\gamma}, Z_2=Y_{C_\gamma}-Y_{C_\lambda}\), \(\delta_1=2(s_1-s_2)\), \(\delta_2=-\delta_1\). Before conditioning on the two areas the two excess-side deterministic count slopes converge to \(\delta_j\): \(\mu(b)=1\) and for \(k\le\min(d_1,d_2)\) *every* excess cell has weight exactly \(k\). In the candidate limit the tests for \(i=1,2\) are
\[
 T_i+\sqrt a\,[Z_i(b)+\delta_i]\ge0,\qquad
 \sqrt a\,(U_i-V_i)+\int_a^b \min(x,y)\,dZ_i(y)+x\delta_i\ge0
 \quad(a\le x\le b).
\]
Discrete late cuts range over \(L<k\le\min(d_1,d_2)\), whose rescaled grid is dense in \([a,b]\). The limiting minimum legitimately includes \(a\) by continuity. The integrals are continuous functions of the driving paths in the sup norm by integration by parts; this assertion is uniform in \(x\) because all the deterministic kernels have uniformly bounded total variation.

## 2. A moving-target functional lattice bridge for the genuine late arrays

Let \(S=M^{3/2}\). For each shape define \(B_j=\int_a^b y\,d(Y_{R_j}+Y_{C_j})(y)\). Each is a centered Gaussian of variance \(w=2\int_a^b y^2h(y)\,dy>0\); they are independent. Write \(\phi_w\) for the corresponding density and \(\mathbb P_r\) for the law of the four paths at \(B_1=r_1,B_2=r_2\), constructed for *every* \(r\) by linear Gaussian regression. For any converging sequence of standardized residual targets, the finite measure equal to \(S^2\) times the two genuine exact-area atoms with a mark of the four late centered paths converges weakly to
\[
 \phi_w(r_1)\phi_w(r_2)\ \mathbb P_r .
\]
This is a lattice statement, not Gaussian conditioning by analogy. Details:

1. Ordinary joint path convergence follows either from the all-prefix wing coupling or directly: central moments through order four on \([a/2,b+\varepsilon]\) are uniformly bounded. The third-order characteristic expansion on disjoint blocks has total remainder \(O(M^{-1/2})\); variance sums give the above Riemann integrals. For linearly interpolated paths the fourth moment of an increment is bounded by \(C|t-s|^2\): on mesh intervals shorter than \(1/M\) interpolate, and on longer intervals expand the fourth moment of the independent centered sum (two partially occupied endpoint cells cause no change of order). This gives tightness. Stopping at the moving last index does not affect the limit.

2. Fix a short interval \(I\) of length \(\eta>0\) strictly inside \((a,b)\). In one wing of *each shape* reserve the consecutive indices of \(I\), adjusting its length by at most one to be even. In the **path mark only**, replace the centered increments there by zero: the trimmed path is constant on the interval and continues from its pre-interval value plus the subsequent ordinary increments, excluding the packet's original random offset. Do not remove the same increments from the exact-area constraint. The remaining centered paths and charges converge jointly by step 1 applied piecewise. Given them, the exact two-area weight is the product of two independent scalar lattice atoms. For a fixed \(\eta\) each standard deviation \(\sigma_{j,I}/S\to(\int_I y^2h(y)\,dy)^{1/2}>0\). The scalar consecutive-weight geometric LLT yields convergence of \(S\) times the true atom to the Gaussian density at every moving standardized target, and a uniform \(C_\eta\) bound for *all* targets. On a compact set of residuals the convergence is uniform by the sequential criterion. Thus bounded continuous trimmed-path marks integrate against the limiting product of those Gaussian densities; the complement of any large compact costs arbitrarily little by ordinary tightness and the fixed \(C_\eta\) bound. This weight is exactly the joint Gaussian area density times the conditional expectation of the *trimmed* mark, by independent-increment Gaussian disintegration. No divisibility correction: the reserved weights are consecutive.

3. The bounds for removal of the trimming are **uniform** as \(\eta\downarrow0\), unlike \(C_\eta\). The sup-norm change for one wing is bounded by the maximum of the centered prefixes on \(I\) divided by \(\sqrt M\). Its ordinary probability of exceeding \(\delta\) is \(\le C(\eta+1/M)/\delta^2\) by the square-integrable independent-sum maximal inequality. For *each such bad event*, leave one different fixed macroscopic block per shape, disjoint from \(I\), unobserved (the other wing is enough). Conditional on all other data, both demanded atoms are bounded by \(C S^{-2}\), uniformly in integer targets. The bad event is determined outside these two reserves. Its mass, times \(S^2\), is thus \(\le C(\eta+1/M)/\delta^2\), including either or both bad wings by a union. The continuum estimate is identical using the ordinary Gaussian densities of the two spare blocks. Total scaled masses are uniformly bounded by the same spare-reserve argument. For a bounded Lipschitz full-path test first make the allowed sup error \(\delta\) small and then \(\eta/\delta^2\) small. This proves weak convergence for the **full** paths. The original costs never divide a bad-path probability by a small lattice atom. These arguments apply also along arbitrary moving typical sides, targets and initial records.

4. Every limiting test above is a continuous functional of the paths and finite incoming data; to pass its indicator it remains to exclude equality of the joint minimum. Choose a smooth \(f\ge0\), nonzero and supported in a common compact subinterval of \((a,b)\). In the limiting Gaussian Cameron–Martin space use drifts \(+f(y)dy\) in \(R_\lambda\), \(-f(y)dy\) in \(C_\lambda\), zero in the other shape. Both area projections vanish exactly. Splitting off the associated scalar normal therefore works under either pair of exact Gaussian areas. It improves both early left sides by \(\sqrt a\int f>0\) and every late left side by \(\int\min(x,y)f(y)dy\ge a\int f>0\), up to a common positive normalization. Conditional on the orthogonal remainder, the minimum of all left sides is strictly increasing with a uniformly positive slope. It crosses zero at at most one scalar value; it is positive for all sufficiently large scalar values since the remaining paths are continuous on a compact domain. Thus the joint boundary has zero mass and the joint success has positive mass for *every* finite pair of early records and targets. This proves convergence of the moving original cut indicators (uniform convergence of the discrete tests on their expanding grids), positivity, and sequential continuity in all limiting records. No surrogate scalar density bound for an individual cut can replace this joint argument.

Let \(G(e_1,e_2;s_1,s_2)\) be the product of the two Gaussian area densities times that genuine joint acceptance probability. It is finite, strictly positive, and continuous in its finite inputs (regression realizes all moving residuals on the same Gaussian paths). By the preceding sequential result its discrete, \(S^2\)-scaled analogue converges uniformly on compact incoming records: otherwise choose a convergent subsequence of bad records. Since the densities are bounded, the same fixed-reserve cap controls it on all inputs.

## 3. Tails, both charges, and both Durfee sides

We spell out the uniform integrability needed since the early limiting measure has infinite mass toward very negative tolerances. Keep \(d_j/M\) in a fixed small neighborhood of \(b\), strictly above \(a\). Put \(z_j=(d_j-bM)/\sqrt M\). On every late wing let \(H\) be its absolute centered total *count* divided by \(\sqrt M\), and \(H_*=\max H\). Then for an absolute \(c>0\) depending only on the chosen macroscopic band, \(\Pr(H>j)\le C e^{-cj}\) uniformly in \(j\ge0\); the centered geometric log-MGF at \(\pm c/\sqrt M\) per coordinate is \(O(M^{-1})\) uniformly since all success parameters stay in a compact subset of \((0,1)\). For any particular offending wing the event \(H>j\) leaves free the entire opposite wing of the same shape **and** a wing of the other shape. The two fixed positive-width scalar reserves within those wings cost at most \(C S^{-2}\) for the two area constraints at arbitrary targets. Therefore, for any early record,
\[
 S^2\Pr(H_*>j,\ {\rm both\ late\ areas\ exact}\mid\text{early})\le C e^{-cj}.
\]
This is the joint constrained bound; using only an unconstrained Chernoff probability and then paying \(S^2\) would not suffice.

On \(j\le H_*<j+1\), acceptance implies both early tolerances are at least \(-C(1+j+|z_1-z_2|)\). The deterministic excess-side count is bounded by \(C|d_1-d_2|\) uniformly. Price these two necessary early conditions under their *independent ordinary* laws; their normalized total mass is \(\le C(1+j+|z_1-z_2|)^{2\alpha}\) by the single-pair soft-wall bound. Combining with the preceding **conditional** bound and summing \(j\) yields
\[
 (L+1)^{2\theta} S^2\Pr(\text{dominance and two exact areas}\mid d_1,d_2)
 \le C(1+|z_1-z_2|)^{2\alpha}.
\]
For \(j=0\) just use the uniform two-atom bound. For sides in a fixed compact scaled window, the same sum over \(j>J\) has exponentially small tail. In particular very negative \(T_i\) make a negligible contribution unless \(H_*\) is large. Restrict instead to \(T_1,T_2\ge-R\), where the two finite marked laws converge weakly and are uniformly tight in their area coordinates, including large *positive* tolerances because \(T_i\le U_i-V_i\). The conditional price is bounded; uniform convergence on compact records from §2 and weak convergence now give
\[
 (L+1)^{2\theta} S^2\Pr(\text{dominance and two exact areas}\mid d_1,d_2)
 \ \longrightarrow\ 
 J(s_1,s_2)=\int G(e_1,e_2;s_1,s_2)\,d\nu_a(e_1)d\nu_a(e_2).
\]
Take \(R\to\infty\) using the preceding tail, not by normalizing the infinite low-slope measure. \(J(s_1,s_2)>0\) since any fixed finite restriction of positive early mass pairs with a pointwise positive kernel. The same sequential estimates show continuity on compact side windows. Positivity does not require the early total marks to be independent of their tolerances, or the two tests to be independent under the late bridges.

Finally the two unconditioned sides have product law. In a fixed proportional window the side mass has a uniform Gaussian scaled-envelope \(C M^{-1/2}\exp(-c z^2)\); outside that window its total mass is \(\le C e^{-cM}\), so even the full factor \(M^{2\theta+3}\) is harmless there. These are the earlier Durfee ratio/product estimates, not assumptions on the sign event. The polynomial bound just proved and the local side limit \(g=\texttt{sideDensity}\) give
\[
 M^{3+2\theta}\Pr_q(\lambda\succeq\gamma,\ |\lambda|=|\gamma|=n)
 \ \longrightarrow\ a^{-2\theta}\int_{\mathbb R^2}g(s)g(t)J(s,t)\,ds\,dt.
\]
Each true individual area denominator is asymptotic to \(D M^{-3/2}\), \(D=\sqrt{3/(2\pi^3)}\); divide by their product. Consequently the **uniform ordered fixed-size comparison probability** satisfies \(n^\theta p_{\rm ord}(n)\to C_2\in(0,\infty)\), where
\[
 C_2={\kappa^\theta a^{-2\theta}\over D^2}\int g(s)g(t)J(s,t)\,ds\,dt .
\]
Although the representation uses \(a\), the left side does not, so uniqueness of the limit makes the number independent of this split. The unordered comparable probability is exactly \(2p_{\rm ord}(n)-1/p(n)\). The error is \(o(n^{-\theta})\): subsets of \(2,\ldots,\lfloor\sqrt n\rfloor\) give distinct partitions after filling the remaining sum with ones. Its coefficient is therefore \(2C_2\).

Native finite statements in this checkpoint: [all common cuts, arbitrary split](KiwiLean/R007/ExactPairEarlyLate.lean), [two exact scalar prices and pinned acceptance](KiwiLean/R007/ExactPairLateBridgePrice.lean), and [positive common-direction support](KiwiLean/R007/ExactPinnedCommonSupport.lean).

**Verification boundary.** The finite early/late equivalence, the ordinary scalar LLTs, the single-area posterior CLT and the one-part deconditioning machinery are separate kernel-checkable components. The locally finite low-slope law, the full two-area functional lattice passage, its use under varying rare early measures and its final Durfee integration here are analytical conclusions on paper. This document is not a native certificate of the ranked entry.
