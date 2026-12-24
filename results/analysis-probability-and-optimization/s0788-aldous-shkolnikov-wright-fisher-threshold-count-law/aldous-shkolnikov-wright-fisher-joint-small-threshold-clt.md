# Joint small-threshold Gaussian limits for Wright–Fisher hits and downcrossings

Research draft, 18 December 2026. Proposed proof for independent review, not externally refereed.

This is a same-package extension of the [small-threshold count CLT](aldous-shkolnikov-wright-fisher-small-threshold-clt.md) and [exact joint count law](aldous-shkolnikov-wright-fisher-joint-downcrossing-law.md) for the neutral zero-entrance process in [Aldous–Shkolnikov (2013), §6 and Problem 6.1](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-18/issue-none/Fluctuations-of-martingales-and-winning-probabilities-of-game-contestants/10.1214/EJP.v18-2422.pdf#page=16). We give the joint central limit at arbitrary fixed thresholds proportional to \(b\downarrow0\). This is an asymptotic supplement to, not a separate clause of, the 2013 question. No assertion is made about the extremal variance over arbitrary martingale couplings.

## Form of the Gaussian law

Use one scalar diffusion \(Z(t)\) with \(dZ=dt+\sqrt Z\,dW\), started at \(0\); it is one quarter of a dimension-four squared Bessel process. For \(r>0\) put \(U_r(t)=\mathbf1\{\max_{v\le t}Z(v)<r\}\). For \(0<\ell<r\), put \(V_{\ell,r}(t)=1\) when its current flag is active, starting inactive, becoming active at a hit of \(r\) and becoming inactive at the next hit of \(\ell\). Use that same scalar path for all the flags.

For any finite list of thresholds and pairs, the vector of centered counts
\[
 \sqrt b\,\big[N_{rb}-(rb)^{-1}\big],\qquad
 \sqrt b\,\left[D_{\ell b,rb}-\frac{1-rb}{(r-\ell)b}\right]
 \tag{1}
\]
converges in law to a centered Gaussian vector. To describe its covariance, associate to each hit count the flag \(F=U_r\) and factor \(c_F=1/r\), and to each downcrossing count the flag \(F=V_{\ell,r}\) and factor \(c_F=-1/(r-\ell)\). Then the limiting covariance between any two entries is
\[
              c_Fc_G\int_0^\infty
                  \operatorname{Cov}(F(t),G(t))\,dt .
 \tag{2}
\]
All integrals converge. For example, at \(r=1,\ \ell=\theta\in(0,1)\), writing \(u(t)=E U_1(t)\), \(v(t)=E V_{\theta,1}(t)\), the diagonal constants are \(\int u(1-u)\) and \((1-\theta)^{-2}\int v(1-v)\), and the cross constant is \((1-\theta)^{-1}\int uv\), since the two flags are disjoint. The latter two constants are positive, since there is a positive probability of a first hit before a positive time, of no first hit in that time, and of remaining active after an early hit. Such positive probabilities also follow from the Brownian norm representation and its positive probability of small tubes about specified continuous paths.

## 1. Active mass and joint stopped martingales

First work in a finite neutral Wright–Fisher array whose maximum initial mass is \(o(b)\). For a hit threshold \(rb\), the never-hit mass and stopped martingale are as in the preceding CLT. For a downcrossing pair \((\ell b,rb)\), let \(J_i(t)\) indicate that allele \(i\) is currently active, and \(Y(t)=\sum_i J_i(t)X_i(t)\), \(K(t)=\sum_i J_i(t)\) be active mass and active count. Take predictable versions for stochastic integration, with the values at the endpoints immaterial for continuous brackets. Define \(L^D(t)=\sum_i\int_0^t J_i\,dX_i\). Upward activation increases \(Y\) by \(rb\) and \(K\) by one; completing a downcrossing decreases \(Y\) by \(\ell b\) and \(K\) by one. Thus, also when several changes occur simultaneously,
\[
 Y(t)-rb K(t)=L^D(t)+(r-\ell)b\,D_{\ell b,rb}(t).
\]
At fixation the winner is active, all other active flags have become inactive, and the left side is \(1-rb\). Hence \(L^D(\infty)=-(r-\ell)b[D_{\ell b,rb}-(1-rb)/((r-\ell)b)]\). The sign explains \(c_F<0\) in (2). The hit analogue is \(L^N(\infty)=rb N_{rb}-1\).

For a flag type \(F\), write \(F_i(v)\) for its indicator along allele \(i\) at the appropriately scaled levels, and \(B_F(v)=\sum_i X_i(v)F_i(v)\). Write \(B_{FG}=\sum_i X_i F_i G_i\) for intersections. The neutral covariance matrix gives exactly
\[
 d\langle L^F,L^G\rangle_v =
       [B_{FG}(v)-B_F(v)B_G(v)]\,dv.
 \tag{3}
\]
These finite-array stochastic integrals are square integrable at terminal time, since the bracket is bounded per unit time and the fixation time is at most the maximum of finitely many scalar absorption times of finite mean. Their square-integrability also follows from the stronger expected-tail estimates below.

## 2. The size-biased flag profiles

For any one flag or intersection \(I=F,FG\), the tilted one-coordinate law under density \(X_i(v)/p_i\) gives \(E B_I(bt)\) as the \(p_i\)-weighted mean of probabilities of the corresponding path flag in the mutation-2 tilted coordinate. The off-diagonal terms of \(E B_I(bt)^2\) are similarly \(e^{-bt}\) times a sum with weights \(p_i p_j\), using the product tilt \(e^{bt}X_i(bt)X_j(bt)/(p_ip_j)\). The diagonal term is at most
\[
 E\sum_i X_i(bt)^2\le\sum_i p_i^2+bt\longrightarrow0
\]
at fixed \(t\), by the neutral generator on the sum of squares.

The rescaled tilted one- and two-coordinate systems converge on every bounded \(t\)-interval to independent copies of \(Z\), as in the preceding CLT. To remove the compact stopping boxes for a fixed interval, the chance of reaching height \(R\) is at most a constant times \((t+\sum p_i/b)/R\), by applying stopped expectation to the sum of the rescaled tracked coordinates (each drift is at most 1 and the coordinates are nonnegative). All finitely many flag functionals at fixed \(t>0\) are almost surely continuous under uniform path approximation. This follows from immediate strict crossing at each strictly positive boundary hit, at most finitely many successive crossings on a compact time horizon for each fixed level pair, and no probability of an endpoint exactly at a level since \(Z(t)\) has a density. The scaled initial masses tend to zero uniformly in the selected one or two labels. Thus for each \(I=F,FG\), \(B_I(bt)\to EI(t)\) in \(L^2\) at fixed \(t\). This proves convergence of (3), after division by \(b\) and using \(v=bt\), on every bounded \(t\)-interval in \(L^1\), uniformly in the upper integration endpoint. The path flags need not be independent for different levels on the same scalar \(Z\), which is why the right side of (2) uses one shared path.

## 3. Uniform tail and terminal convergence

For hit flags the diagonal scaled bracket tail is uniformly exponentially bounded after integration, as in the preceding CLT. For a downcrossing flag \(F=V_{\ell,r}\), any currently inactive allele has frequency at most \(rb\), so
\[
 0\le B_F(1-B_F)\le1-B_F\le\sum_i X_i\mathbf1_{\{X_i\le rb\}} .
 \tag{4}
\]
A one-spine occupation estimate controls the entire late tail in (4). Let \(0<B\le1/2\). For the one-coordinate mutation-2 generator \(\mathcal A_1=(1-x)(\tfrac12 x\partial^2+\partial)\), a nonnegative potential \(h_B\) with \(\mathcal A_1 h_B=-\mathbf1_{\{x<B\}}\), \(h_B(1)=0\), is given by
\[
 h_B'(x)=-2x^{-2}\int_0^x v/(1-v)\,dv \quad(x\le B),\qquad
 h_B(x)=-B^2 h_B'(B)(1/x-1) \quad(x\ge B),
\]
integrating the first expression back from the matched value at \(B\). The function and first derivative match there, and \(|h'_B|\le2\) on \([0,B]\), with derivative limit \(-1\) at zero. Hence \(h_B(x)\le4B\min(1,B/x)\) with value \(4B\) allowed in the bound at zero. Piecewise Itô (or smoothing near \(B\), using the zero occupation time at that nondegenerate level) and nonnegativity give
\[
 E_x^{\mathcal A_1}\int_0^\infty \mathbf1_{\{X(v)\le B\}}\,dv
          \le 4B\min(1,B/x).
 \tag{5}
\]
There is no need to assume an absorption time estimate for this tilted process.

Taking \(B=rb\), using the one-coordinate size-bias identity at each time under the integral, and applying (5) at time \(bT\), we get
\[
 \int_T^\infty E[B_F(bt)(1-B_F(bt))]\,dt
 \le 4r \sum_i p_i\,E_{p_i}^{\mathcal A_1}
             \min(1,r/(X(bT)/b)).
\]
For fixed \(T>0\) the limsup as \(b\downarrow0\) is at most \(4r\,E\min(1,r/Z(T))\) by the uniform one-coordinate scaling. This tends to zero as \(T\to\infty\), by \(Z(T)\stackrel d=T Z(1)\) and \(Z(1)>0\) almost surely. For any two flags, the absolute cross density in (3) is bounded by the square root of the product of their diagonal densities, hence at most half their sum. The late tails are therefore uniformly negligible for the entire deterministic covariance matrix, and its limiting integrals converge. The same diagonal and cross estimates apply to the Gaussian covariance formula in (2).

The bracket matrix for the normalized continuous martingales \(L^F/\sqrt b\) thus converges in probability at terminal time to the covariance integrals in (2) before the \(c_F c_G\) multiplication. Apply Cramér–Wold and the Brownian time-change argument of the preceding CLT to each linear combination, and then use the two terminal identities. This proves (1)–(2) uniformly for arrays whose maximum initial mass is at most \(b^2\).

Finally choose deterministic splice times in the original 0-Wright–Fisher construction so small that with probability tending to one the maximum frequency has never exceeded \(b^2\) before the splice. The ranked zero entrance supplies such times. Then no listed upper threshold has yet been hit, so every flag restarts correctly, and the conditional embedded forward family given its ranked masses is the ordinary neutral Wright–Fisher process. Use the uniform finite-array result and the vanishing probability of the exceptional event. No assertion of a product tilt through mixed phases or conditioning on future marks is used.