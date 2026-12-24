# The winning-threshold count in the zero-entrance Wright–Fisher process

Research draft, 18 December 2026. Proposed proof for independent review, not externally refereed.

[Aldous–Shkolnikov, *Fluctuations of Martingales and Winning Probabilities of Game Contestants*, EJP 18 (2013), no. 47, §6.1, published pp. 16–17, Problem 6.1](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-18/issue-none/Fluctuations-of-martingales-and-winning-probabilities-of-game-contestants/10.1214/EJP.v18-2422.pdf#page=16) ask for the laws of the number \(N_b\) of alleles ever reaching frequency \(b\) and the total downcrossings \(D_{ab}\) in the neutral 0-Wright–Fisher process. They explicitly leave even the variance of \(N_b\) open and give the two-coordinate boundary-value formulation (6.2). We give the full \(N_b\) distribution as an absolutely convergent generating-function formula, with an explicit finite-dimensional expectation for each coefficient and a factorial truncation bound. The variance formula is a two-coordinate expectation, not an elementary closed form. We also derive its sharp small-\(b\) equivalent. This note does not handle the downcrossing part. Targeted searches found no prior formula for the stated law. The Doob transform and polynomial Wright–Fisher semigroup are standard methods; the point here is the choice and successive removal of the product tilt at threshold hits.

## 1. Formula for the law

Fix \(0<b<1\). A stage with \(m\ge1\) active coordinates runs an ordinary Wright–Fisher diffusion with mutation parameters \(2\) in each active coordinate and \(0\) in the aggregate of all other types. In active coordinates \(x\) in the simplex \(\Delta_m=\{x_i\ge0,\ \sum_i x_i\le1\}\), the generator is
\[
 \mathcal A_m f
 =\frac12\sum_{i,j\le m} x_i(\mathbf1_{i=j}-x_j)\partial_{ij}f
       +\sum_{i\le m}(1-mx_i)\partial_i f .
 \tag{1}
\]
Start the \(k\)-stage system with \(k\) zero active coordinates and the entire mass in the aggregate. Run until an active coordinate reaches \(b\). Remove that coordinate from the active vector, add its weight to the aggregate, keep the other active coordinates unchanged, and restart with the generator for one fewer active coordinate. If a further coordinate is already at \(b\), the next waiting time is zero; remove such coordinates in any order. Let \(\tau_m\) be the elapsed time in the stage with \(m\) active coordinates, and set
\[
 r_0(b)=1,\qquad r_k(b)=
    E\exp\!\left[-\sum_{m=1}^k \binom m2 \tau_m\right].
 \tag{2}
\]
Thus \(0\le r_k\le1,\ r_1=1\). The waiting times are finite; only the first \(k-1\) stages contribute to the exponential.

**Theorem.** For every \(k\ge0\),
\[
 E[(N_b)_k]=b^{-k}r_k(b),\qquad
 E[z^{N_b}]=\sum_{k=0}^\infty
             \frac{r_k(b)}{k!}\left(\frac{z-1}{b}\right)^k,
 \tag{3}
\]
where \((N_b)_k=N_b(N_b-1)\cdots(N_b-k+1)\). The series is entire. In particular for each \(n\ge0\) the probability mass is
\[
 P(N_b=n)=\frac{1}{n!\,b^n}
       \sum_{j=0}^\infty \frac{(-1)^j r_{n+j}(b)}{j!\,b^j}.
 \tag{4}
\]
Truncating (3) or (4) has the immediate absolute remainder bound obtained by replacing every omitted \(r_k\) by 1. In the case \(k=2\), let \(\tau_b\) be the first time either coordinate of (1) with \(m=2\), started at \((0,0)\), reaches \(b\). Then
\[
 \operatorname{Var}(N_b)=\frac1b+\frac{E e^{-\tau_b}-1}{b^2}.
 \tag{5}
\]
This includes \(b>1/2\): the state space is the intersection with the simplex, not the entire square in the boundary-value shorthand of (6.2).

## 2. Product tilt and the entrance limit

Let \(\mathcal L_m\) be the neutral part of (1), and \(H_m(x)=\prod_{i=1}^m x_i\). Neutral Wright–Fisher projections retain exactly this generator when the untracked coordinates are aggregated. Direct differentiation gives
\[
 \mathcal L_m H_m=-\binom m2H_m,\qquad
 H_m^{-1}\mathcal L_m(H_m f)+\binom m2 f=\mathcal A_m f
 \quad\text{where }H_m>0 .
 \tag{6}
\]
Consequently for a strictly positive active initial vector \(x\), the change of measure from the neutral path is the density \(e^{\binom m2 t}H_m(X_t)/H_m(x)\) on each finite-time sigma-field; it is a true martingale since it is bounded on finite horizons.

Write \(F_m(x)\) for the neutral probability that every tracked coordinate ever reaches \(b\), in the sense \(\sup X_i\ge b\) (including time zero), and set \(F_0=1\). For \(0<x_i\le b\), let \(\sigma=\inf\{t:\max_iX_i(t)\ge b\}\). At a finite \(\sigma\), choose a coordinate \(j\) with \(X_j=b\), or if \(\sigma=0\) a coordinate initially at \(b\). Removing \(j\) by aggregation leaves the same neutral law on the remaining \(m-1\) coordinates. The conditional continuation probability is \(F_{m-1}(X_{\hat j})\); simultaneous hits are already registered by its initial-value convention. If some tracked coordinate is zero at \(\sigma\), without having hit before this first threshold, the continuation is zero. Optional stopping the nonnegative supermartingale \(H_m(X_t)\) thus proves inductively
\[
 0\le F_m(x)\le b^{-m}H_m(x)\qquad (0<x_i\le b).
 \tag{7}
\]
For arbitrary \(x\), first remove all coordinates with \(x_i\ge b\). Each removed coordinate contributes a factor \(x_i/b\ge1\) to the right side, so (7) also bounds all initial states. Active zero coordinates make both sides zero.

For positive active \(x\) with \(x_i\le b\), the ratio \(R_m(x)=b^m F_m(x)/H_m(x)\) satisfies
\[
 R_m(x)=E^{\mathcal A_m}_x
       [e^{-\binom m2\sigma}R_{m-1}(X_{\hat j}(\sigma))].
 \tag{8}
\]
Use the change of measure on \(\{\sigma\le T\}\) and then let \(T\to\infty\); on the tilted side the payoff is bounded by (7). This identity can be iterated after each removal. Ties need no distributional assumption: on the boundary where several coordinates equal \(b\), dropping any one gives the same ratio because all the other displayed occurrences of \(b\) are already counted and each dropped weight is exactly \(b\). Formula (2) will follow from the \(x\to0\) limit of (8).

Here are the details permitting that limit. Neutral and mutated Wright–Fisher path laws are continuous in the initial point on each compact time interval. One can see this directly from their bounded diffusion coefficients and drift by tightness of the continuous martingale problems, with uniqueness from their triangular polynomial moment equations; polynomials determine laws on the compact simplex. Under (1), all active coordinates are strictly positive simultaneously at every positive time, even if some start at zero. For instance, take independent squared Bessel processes of dimension \(4\) for the active masses and of dimension \(0\) for the aggregate, started at the specified masses. Normalize by their sum \(S\), using clock \(\int 4/S\); Itô's formula gives (1). The dimension-four processes, squared norms of four-dimensional Brownian motions, are positive for all positive times. The clock runs forever: Itô's formula for \(\log S\) gives drift \((4m-2)\int S^{-1}\) and martingale quadratic variation \(4\int S^{-1}\), so finiteness of the integral would imply a finite positive limiting \(S\), a contradiction.

The first hit of \(b\) by a specified active coordinate under (1) has a uniformly bounded mean for initial values in \([0,b]\). Its scalar generator is \(\tfrac12 u(1-u)\partial^2+(1-mu)\partial\). A bounded nonnegative solution of the mean-time equation on \([0,b]\), with zero value at \(b\), is obtained by integrating the derivative
\[
 -\frac{\int_0^u 2 v(1-v)^{2m-3}\,dv}
         {u^2(1-u)^{2m-2}} .
\]
The derivative has finite limit \(-1\) at zero (and a smooth extension there), so stopped Itô and monotone convergence give the uniform bound. In particular \(\sigma<\infty\) under the tilt from \(x=0\) or any relevant initial configuration.

A hit of a level strictly between \(0\) and \(1\) by an active coordinate is followed immediately by values on both sides, because the one-dimensional quadratic variation rate there is strictly positive and the drift is locally bounded. This fact, the compact-time path continuity, and the preceding finite exit time show joint continuity in law of the first-exit time and state from the centered entrance \(x\to0\), with the tilted generator. Indeed before the first hit one stays below threshold on every strictly earlier compact time interval, and there is a value above arbitrarily soon after the hit. In the limiting exit state all active coordinates are positive, as \(\sigma>0\) by path continuity. Finally \(F_m\) is continuous on the simplex. For finite horizons use the same strict-crossing property for each neutral coordinate and take a horizon with no endpoint at \(b\) in the limiting process (such horizons exist by zero occupation of this level). The error from late hits is uniformly at most \(2m\log 2/T\), since each neutral coordinate's absorption time in \(\{0,1\}\) has mean \(-2[u\log u+(1-u)\log(1-u)]\). Starting at \(b\) presents no issue because there is immediately a strict crossing. Therefore the boundary payoff \(b^m F_m(x)/H_m(x)\) is bounded by 1 and continuous wherever all active coordinates are positive, regardless of ties. Use it in (8) on the first-hit surface to pass to \(x\to0\). The result is
\[
 \lim_{x\to0,\ x_i>0} \frac{b^m F_m(x)}{\prod_i x_i} = r_m(b).
 \tag{9}
\]
This is a joint entrance limit, not just a limit along equal initial masses.

## 3. Passage from finite labels to the zero entrance and evaluation

Conditional on the current configuration \(\mathbf p\) at a positive splice time \(s\) of the original 0-Wright–Fisher construction, the future unranked (relabelled) family is an ordinary \(\mathbf p\)-Wright–Fisher process; this is how [§6 and Proposition 3.6](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-18/issue-none/Fluctuations-of-martingales-and-winning-probabilities-of-game-contestants/10.1214/EJP.v18-2422.pdf#page=7) build the compatible forward segments. A fixed finite set of its labels has the neutral projection just used. Write \(N_b^{(s)}\) for the number of distinct hits from time \(s\) onward. Its conditional falling factorial of order \(k\) is the sum of \(F_k(p_{i_1},\ldots,p_{i_k})\) over ordered tuples of distinct labels. By (7) this sum is at most \(b^{-k}\), even if some \(p_i\ge b\). As \(s\downarrow0\) along the splice times, \(\max_i p_i\to0\) almost surely by the entrance property. The sum of \(\prod_j p_{i_j}\) over distinct tuples tends to 1, since a collision in \(k\) independent draws from \(\mathbf p\) has probability at most \(\binom k2\max_i p_i\). The joint limit (9) is uniform over all tuples with maximum frequency tending to zero. It gives the limit \(b^{-k}r_k(b)\) of the conditional falling factorial. The counts \(N_b^{(s)}\) increase to \(N_b\), so monotone convergence for the counts and bounded convergence for these conditional expectations yield the first identity in (3). The factorial expansion is absolutely integrable for every complex \(z\), with absolute bound \(\exp(|z-1|/b)\); this yields the remaining identities by Taylor series and termwise extraction. The exact variance (5) follows since \(\binom22=1,\ \binom12=0\).

For clarity, the coefficients can also be expressed by convergent, deterministic finite matrix calculations, not by solving an unspecified singular PDE. For either neutral or tilted generator on \(m\) active coordinates, the monomial action with mutation parameters \(\vartheta_i\), including total parameter \(\vartheta_0\) for all types, is
\[
 {\cal L}_{\vartheta} x^\nu
 =\frac12\sum_i \nu_i(\nu_i-1+\vartheta_i)x^{\nu-e_i}
     -\frac12 |\nu|(|\nu|-1+\vartheta_0)x^\nu .
\]
Thus any polynomial transition moment is a finite triangular matrix exponential; joint deterministic-grid moments follow by successive application. One can evaluate (9) using one tilted run from \(0\) to its first threshold and its bounded boundary payoff \(b^m F_m/H_m\), with \(F_m\) evaluated by a finite-dimensional neutral run started at that state. Restrict both time horizons to finite intervals first (the uniform mean-time bounds above permit their removal). Truncate the quotient continuously when any active coordinate is less than \(\delta\), and let \(\delta\downarrow0\) after grid approximation; the true tilted exit has strictly positive coordinates. Off the quotient cutoff the same expression in terms of \(F_m\) is continuous also just past the threshold, and remains bounded by 1 by (7). Observe first-hit and subsequent neutral reach events on finer deterministic time grids. Their convergence follows from strict crossing, excluding a terminal contact by the choice of horizon. Approximate the finite grid predicates by continuous upper/lower cutoffs and then by polynomials on finite products of simplices; the thresholds \(b\) can be taken strict in the grid approximation, or use shifted smooth cutoffs and their monotone limits. This gives a concrete deterministic approximation using only the displayed polynomial matrices followed by convergent grid, cutoff and time limits. The explicit factorial bounds in (3)–(4) control how many such finite-dimensional coefficients are required.

## 4. Sharp small-threshold variance

As \(b\downarrow0\), for the two active coordinates set \(Y_i(u)=X_i(bu)/b\). Before either reaches \(1\), its drift is \(1-2bY_i\), and the covariance matrix per unit time is \(\operatorname{diag}(Y)-b\,YY^{\mathsf T}\). On compact boxes these coefficients converge to those of independent diffusions \(dY_i=du+\sqrt{Y_i}\,dW_i\) started at zero. Applying bounded-coefficient martingale tightness up to a larger box and uniqueness of the independent squared-Bessel martingale problem gives convergence of the paths stopped at the first level \(1\); that level is crossed immediately. Thus \(\tau_b/b\) converges to \(\min(T_1,T_2)\), where \(T_i\) are independent first hit times of \(1\) by \(dY=du+\sqrt Y\,dW\) started at zero. There is uniform exponential tail domination for this rescaled exit time: for \(b\le1/4\), a specified coordinate below \(1\) has drift at least \(1/2\), so its stopped mean hitting time is at most 2 uniformly over starting values in \([0,1]\), and the Markov property at successive times of length 4 gives a geometric tail. Hence
\[
 \operatorname{Var}(N_b)\sim \frac{c_*}{b},
 \qquad
 c_*=1-E\min(T_1,T_2)=\frac12E|T_1-T_2|\in(0,1).
\]
Indeed \((1-E e^{-\tau_b})/b\to E\min(T_1,T_2)\) by that domination and (5). The scalar \(Y\) is one quarter of a dimension-four squared Bessel process, so \(T_i\) is the ordinary four-dimensional Brownian exit time from the ball of radius \(2\), started at zero. In particular \(ET_i=1\) (also from stopped \(Y-u\)) and \(T_i\) is nondegenerate, proving the stated constant and strict bounds.