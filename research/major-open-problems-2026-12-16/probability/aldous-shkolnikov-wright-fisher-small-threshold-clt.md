# Small-threshold Gaussian fluctuations in the zero-entrance Wright–Fisher process

Research draft, 18 December 2026. Proposed proof for independent review, not externally refereed.

Use the neutral 0-Wright–Fisher process of [Aldous–Shkolnikov, EJP 18 (2013), no. 47, §6](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-18/issue-none/Fluctuations-of-martingales-and-winning-probabilities-of-game-contestants/10.1214/EJP.v18-2422.pdf#page=16), and let \(N_b\) count the distinct alleles whose maximum frequency reaches \(b\). The [exact count law](aldous-shkolnikov-wright-fisher-threshold-count-law.md) gives the finite-threshold generating function and the variance equivalent below. This companion proves the Gaussian limit and the joint Gaussian law at any finite collection of proportional thresholds. It uses a stopped total-mass martingale, avoiding a replacement of the moving normalized frequency level by a fixed branching-process barrier. No general claim for other 0-feasible processes is made, and the CLT is not itself a separate clause of their original Problem 6.1. A targeted search found no prior statement for this count.

Let \(T,T'\) be independent copies of the exit time of standard four-dimensional Brownian motion from the radius-two ball, starting at the origin, and let \(U(t)=P(T>t)\). For \(r,s>0\) define
\[
 K(r,s)=\frac{r\wedge s-E[\min(rT,sT')]}{rs}
       =\frac1{rs}\int_0^\infty
          \big[U(t/(r\wedge s))-U(t/r)U(t/s)\big]\,dt .
 \tag{1}
\]
Here \(ET=1\). At each finite collection \(r_1,\ldots,r_k>0\), as \(b\downarrow0\),
\[
 \left(\sqrt b\,[N_{r_jb}-1/(r_jb)]\right)_{j=1}^k
       \ \Longrightarrow\ {\cal N}(0,(K(r_i,r_j))_{i,j}).
 \tag{2}
\]
At \(r=1\) the variance of the limit is \(c_*=1-E\min(T,T')=\tfrac12E|T-T'|\in(0,1)\). This is the same \(c_*\) as in \(\operatorname{Var}(N_b)\sim c_*/b\), not the constant 1 from treating a fixed branching-mass barrier as the original frequency barrier. The proof also gives an early-time law: the number \(N_{rb}(bt)\) of distinct hits by time \(bt\), times \(rb\), converges in probability to \(1-U(t/r)\) uniformly over bounded \(t\)-intervals, for each fixed \(r>0\).

## 1. Stop each coordinate at its first threshold

First take an ordinary neutral Wright–Fisher process \(X\) with a finite, possibly growing number of alleles and deterministic initial masses \(\mathbf p=\mathbf p(b)\) satisfying \(\max_i p_i=o(b)\) as \(b\downarrow0\). Zero masses may be omitted. For threshold \(rb\), eventually above every initial mass, let \(\sigma_{i,r}\) be the first time coordinate \(i\) reaches \(rb\), with infinity allowed. Define
\[
 A_r(v)=\sum_i X_i(v)\mathbf1_{\{\sigma_{i,r}>v\}},\qquad
 L_r(v)=\sum_i (X_i(v\wedge\sigma_{i,r})-p_i).
\]
Then \(L_r\) is a continuous martingale, exactly \(A_r(v)+rb N_{rb}(v)-1\); once an allele hits the threshold its stopped frequency is \(rb\). Eventually allele fixation occurs, the winner has passed the threshold, and the others not yet hit have zero frequency. Thus \(L_r(\infty)=rb N_{rb}-1\). There is no need to order simultaneous threshold hits.

The covariance matrix of the neutral Wright–Fisher coordinates is \(x_i\mathbf1_{i=j}-x_ix_j\) per unit time. The intersection of the not-yet-hit sets at levels \(rb\) and \(sb\) is the not-yet-hit set for the smaller threshold. Therefore their martingale brackets are exactly
\[
 \langle L_r,L_s\rangle_v
    =\int_0^v \big[A_{r\wedge s}(w)-A_r(w)A_s(w)\big]\,dw .
 \tag{3}
\]
The predictable stopped indicators and the strict comparison in the definition of \(A\) differ at most on the individual threshold times, which have no effect on the \(dw\) integral. The identity automatically captures the total-mass normalization and its covariance correction.

## 2. The unhit mass has a deterministic profile

Use the product tilt from the exact-law paper, now at a deterministic horizon. In one tracked coordinate with initial \(p_i\), density \(X_i(v)/p_i\) is the mutation-2 tilt, with generator \(\mathcal A_1\). In two tracked coordinates from \(p_i,p_j\) the density is \(e^v X_i(v)X_j(v)/(p_i p_j)\) since \(\mathcal L_2(xy)=-xy\). Write \(\sigma_{rb}^{(m)}\) for the first hit of \(rb\) among the \(m\) active coordinates under the tilted law (mutation 2 per tracked allele, 0 on the aggregate). We obtain at \(v=bt\)
\[
 \begin{split}
 E A_r(bt)&=\sum_i p_i\,P_{p_i}^{\mathcal A_1}
                                      (\sigma_{rb}^{(1)}>bt),\\
 E A_r(bt)^2
    &=O(b)+e^{-bt}\sum_{i\ne j}p_ip_j\,P_{(p_i,p_j)}^{\mathcal A_2}
                                      (\sigma_{rb}^{(2)}>bt).
 \end{split} \tag{4}
\]
The nonnegative diagonal contribution is at most \(rb\): each still-unhit mass is less than \(rb\) and their sum is at most 1.

After the time change \(v=bt\) and division of masses by \(b\), the tilted diffusion with \(m=1,2\) has drift \(1-mb x_i\) and covariance \(x_i\mathbf1_{i=j}-b x_i x_j\). On compact boxes these converge to the drift and covariance of independent \(dY_i=dt+\sqrt{Y_i}\,dW_i\) started at zero. Bounded-coefficient tightness after stopping in a larger box and uniqueness of the independent squared-Bessel martingale problem give convergence up to the first hit of \(r\), as in the proof of the variance equivalent in the companion. The limiting paths cross the boundary immediately, and the first-hit law has no atom at positive fixed times, since \(Y_i(t)\) has a density there and a hit at exactly \(t\) requires \(Y_i(t)=r\). The limit is uniform over possible tracked initial masses in (4) whenever \(\max p_i=o(b)\): along any sequence of such coordinates the divided initial vector tends to zero. A limiting coordinate has the law of one quarter of a dimension-four squared Bessel process, and its hitting time of \(r\) is \(rT\) by scaling. Since the ordered distinct-pair weights sum to \(1-\sum_i p_i^2\to1\), (4) proves for every fixed \(r,t>0\)
\[
             A_r(bt)\longrightarrow U(t/r)\quad\text{in }L^2.
 \tag{5}
\]

There is a uniform integrable bound on the tails of (4). For the rescaled one-coordinate tilt below the level \(r\), the drift \(1-bx\) is at least \(1/2\) for all sufficiently small \(b\). Stopped Itô on the coordinate gives mean exit time at most \(2r\) uniformly over starting states \(0\le x\le r\); Markov's inequality at successive time intervals of length \(4r\) then gives a geometric survival bound. Hence \(E A_r(bt)\le C_r e^{-c_rt}\) uniformly in the array. This, (5), and the bound \(0\le A_r\le1\) imply
\[
 \int_0^\infty E\Big|A_{r\wedge s}(bt)-A_r(bt)A_s(bt)
      -[U(t/(r\wedge s))-U(t/r)U(t/s)]\Big|\,dt\longrightarrow0.
 \tag{6}
\]
Use (5) on each compact time interval and for the tail use that \(A_{r\wedge s}\le\min(A_r,A_s)\), making the nonnegative bracket density bounded by \(A_{r\wedge s}\), and similarly for the limiting functions.

## 3. Martingale limit and the zero-entrance transfer

By (3) and (6), the brackets of \(L_r(bt)/(r\sqrt b)\) converge uniformly in time, in \(L^1\) for the sup difference, to the deterministic continuous matrix whose \(r,s\) entry is the integral in (1) up to time \(t\). At terminal time apply Cramér–Wold. Each linear combination is a continuous martingale whose terminal quadratic variation converges in probability to the corresponding deterministic nonnegative quadratic form in \(K\). The Dambis–Dubins–Schwarz time change (extend its Brownian motion past the terminal bracket if necessary) gives its centered normal limit: the Brownian argument time is close in probability to a constant, and the Brownian modulus of continuity on a fixed compact interval is tight, with no independence of the clock needed. This proves (2) for the finite initial arrays, including degenerate linear combinations. The bounded-time law follows from (5), the identity for \(L_r\), and \(E\sup_{v\ge0}|L_r(v)|^2=O_r(b)\) by (3), the tail estimate and Doob. Pointwise convergence of the nondecreasing count to its continuous limiting profile gives uniform convergence in probability on bounded intervals by a finite deterministic mesh.

For the 0-Wright–Fisher process, take a deterministic splice time \(\epsilon_b=o(b)\) in the original construction so small that the chance of a maximum frequency exceeding \(b^2\) at any time \(0<t\le\epsilon_b\) is at most \(b\). This is possible by continuity of the ranked process at its zero entrance. In particular, for small \(b\) there is with probability tending to one no prior hit of any \(r_jb\), and the ranked masses at the splice have maximum at most \(b^2\). At that positive splice, the conditional law of the embedded forward family given only its ranked initial masses is ordinary neutral Wright–Fisher with those finite masses. The finite-array proof is uniform over configurations with maximum at most \(b^2\), by the uniform one- and two-coordinate limits used in (4)–(6). Thus it applies to the restarted counts conditional on the current configuration; there is no conditioning on a future event or on the entire pre-splice history. The true counts coincide with those restarted counts with probability tending to one (and bounded-time counts merely have the time shift \(\epsilon_b/b\to0\)). This proves the zero-entrance statement.