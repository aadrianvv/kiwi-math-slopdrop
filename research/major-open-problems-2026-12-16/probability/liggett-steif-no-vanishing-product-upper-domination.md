# The smallest Bernoulli upper comparison jumps at the contact-process critical point

**Research draft, 19 December 2026.** [Liggett and Steif (2006), §8 Question 1, p. 242](https://www.numdam.org/article/AIHPB_2006__42_2_223_0.pdf#page=20) ask, for fixed \(d\ge1\) and every \(\rho>0\), whether some \(\lambda>\lambda_c\) has upper invariant contact-process law stochastically below Bernoulli(\(\rho\)). The answer is **no in every dimension**. Full occupation of a large box has a per-site exponential probability bounded below uniformly all the way down to the supercritical edge. This does not decide their Question 2 about spatial percolation; that question is not equivalent to product upper domination.

## 1. Statement

Use recovery rate one and infection rate \(\lambda\) on each oriented nearest-neighbor edge of \(\mathbb Z^d\), and write \(\bar\nu_{\lambda,d}\) for the upper invariant law and \(\theta_d(\lambda)>0\) for the common one-site occupation probability when \(\lambda>\lambda_c(d)\). There is a finite \(C_d\), independent of \(\lambda>\lambda_c(d)\) and of \(m\ge1\), such that for \(Q_m=\{0,\ldots,2^m-1\}^d\),
\[
 \bar\nu_{\lambda,d}(\eta\equiv1\text{ on }Q_m)
             \ \ge\ \theta_d(\lambda)\exp[-C_d |Q_m|].             \tag{1}
\]
Consequently \(\bar\nu_{\lambda,d}\preceq\pi_\rho\) implies \(\rho\ge e^{-C_d}\) for every \(\lambda>\lambda_c(d)\), by taking roots of order \(|Q_m|\) and then \(m\to\infty\).

Equivalently, the \(|B|^{-1}\)-th power of the full-occupation probability, in the limit over integer cubes \(B\) of side \(L\to\infty\), has a strictly positive uniform lower bound on the supercritical side, whereas it is zero at and below criticality by [Bezuidenhout–Grimmett (1990)](https://www.statslab.cam.ac.uk/~grg1000/papers/aop18-1462.pdf). The limit exists for each supercritical \(\lambda\): the upper law is associated (by the Harris construction from all ones and weak convergence), so filling disjoint translates of a fixed cube costs at most the product of their individual inverse probabilities. Tile a large cube by fixed cubes and use the one-site probability as a product lower bound on the leftover sites, whose relative volume tends to zero. The resulting limit equals the supremum of the normalized full-cube probabilities at finite side lengths.

## 2. Dimensions \(d\ge2\): deterministic space-time trees with linear volume cost

Start in stationarity at a deterministic time before zero, and retain only the event of occupation of one designated anchor of \(Q_m\) at that time; it has probability \(\theta_d(\lambda)\) and is independent of future graphical marks. In dimension \(d\ge2\), select the lower corner as the anchor of each dyadic cube. In a side-\(2^j\) parent, a single occupied anchor can be made to occupy all \(2^d\) child anchors at a common deterministic deadline after a time \(T_j=O_d(2^j)\). Indeed, take one fixed nearest-neighbor coordinate path from the parent anchor to each child anchor inside the parent. Walk along these paths in a fixed order, allocating one unit of time and one required arrow per edge step. In each slot forbid recovery at that step's two endpoints, at the parent anchor, and at child anchors that have already received occupation. Empty steps, if any, need only keep the acquired anchors. The number of constrained vertex-unit slots is at most \((2+2^d+1)T_j\) and the number of required arrows is at most \(T_j\); success has probability at least \(\exp(-c_d 2^j)\) with finite \(c_d\), uniformly in \(\lambda>\lambda_c(d)\ge (2d)^{-1}\) (the crude lower bound follows by domination by a birth–death branching process). Distinct parent cubes at a level use disjoint clocks, and successive levels use disjoint deterministic slabs.

Run the levels \(j=m,m-1,\ldots,1\) in order, ending at time zero. All singleton anchors are then occupied. Conditional on the original anchor, the negative log cost is at most
\[
           c_d\sum_{j=1}^m 2^{d(m-j)}2^j
                       \le C_d 2^{dm}\quad(d\ge2).                \tag{2}
\]
This proves (1). The same proof in \(d\ge2\) works at any **fixed** spread-out range with positive nearest-neighbor rates throughout the supercritical interval, with \(C_d\) then depending on the range; it does not estimate the large-range limit of stochastic domination.

## 3. Dimension one: a polynomial-cost critical binary split

The same deterministic scheme would cost \(O(m2^m)\) in one dimension. Instead use the critical process inside the parent. Let \(B_r=[-r,r]\cap\mathbb Z\), let \(\eta_t^B\) be the contact process confined to \(B_r\) from \(\{0\}\), and put \(M_B(t)=\mathbb E|\eta_t^B|\). At the one-dimensional critical parameter, there is a deterministic \(s_r>0\) and a universal \(c>0\) such that
\[
   \Pr_{\lambda_c}(\{-r,r\}\subseteq\eta_{s_r}^B)
                             \ge c(1+r)^{-10}, \qquad r\ge1.      \tag{3}
\]

First, at criticality,
\[
 U_B(\lambda_c):=\lambda_c\sum_{y\in\{-r,r\}}
                 \int_0^\infty \Pr_{\lambda_c}(y\in\eta_s^B)\,ds
                         \ \ge\ 1.                               \tag{4}
\]
For proof, at general \(\lambda\) write \(M(t)\) for the expected size of the unrestricted process started from the origin. Every path from \((0,0)\) to time \(t\) either stays in \(B_r\), or has a first outward arrow \(y\to z\) at some \(s\le t\). Its prefix reaches \(y\) within \(B_r\) just before \(s\), and the rest of the path from \(z\) can be unrestricted, including re-entry. Summing over these outward arrows and all endpoints, the Poisson formula for a marked arrow at time \(s\) and independence of graphical marks before and after the inserted arrow give
\[
 M(t)\le M_B(t)
     +\lambda\sum_{y\in\{-r,r\}}\int_0^t
                     \Pr_\lambda(y\in\eta_s^B)\,M(t-s)\,ds.
\]
There is one outward arrow type at each boundary vertex, and the future mean from \(z\) is \(M(t-s)\) by translation invariance. Thus, for \(\chi_T=\int_0^T M(t)\,dt\),
\[
            \chi_T\le \int_0^\infty M_B(t)\,dt +U_B(\lambda)\chi_T.
\]
Every \(\chi_T\) is finite by the branching comparison. At fixed \(r\) the finite-chain integrals are finite and continuous in \(\lambda\): uniformly on compact sets of rates, one unit with no arrows and at least one recovery at each vertex gives a positive extinction probability from every state, and hence an integrable geometric tail. If (4) failed, \(U_B<1\) would persist for some \(\lambda>\lambda_c\), implying \(\sup_T\chi_T<\infty\), contrary to \(\Pr_\lambda(\text{survival})>0\).

By reflection, the right endpoint alone has integrated occupation at least \(1/(2\lambda_c)\). [Durrett–Schonmann–Tanaka (1989), Theorem 1.6](https://sites.math.duke.edu/~rtd/reprints/paper50.pdf#page=2) give extinction time \(o_P(N^4)\) at criticality on a length-\(N\) interval started fully occupied, with no external infections and death rate one. Thus in \(B_r\), at time \(C(1+r)^4\) extinction has probability at least \(1/2\) for all sufficiently large \(r\). Attractiveness and the Markov property give survival probability at most \(2^{-k}\) after \(k\) such intervals, also from a single site. The integral of the survival probability beyond \((1+r)^5\) tends to zero. Consequently for some deterministic \(s_r\le(1+r)^5\),
\[
                \Pr_{\lambda_c}(r\in\eta_{s_r}^B)
                               \ge c_0(1+r)^{-5}.
\]
The same bound holds for \(-r\) at this **same** time. The two endpoint-connection events are increasing in arrows and decreasing in the independent recovery marks, so their intersection has at least the product probability by the Poisson Harris inequality. Finitely many small \(r\) are included by choosing positive-probability deterministic arrow-path events and decreasing \(c\). This proves (3). For \(\lambda>\lambda_c(1)\), the bound holds with the same times by monotone addition of arrows.

In a parent interval of length \(2^j\) with \(j\ge2\), designate the vertex at its left endpoint plus \(2^{j-1}\) as its anchor. The two child anchors lie at offsets \(\pm r\), \(r=2^{j-2}\), and the whole length-\((2r+1)\) interval used in (3) lies in the parent. In the stage of duration \(s_r\), (3) ensures that one occupied parent anchor makes both child anchors occupied at its terminal time. At \(j=1\), use one unit with no recovery at either vertex and a required arrow from the occupied anchor to the other. Different parent intervals at each level have disjoint graphical resources; the fixed level deadlines ensure independent successive time slabs. A side-\(2^m\) final interval is therefore fully occupied, conditional on its original anchor, with probability at least
\[
       \exp\left[-C\sum_{j=1}^m 2^{m-j}(1+j)\right]
                      \ \ge\ \exp[-C'2^m].
\]
Starting in stationarity as before proves (1) also on \(\mathbb Z\).

## 4. Prior and scope

[Ráth–Valesin (2022), §1.3, p. 1811](https://pure.rug.nl/ws/portalfiles/portal/663834783/21_AIHP1214.pdf#page=5) explicitly restate this near-critical upper-domination question as open. Their distinct upper product comparison in Remark 1.5, equation (11), uses \(\lambda/(1+\lambda)\) in **total outward infection rate** notation (their nearest-neighbor parameter is \(2d\) times ours). It does not go to zero at criticality. [Durrett–Schonmann (1988), Theorem 1](https://sites.math.duke.edu/~rtd/reprints/paper43.pdf#page=5) derive a fixed-supercritical large-deviation law for occupation density in one dimension; the uniform finite exponential cost of full occupation down to the critical edge is the needed different conclusion here. The proof does not give the exact endpoint rate, Bernoulli product upper thresholds above \(e^{-C_d}\), or the near-critical spatial percolation clause.
