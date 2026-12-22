# A universal exponent for walks with the same covariance

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r006.md)

> **Lean verification:** The [full coordinate-order theorem](../../formalization/KiwiLean/P5d/FullFixedCovariance.lean) is checked. For the exponential-moment refinement, Lean uses the [finite Gaussian replacement proof](supporting/walks/finite-replacement.md), rather than invoking a strong approximation theorem. [Replay](../../formalization/replays/check-p5d.sh).

Consider a walk $S$ in dimension $d\ge2$ with iid increments of mean zero and finite positive definite covariance matrix $\Sigma$. No further moment or lattice assumption is imposed unless specified. Write $L_n^-$ and $L_n^+$ for the longest strictly and weakly increasing subsequences of the first $n$ positions, starting with time zero. Strict means a strict increase in every coordinate. Define $a_m$ and $\gamma=\gamma(\Sigma)$ by the [Brownian cell count](supporting/walks/exponent.md) with covariance $\Sigma$.

*Definitions spelled out (verification campaign).* Let $B$ be Brownian motion on $[0,1]$ with covariance $\Sigma$ per unit time. For $m\ge0$ let $A_m(B)$ be the largest number of distinct closed dyadic cells of length $2^{-m}$ from which one can choose one time each, in increasing order, so that the chosen values are coordinatewise nondecreasing (adjacent cells may use their common endpoint twice). Put $a_m=\mathbb E A_m(B)$ and $\gamma(\Sigma)=\lim_m m^{-1}\log_2 a_m$; the limit exists and equals $\inf_{k\ge1}k^{-1}\log_2(C_0(k+1)a_k)$ by the submultiplicativity argument of the exponent note, which uses only scaling and independent increments and so applies to every $\Sigma$. A walk subsequence is weakly increasing if $S_{i_1}\le S_{i_2}\le\cdots$ coordinatewise with $i_1<i_2<\cdots$, and strictly increasing if every coordinate increases strictly; $L_n^\pm$ are taken over $S_0,\ldots,S_{n-1}$. The source questions are [Angel, Balka and Peres, Question 5.2](https://arxiv.org/abs/1407.2860) (v3, p. 17: order of magnitude of the weakly increasing LIS of the $d$-dimensional *simple* walk, $d\ge2$; whether the greedy exponent $c_2=1/3$ can be improved; whether an upper exponent $C_d\to0$ exists) and [Balka and Peres, Question 1.10](https://arxiv.org/abs/1406.2789) = [Angel, Balka, Máthé and Peres, Question 1.8](https://arxiv.org/abs/1504.04789) (the supremal Hausdorff dimension of sets on which standard $d$-dimensional Brownian motion is coordinatewise nondecreasing). The theorem below identifies the walk exponent with that Brownian dimension for every nonsingular $\Sigma$ and shows that the supremum is attained, but does not evaluate it in any fixed dimension; only the sub-question $C_d\to0$ is answered outright, by the high-dimensional note.

**Proposed theorem.** For either choice of order,
$$
 \lim_{n\to\infty}\frac{\log L_n^\pm}{\log n}
 =\lim_{n\to\infty}\frac{\log\mathbb E L_n^\pm}{\log n}
 =\gamma\quad\text{almost surely}.
$$
The exponent is the maximum Hausdorff dimension for either strictly or weakly increasing restrictions of Brownian motion of covariance $\Sigma$. It satisfies
$$
 \frac{\log_2 a_m}{m}=\gamma+O_\Sigma\left(\frac{\log m}{m}\right).
$$
The same error holds with $a_m$ replaced by the expected strict or weak optimum on just the $2^m$ integer Gaussian samples. Thus only finite Gaussian integrals are needed at each scale.

If the increments have a finite exponential moment in a neighborhood of zero, including the case of simple symmetric walk, we obtain the stronger conclusion
$$
 \log L_n^\pm=\gamma\log n+O_{\rm law}(\log\log n)
 \qquad\text{almost surely for all sufficiently large }n,
$$
and likewise for the logarithm of the expectation. For identity covariance the [high-dimensional argument](supporting/walks/high.md) gives $\gamma(I_d)\sim 1/d$. These estimates refine the power-law order in [Angel, Balka and Peres, Question 5.2](https://arxiv.org/abs/1407.2860). For the plane see the later [lower](supporting/walks/planar-lower.md) and [upper](p5e-planar-restrictions.md) bounds giving $1/3<\gamma(I_2)<1/2$. The exact values in fixed dimensions and sharp factors below the power scale are left open.

## Inputs and covariance

The counting, dimension, upper transfer and disjoint-interval arguments in the [exponent note](supporting/walks/exponent.md) apply verbatim with Brownian covariance $\Sigma$ and the corresponding walk limit. They use independent increments, scaling and the functional CLT. In particular with $b_j^\pm=\mathbb E L_{2^j}^\pm$,
$$
 \limsup_{j\to\infty}j^{-1}\log_2 b_j^+\le\gamma,\qquad
 a_m\ge 2^{m\gamma}/(C(m+1)).
 \qquad(1)
$$
The second bound follows from the infimum formula there. Both discrete counts satisfy the same geometric tail estimate by the stopping argument, so the probability of reaching half the mean is bounded below by an absolute constant $c>0$.

Use the [strict Gaussian gap lemma](supporting/walks/shear.md), writing $N=2^m$. For a Gaussian walk of covariance $\Sigma$ there is, with probability at least $p>0$, a chain of length at least $R_m=c_\Sigma a_m/m^{12}$ with all successive coordinate gaps at least $m^2/2$. Here and below $m$ is sufficiently large, $p$ is fixed, and we decrease $c_\Sigma$ as needed.

To check the lemma in this generality, the planar density bound acquires a factor $1/\sqrt{\det\Sigma_{[2]}}$ for the leading two-by-two submatrix, and the displacement constants depend on the marginal variances. With $A=\mathbf1\mathbf1^\top$ and $T_s=I+sA$, the independent Haar coefficients have covariance $T_s\Sigma T_s^\top$. Writing $Y=T_s^{-1}Z_\nu$, differentiation of the Gaussian log density gives
$$
 D_\nu=-\mathrm{tr}(T_s^{-1}A)+Y^\top\Sigma^{-1}T_s^{-1}A Y.
$$
This has mean zero and a uniform exponential tail since $Y$ has law $N(0,\Sigma)$ and $T_s^{-1}$ is bounded. The proof, including the expectation comparison for the gap optimum $F$, now applies with constants depending on $\Sigma$.

## Concatenating chains without conditioning on a coarse optimum

Fix large $m$. Let $u=\lceil\log_2(Cm)\rceil$ with $C$ sufficiently large. Divide $2^{m+u+j}$ observations into $N$ blocks of length $M=2^{u+j}$. When $j$ is sufficiently large depending on $m$ and the increment law, with probability at least $p/2$ both of these events occur.

* The starting positions of the blocks admit a chain of length at least $R_m$ with all successive coordinate gaps greater than $m^2\sqrt M/4$.
* Within every block the displacement from its start is less than $m\sqrt M$ in sup norm.

Indeed, after scaling by $\sqrt M$ the path on $[0,N]$ converges in law to Brownian motion of covariance $\Sigma$. For the limit the first event has probability at least $p$ by the lemma and the second fails with probability $O_d(N\exp(-c_\Sigma m^2))$ by reflection. Both required conditions are open on continuous paths, so the claim follows from the functional CLT. For Gaussian increments these bounds hold directly for all $j$.

Within each block there are $2^u$ disjoint consecutive subblocks of length $2^j$, with independent local counts. With probability at least $1-N(1-c)^{2^u}\ge1-p/4$, every block contains a subblock with strict count at least $b_j^-/2$. This event is required on **all** blocks, so a union bound suffices even though the optimizing coarse chain depends on the whole path. On the intersection, concatenate the subblock chains in the selected blocks. The gap remaining between two consecutive blocks is positive in every coordinate since $m^2/4>2m$. Therefore
$$
 b_{m+u+j}^-\ge (p/8)R_m b_j^- .
$$
Iterating at fixed $m$ for all sufficiently large $j$ gives
$$
 \liminf_{j\to\infty}\frac{\log_2 b_j^-}j
 \ge \frac{\log_2 a_m-12\log_2 m-O_\Sigma(1)}{m+u}.
 \qquad(2)
$$
Sending $m$ to infinity and using (1) proves the expectation limits. The disjoint-interval argument in the exponent note proves almost sure convergence. Since the left side in (2) is now known to equal $\gamma\le1$, we obtain
$$
 \frac{2^{m\gamma}}{C(m+1)}\le a_m\le C_\Sigma m^{13}2^{m\gamma}.
 \qquad(3)
$$
For the Gaussian integer counts the lower bound follows up to a further factor $O_\Sigma(m^{12})$ from the strict gap lemma and the upper bound follows from inclusion in the Brownian cells.

## A polylogarithmic factor with exponential moments

Use [Zaitsev's strong approximation, Corollary 2](https://arxiv.org/pdf/math/0304373) (ICM 2002 survey, p. 110; the result is from Zaitsev, *ESAIM: Probability and Statistics* 2 (1998) 41–108, and gives an infinite coupling with Gaussian summands of covariance $\mathrm{cov}\,\xi$ and error $O(\log n)$ almost surely under a finite exponential moment in a neighbourhood of zero), applying an invertible linear change for the coupling and undoing it before any order comparisons. With probability tending to one the maximum error in sup norm between $S_j$ and the Gaussian walk $B(j)$ through $N$ is at most $m^{3/2}$, since it is almost surely $O(\log N)$. Thus the strict gap event still yields a strict walk chain with probability at least $p/2$ for large $m$. This gives $b_m^-\gg_\Sigma a_m/m^{12}$.

For the converse use the same coupling and the high-probability planar occupancy event in the gap lemma. Start from any maximizing weak chain of the walk. Greedily thin it so consecutive retained positions are at sup distance at least $m^5$, as in that lemma. The loss is at most a factor $C_\Sigma m^{12}$ since each discarded group lies within sup distance $m^5+m^{3/2}$ of its retained center in the first two Gaussian coordinates. Apply $T_{m^{-3}}$ to the retained walk positions to produce gaps at least $m^2$. The corresponding sheared Gaussian positions then have gaps at least $m^2/2$ for large $m$. Thus on this event
$$
 L_N^+\le C_\Sigma m^{12} F(T_{m^{-3}}B).
$$
The event intersects $\{L_N^+\ge b_m^+/2\}$ with probability at least $c/2$. Taking expectations and using the Haar comparison in the lemma gives
$$
 b_m^+\ll_\Sigma m^{12}\mathbb E F(T_{m^{-3}}B)
 \ll_\Sigma m^{12}\mathbb E F(B)\le C_\Sigma m^{12} a_m .
$$
This use of the positive-probability intersection requires no quantitative tail in the coupling. Combining with (3) proves the expectation estimate.

Finally Markov's inequality at $m^2 b_m^+$ gives the eventual almost sure upper bound on dyadic sizes. For the lower bound take $2^{\lceil\log_2 m\rceil}$ disjoint equal blocks within $N$ observations. Except with probability at most $(1-c)^m$, some local strict count reaches half the corresponding mean. The loss in the power term from reducing the length by a factor at most $2m$ is polynomial in $m$. Borel–Cantelli and monotonicity finish the proof for all sizes.

## A compact strictly increasing restriction attaining the dimension

In fact a single compact set of dimension $\gamma$ can be chosen on which **every** coordinate is strictly increasing. If $\gamma=0$, a singleton suffices. Otherwise put $m_i=m_0+\lceil\log_2(i+1)\rceil$ for $i\ge1$, with $m_0$ sufficiently large. At level $i$ use the coarse Brownian conditions above with $m=m_i$, and let $u_i=\lceil\log_2(Cm_i)\rceil$. Each parent interval is divided into $2^{m_i}$ equal blocks, each further divided into $2^{u_i}$ equal subintervals. Rescale time and space so that the blocks have unit length and the path has covariance $\Sigma$ per time unit. Require that their starts admit a chain as above with gaps greater than $m_i^2/4$, and that the path stays within $m_i$ of the start throughout each block. This has probability at least $p/2$. Consequently all paths in successive selected blocks are strictly ordered.

Demand a tree through a prescribed finite depth, placing one successful subinterval in each of
$$
 k_i=\lfloor R_{m_i}/2\rfloor
$$
nonconsecutive blocks of the coarse chain (take alternate members). By (3), $k_i\ge2$ for large $m_0$. The probability of success is at least $p/4$ at every level by backwards induction, starting with trivial success at the leaves. Indeed the descendant tests depend only on relative increments in the respective subintervals. The probability that some block lacks a successful subinterval is at most
$$
 2^{m_i}(1-p/4)^{2^{u_i}}\le p/4
$$
on increasing $C$ if necessary. No independence with the parent test is used. The events decrease with depth and finite branching gives an infinite tree with probability at least $p/4$.

Its compact limit set is strictly ordered by the first split of any two distinct times. Give equal mass to the children at every split. Level $j$ intervals have length $\ell_j=2^{-\sum_{i\le j}(m_i+u_i)}$ and mass $1/\prod_{i\le j}k_i$. Since $\log_2 k_i=\gamma m_i+O_\Sigma(\log m_i)$ and $m_{j+1}=o(\log(1/\ell_j))$, for each $\beta<\gamma$ this mass is $O_\beta(\ell_{j+1}^\beta)$. An interval of length between $\ell_{j+1}$ and $\ell_j$ meets at most three level $j$ intervals. The mass distribution principle gives dimension at least $\gamma$, and the weak upper bound gives equality. Independent attempts on countably many disjoint deterministic intervals give attainment almost surely.

There is also a quantitative separation on the constructed set. For two times $s<t$ first split at level $i$, every coordinate increases by at least $(m_i^2/4-2m_i)\sqrt{\ell_{i-1}/2^{m_i}}$ in the unit-interval construction, with $\ell_0=1$. Since $t-s\le\ell_{i-1}$, $2^{m_i}=O_{m_0}(i+1)$ and $i\ll 1+\log(1/(t-s))$, this is
$$
 \gg \sqrt{(t-s)/\log(e/(t-s))}.
$$
Rescaling to a successful smaller interval preserves this lower bound. Thus projection onto each individual Brownian coordinate maps this set to a subset of the line of Hausdorff dimension $2\gamma$, by the lower bound and Brownian Hölder continuity of every exponent below $1/2$.

## Cone orders and continuity

These conclusions, apart from the specific high-dimensional estimate, extend to order by a fixed closed convex pointed cone $K\subset\mathbb R^d$ with nonempty interior. Weak order means that the difference belongs to $K$, and strict order means it belongs to its interior. In the separation estimate replace the smallest coordinate increase by the Euclidean distance of the difference from $K^c$. In the projection conclusion use a linear functional strictly positive on $K\setminus\{0\}$. Here are the details of the changes.

There is a unit vector $v$ in the interior of both $K$ and its dual. Indeed the compact convex hull of $K\cap S^{d-1}$ excludes zero by pointedness. Its point $z$ of minimum norm satisfies $z\cdot x\ge\|z\|^2$ on the spherical section. Perturb $z$ slightly towards an interior point of $K$ and normalize. Consequently for $x\in K$ the map $T_s=I+s vv^\top$ satisfies
$$
 \mathrm{dist}(T_s x,K^c)\ge c_K s\|x\| .
$$
This follows by adding to $x$ a ball about $s(v\cdot x)v$ contained in $K$. Margins add under addition of increments by the same ball argument, so deletion preserves any fixed gap requirement.

The weak closed condition gives upper semicontinuity and the compact support comparison exactly as before. Thin using Euclidean distance $m^5$ and the same planar occupancy estimate. With $A=vv^\top$ the displayed score formula above still applies. Use gap threshold $c_Km^2/2$ after absorbing the rounding error, and halve it for the open CLT event. All block oscillation and coupling errors are $o(m^2)$ in Euclidean norm in the units of the respective arguments. These changes give (1)–(3), both walk estimates and the strictly ordered compact construction. For the projection statement, any fixed functional in the interior of the dual is bounded below on $K$ by a positive constant times the norm, which dominates the margin.

Finally $\gamma_K(\Sigma)$ is continuous on positive definite matrices. In fact on any compact subset there, all constants of the Gaussian argument can be taken uniform by upper and lower eigenvalue bounds. This includes (2) by using Gaussian walks, for which the block comparison holds at every scale. Join two covariances a distance $\delta$ apart in operator norm by a straight segment, whose eigenvalues retain the bounds. For the expected weak integer optimum $g_m$ the Haar argument gives
$$
 |\log g_m(\Sigma_1)-\log g_m(\Sigma_2)|\ll \delta m^2 .
$$
Indeed, for covariance $V$ and derivative $H$ along the segment, the score of one Gaussian coefficient $Z$ is
$(Z^\top V^{-1}HV^{-1}Z-\mathrm{tr}(V^{-1}H))/2$.
It has exponential tails at scale $\delta$ and the same deletion inequality holds for the weak optimum. The finite estimate for $g_m$ now bounds the difference of the exponents by $O(\delta m+(\log m)/m)$. Taking $m$ of order $\sqrt{\log(1/\delta)/\delta}$ gives a modulus $O(\sqrt{\delta\log(1/\delta)})$ as $\delta\downarrow0$.

## Arbitrarily slow losses on the compact set

In the construction above the logarithmic loss in the lower modulus can be made arbitrarily slow, with the same control on the upper modulus. For any fixed nondecreasing function $\psi:[1,\infty)\to[1,\infty)$ tending to infinity, almost surely there is a compact attainer $E$ such that for $s<t$ in $E$ and $h=t-s$,
$$
 c\sqrt h/\psi(1/h)\le\mathrm{dist}(B(t)-B(s),K^c)
 \le\|B(t)-B(s)\|\le C\sqrt h\,\psi(1/h).
$$
Choose $m_i\to\infty$ sufficiently slowly that $m_0\le m_i\le m_0+\sqrt i$ and $2^{m_i/2}\le\psi(2^{i-1})$ eventually. The mass argument still applies since $m_{j+1}=o(j)$. On each parent also impose an oscillation bound $C_0$ times the square root of the parent length. By Brownian scaling take $C_0$ large enough to reduce the success probability by at most $p/8$ and increase the subtrial constant to make failure of the descendant test at most $p/8$. Thus the induction still works. At the first split in a parent of length $L$, nonconsecutive blocks give $L/2^{m_i}\le h\le L\le 2^{1-i}$. The margin is at least a constant times $\sqrt{L/2^{m_i}}$ and the oscillation at most $C_0\sqrt L$, giving the two bounds after absorbing finitely many early levels into the constants. The final rescaling to a smaller successful interval only increases the allowable factor $\psi(1/h)$.

## Prior work and what is new

*Added by the verification campaign (2026-12); see the [review report](../../review/reports/r006.md).*

- **Source questions.** [Angel, Balka and Peres, Question 5.2](https://arxiv.org/abs/1407.2860) (v3, p. 17; Math. Proc. Cambridge Philos. Soc. 2017) asks for the order of magnitude of the coordinatewise weakly increasing LIS of the $d$-dimensional simple walk, records the greedy lower exponent $c_2=1/3$ (their §4), and asks for an upper exponent $C_d\to0$. [Balka and Peres, Question 1.10](https://arxiv.org/abs/1406.2789) (C. R. Math. 2014) and [Angel, Balka, Máthé and Peres, Question 1.8](https://arxiv.org/abs/1504.04789) (Trans. AMS 2018) ask for the supremal Hausdorff dimension of sets on which $d$-dimensional Brownian motion is coordinatewise nondecreasing; the latter proves $\ge1/3$ for $d=2$ (Theorem 1.7) and $\le1/2$ (Corollary 1.4; Hausdorff version Balka–Peres Theorem 1.2).
- **Ingredients that are not new.** Submultiplicativity/Fekete-type existence of an exponent, the stopping-time geometric tail, Paley–Zygmund, Donsker's theorem and Portmanteau, the mass distribution principle, Gaussian score (likelihood-derivative) identities after an orthogonal Haar transform, and the multidimensional KMT-type strong approximation of [Zaitsev, Corollary 2](https://arxiv.org/pdf/math/0304373) (from Zaitsev, ESAIM P&S 1998; Einmahl, J. Multivariate Anal. 1989, under smoothness conditions). The identity-covariance weak-order case of the Brownian characterization and the walk upper bound are in the project's own [exponent note](supporting/walks/exponent.md); the strict-gap Gaussian chain is the project's [gap lemma](supporting/walks/shear.md).
- **What this writeup adds.** For every nonsingular covariance and both strict and weak coordinatewise order: existence of the walk exponent almost surely and in mean with no moment assumption beyond the covariance, its identification with the attained maximal Hausdorff (and upper Minkowski) dimension of strictly or weakly increasing Brownian restrictions, the finite Gaussian characterization with error $O(\log m/m)$, the $O(\log\log n)$ refinement under exponential moments, and the cone-order, continuity and slow-loss extensions. With the [high-dimensional note](supporting/walks/high.md) this gives $\gamma(I_d)\sim1/d$, answering the $C_d\to0$ sub-question of Question 5.2. The fixed-dimensional values asked for in the source questions are not determined here.
- **Search result.** The campaign's search (arXiv, Zenodo, OpenAlex citers of the three source papers, MathOverflow, web; December 2026) found no earlier or parallel work stating the existence of the walk exponent or its identification with the Brownian dimension. This is a negative search result, not a priority claim.

## Reproducibility

No computation is used or bundled; the argument is purely analytic (computation role: none).

## Reviewed companion from the December campaign

Full cold-read PASS all-index elliptically stable walks with any pointed cone d≥2. Transient planar projection yields polylog occupancy and shear converts norm-separated to fixed margin; clock-weighted orthonormal Haar zero physical displacement at block endpoints, each level total deletion cost ≤optimal score, Gaussian derivative bound O(log² N) uniform over clocks. Integrate small shear, stable bridge density ratio lower bounds give block supermultiplication and exact deterministic exponent, finite upper estimate. Three-block loss bounds exponent below 1; positive gap growth above 0. Distinct from finite-covariance incumbent. See [elliptic-stable-walk-lis-all-index-cone-exponents](supporting/elliptic-stable-walk-lis-all-index-cone-exponents.md).

## Reviewed companion from the December campaign

Full cold-read PASS high-dimensional product stable independent-coordinate bounds a_d=(1−O(log d/d))/d, b_d=(1+O(d^-1/3))/d. Separated block compatibility probability 2^(-d+O(log d)); many-block pattern charges independent separated tests, small patterns cluster into runs and condition on histories, binomial bad-coordinate bound and independent gap displacements. Moment iteration provides upper bound; large separated child-pair trials with confinement give lower. Fixed-gap exponent existence via reviewed symmetric stable bridge companion coordinatewise; α≤1 polylog occupancy transfers to ordinary. See [independent-stable-coordinate-walks-lis-high-dimension](supporting/independent-stable-coordinate-walks-lis-high-dimension.md).

## Reviewed companion from the December campaign

Full cold-read PASS one-dimensional stable domain-of-attraction exponent (weak, strict, fixed margin) for no-centering functional limit. Span-group occupancy bootstrap charges long vertical groups via coarse time cells, yields B≤max(G,γ). Drift-corrected polylog skeleton and conditional uniform Poisson plateaux produce robust separated windows; J1 transfer and subblock independent success sandwich exponent. Stable ladder records give G≥ρ≥γ. Reviewed both dependencies: symmetric fixed-index bridge/occupancy and strict gain all indices by earlier giant ladder overshoot funding deep killed-path inserted chains, clipped reward amplification; positive jump proof extends to spectrally positive endpoint using only negative marginal. Therefore strict gain β>ρ when positive jumps, β=1/α spectrally negative, monotone extremes. Cell moments logarithmic envelope. See [one-dimensional-stable-domain-of-attraction-lis-exponent](supporting/one-dimensional-stable-domain-of-attraction-lis-exponent.md); [stable-walk-lis-fixed-index-exponent](supporting/stable-walk-lis-fixed-index-exponent.md); [symmetric-stable-lis-all-indices-strictly-above-record-exponent](supporting/symmetric-stable-lis-all-indices-strictly-above-record-exponent.md).
