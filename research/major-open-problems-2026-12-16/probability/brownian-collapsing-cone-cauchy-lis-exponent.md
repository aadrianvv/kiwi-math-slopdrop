# The collapsing-cone Brownian LIS exponent is half the Cauchy exponent in codimension one

Let \(B\) be standard Brownian motion in \(\mathbb R^d\), \(d\ge2\). For a closed convex cone \(C\) let \(A_m(B;C)\) be the largest number of distinct closed dyadic cells of size \(2^{-m}\) in \([0,1]\) from which one can choose one time each, in order, with all successive increments in \(C\). Equality is allowed, and neighboring closed cells may use their common time. Write \(\Gamma(C)=\lim_m m^{-1}\log_2\mathbb E A_m(B;C)\). As in the fixed-covariance theorem, this is almost surely the maximal Hausdorff dimension (and the maximal upper box dimension) of a time set on which all forward increments belong to \(C\).

**Theorem.** Suppose \(C\) is pointed and has proper linear span \(V\). If \(\operatorname{codim}V=1\), let \(\beta(C;V)\) be the weak cone-LIS exponent of the isotropic Cauchy walk in \(V\), with cone \(C\) of full relative dimension. Then
\[
  \Gamma(C)=
  \begin{cases}
     \frac12\beta(C;V),&\operatorname{codim}V=1,\\
     0,&\operatorname{codim}V\ge2.
  \end{cases}                                                            \tag{1}
\]
If closed convex cones \(C_j\) decrease to \(C\), then \(\Gamma(C_j)\downarrow\Gamma(C)\), with no interior required at the limit.

In particular, for centered planar walks with positive definite covariance let \(\gamma(\rho)\) be the common fixed-covariance exponent for correlation \(-1<\rho<1\). If \(\beta_{\rm Cau}\) is the usual real symmetric Cauchy LIS exponent, then
\[
         \lim_{\rho\downarrow-1}\gamma(\rho)=\frac12\beta_{\rm Cau}
                \ \in\left(\frac14,\frac12\right).                         \tag{2}
\]
The right side is exactly the maximum dimension of a time set on which one independent Brownian coordinate is constant and the other is nondecreasing. All transverse levels are allowed, including levels selected from the entire Brownian path. No numerical evaluation of \(\beta_{\rm Cau}\) or rate in \(\rho\) is asserted.

**Positioning and inputs.** [Balka–Peres, Q1.10](https://arxiv.org/abs/1406.2789), [Angel–Balka–Máthé–Peres, Q1.8](https://arxiv.org/abs/1504.04789), and [Angel–Balka–Peres, Q5.2](https://arxiv.org/abs/1407.2860) ask about Brownian increasing restrictions and corresponding walk exponents. [Main P5d](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/monotone-subsequences-of-walks/p5d-fixed-covariance.md) proves the common strict and weak walk exponent for each positive definite covariance and identifies it with the Brownian dimension. It leaves the collapse in (2) unevaluated. We use the existing Kiwi [real stable domain-of-attraction theorem](one-dimensional-stable-domain-of-attraction-lis-exponent.md) and [multivariate elliptic stable theorem](elliptic-stable-cone-lis-domain-of-attraction.md); the former includes \(1/2<\beta_{\rm Cau}<1\) by the [strict-gain companion](symmetric-stable-lis-all-indices-strictly-above-record-exponent.md). The Cauchy trace of Brownian motion under inverse local time is classical (e.g. [Colantoni–D'Ovidio–Pagnini, §7](https://doi.org/10.1007/s10955-025-03527-5)). The step here is to control the maximal chain on physical-time cells, uniformly over levels, not merely to identify a local-time trace process at a fixed level. We give an elementary spaced-return construction instead of relying on local-time parametrization.

## 1. An absolute finite-resolution upper envelope

For either Brownian motion or an isotropic Cauchy Lévy process on \([0,1]\), use \(a_m=\mathbb E A_m(C)\). In the càdlàg case use the compact closure of each open cell's range, not values imported across its endpoints. There are almost surely no jumps at deterministic dyadic endpoints, simultaneously at all levels. Closedness of \(C\) gives actual witnesses by compactness, and measurability by testing finite cell patterns at countably many dense times with tolerances decreasing to zero.

For every such count \(Z\), and also for discrete walk scores, put \(q=\lceil2\mathbb E Z\rceil\). Scan the cells (or indices), stopping at the first prefix count \(q\). Adding a cell raises the count by at most one. The stopping event has probability at most \(1/2\), and the residual score conditionally is dominated in law by a fresh copy of the full score, since all its comparisons use only increments after the stopping boundary. The prefix/suffix sum bounds the full count, so
\[
      \Pr(Z\ge jq)\le 2^{-j} \quad (j\ge1).
\]
In particular \(\|Z\|_2\le c_1\mathbb E Z\), and the maximum of \(2^k\) copies, even if dependent, has second moment norm bounded by \(c_2(k+1)\mathbb E Z\). A fine-grid chain is in at most \(A_k(C)\) coarse cells (assign each fine cell to its unique parent); its count per coarse cell is bounded by the local fine-grid score, distributed as \(A_m(C)\) by scaling. Cauchy–Schwarz thus gives \(a_{k+m}\le c_0(k+1)a_k a_m\) with an **absolute** \(c_0\ge1\). Iterating at fixed \(k\) and then taking the liminf in \(k\) yields
\[
       \lim_m\frac{\log_2 a_m}{m}
            =\inf_{k\ge1}\frac{\log_2[c_0(k+1)a_k]}{k}.                    \tag{3}
\]
The lower, compact attainment part of [the main cell-count argument](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/monotone-subsequences-of-walks/supporting/walks/exponent.md#a-compact-restriction-attaining-the-exponent) uses only that the comparisons give a transitive closed order, independent increments, scaling and continuity of the Brownian path. It applies also to a ray and to the zero cone; no strict ambient-interior assertion is imported there.

For \(C_j\downarrow C\), at fixed resolution a repeated optimal cell pattern has a convergent subsequence of witness vectors in its finite product of compact ranges. The comparisons then hold in every \(C_j\), hence in \(C\). Thus \(A_k(C_j)\downarrow A_k(C)\) and the bounded means decrease to the correct mean. In (3) the two infima commute, so the limiting exponent decreases to the exponent of \(C\). This works both for Brownian motion and for Cauchy cell scores. For Cauchy cell scores with full-dimensional pointed cones the latter exponent is \(\beta\): this is (1) of the cited multivariate stable theorem and, in dimension one, the stable cell-count identification in the real theorem. The only decreasing cone comparison needed in dimension one below is actually a constant half-line.

## 2. Spaced returns and Cauchy attraction

For codimension one write \(B=(X,Y)\) with \(X\) standard Brownian in \(V\) and \(Y\) independent standard real Brownian. For a fixed real \(y\) and \(\delta>0\), on a Brownian path continued to \([0,\infty)\), define
\[
 T_0=\inf\{t\ge0:Y_t=y\},\qquad
 T_{j+1}=\inf\{t\ge T_j+\delta:Y_t=y\}.
\]
All these stopping times are finite almost surely by real Brownian recurrence. Every hit of \(y\) is within time \(<\delta\) after its last stamp: otherwise it would already give the next stamp, including in the case of equality. Strong Markov for the vector Brownian motion gives iid subsequent pairs of waits and horizontal increments. Brownian scaling gives wait law \(\delta W\) with \(W=1+\tau_0(G)\), where \(G\) is standard normal and \(\tau_0(G)\) is a fresh Brownian hitting time of zero from \(G\). Using the usual hitting transform (or the exponential martingale stopped at zero),
\[
 \mathbb E e^{-sW}=e^{-s}\mathbb E e^{-|G|\sqrt{2s}}.                       \tag{4}
\]
In a fresh block after a stamp the horizontal Brownian increments are independent of the vertical wait path. Hence the normalized horizontal increments \((X_{T_{j+1}}-X_{T_j})/\sqrt{\delta}\) have law \(J\) with
\[
    \widehat J(\xi)=e^{-\|\xi\|^2/2}\mathbb E e^{-|G|\|\xi\|}
       =1-\sqrt{2/\pi}\,\|\xi\|+o(\|\xi\|).
\]
Thus sums of \(M\) iid \(J\)'s divided by \(M\) converge without centering to a positive multiple of isotropic Cauchy in \(V\). The stable attraction results give expected weak \(K\)-score \(M^{\beta(K;V)+o(1)}\) for any closed pointed \(K\subset V\) with nonempty relative interior. By §1 and Paley–Zygmund this score exceeds half its mean with an absolute positive probability \(p_0\).

For the lower bound in (1), use \(y=0,\delta=1\) on \([0,n]\), \(n=2^m\) (rescale Brownian motion to get the previous cell-count law). Then \(T_0=0\). For \(M\) waits, (4) and \(1-e^{-x}\le x\) give
\[
 \Pr(T_M\ge n)\le
 \frac{1-(\mathbb E e^{-W/n})^M}{1-e^{-1}}
 \le c_3 M/\sqrt n .
\]
Choose \(M=\lfloor c_4\sqrt n\rfloor\) with \(c_4>0\) small so that this is at most \(p_0/2\). The event that the first \(M+1\) stamps give at least half the expected score and that all are before \(n\) has probability at least \(p_0/2\); no independence between these events is needed. Because all waits are at least 1, the floor indices of the stamps are distinct unit cells. Thus \(\liminf_m m^{-1}\log_2 a_m(C)\ge\beta(C;V)/2\).

## 3. Uniform planar occupancy and separation of distant extrema

Work on \([0,1]\) with \(n=2^m,\delta=1/n\), and \(H=A\sqrt{\log n/n}\) for a sufficiently large constant \(A\). With failure probability \(O(n^{-4})\), the norm oscillation of \(B\) within each closed cell is at most \(H\) and \(\sup_{[0,1]}\|B\|\le n\), by the reflection principle and a union bound.

For any **fixed** two-dimensional projection and constant \(R\), simultaneously every axis-aligned square of side \(RH\) in its plane meets the projected path in at most \(c_R(\log n)^3\) time cells, with failure probability \(O(n^{-4})\). Indeed, on the oscillation event a visited square is detected by the cell's left endpoint in its \(H\)-enlargement. Every such enlargement in the relevant range is covered by a constant number of mesh-\(H\) grid squares, and there are only polynomially many candidates. For each fixed grid square, the expected number of left endpoints it contains, from any initial position and over at most \(n\) steps, is bounded by
\[
        1+\sum_{j=1}^{n}\min(1,c H^2 n/j)=O((\log n)^2),
\]
using the planar Gaussian density at time \(j/n\). Stop the sampled walk each time another batch of twice this bound has been counted; the Markov property and Markov's inequality give a geometric tail in the number of batches. A sufficiently large constant times \(\log n\) batches allows the union bound. There is no union bound over random levels here: all squares, not just fixed ones, are covered by the same polynomial grid.

For codimension at least two take a fixed two-plane in \(V^\perp\). Every chain projects to a single point there, possibly chosen from the path. The preceding simultaneous bound covers that point as well. Hence \(a_m(C)=O((\log n)^3)\) by \(A_m\le n\) on the failure event, which proves the second line of (1).

In codimension one we also use the vertical quantization mesh \(b=n^{-6}\). Outside an event of probability \(O(n^{-7/2})\), extrema (minimum or maximum) of \(Y\) in any two cells whose indices differ by at least two differ by more than \(2b\). For cells \(i<j\), condition on the past through the end of cell \(i\) and the within-cell increments of \(Y\) in cell \(j\) relative to its start. The difference of any specified extrema is then a constant plus an independent centered normal of variance \((j-i-1)/n\ge1/n\). Its density is \(O(\sqrt n)\); sum \(O(b\sqrt n)\) over the four choices and \(O(n^2)\) pairs.

## 4. Upper bound on every hyperplane level at once

Fix codimension one. Choose a unit linear functional \(\ell\) on \(V\) strictly positive on \(C\setminus\{0\}\). It exists by separating the origin from the compact convex hull of \(C\cap S(V)\); a positive convex combination of nonzero cone directions equal to zero would contradict pointedness. For \(\varepsilon>0\) set
\[
         C_\varepsilon=\{z\in V:\operatorname{dist}(z,C)\le
                                                 \varepsilon\ell(z)\}.
\]
These are closed convex cones of nonempty relative interior, pointed (both \(z,-z\) in \(C_\varepsilon\) force \(\ell(z)=0\) and \(z,-z\in C\)). As \(\varepsilon\downarrow0\) they decrease to \(C\). By (3), \(\beta(C_\varepsilon;V)\downarrow\beta(C;V)\). Fix \(\varepsilon>0\) for now, and choose a constant \(R>6+6/\varepsilon\).

On the good events of §3, consider an arbitrary maximizing chain for \(C\); its vertical coordinate has one common value \(y\). Greedily thin it by keeping the first point and then the first subsequent point with an increase of \(\ell(X)\) at least \(RH\) from the last kept one, until there is no such point. Between kept points, the discarded ones lie at the same vertical level and within an interval of length \(RH\) in \(\ell(X)\), since \(\ell\) is nondecreasing on the chain. For the projection onto \((\ell(X),Y)\) the occupancy bound costs at most \(O_\varepsilon((\log n)^3)\) per retained point. Retain every third point of this thinned chain, so cell indices differ by at least three. Increments still belong to \(C\), and their \(\ell\)-sizes are still at least \(RH\) by transitivity and monotonicity.

Round \(y\) to its nearest \(b\)-grid level \(y'\) in \([-n-1,n+1]\). If \(y'\) is outside the vertical range of a retained cell, one cell extremum must lie within \(b\) of \(y\). By §3 there is at most one such retained cell. Delete it and repick a hit of \(y'\) in every remaining cell by continuity. The new times retain their order and are at least \(2\delta\) apart. Replace each hit by its latest stamp for level \(y'\), with \(\delta=1/n\) in §2. These stamps are distinct and in the same order, because hits using a common stamp have separation \(<\delta\). They are all before or at time \(1\), even from the first or the last hit cell. Within-cell repicking moves a horizontal position by at most \(H\); replacement by a stamp moves it by at most \(2H\) because the times are at most \(\delta\) apart. Thus a successive original increment \(u\in C\) changes to \(z\) with
\[
   \|z-u\|\le6H,\qquad
   \ell(z)\ge (R-6)H,\qquad
   \operatorname{dist}(z,C)\le6H\le\varepsilon \ell(z).
\]
This is a \(C_\varepsilon\)-chain of stamp positions. Up to the loss of one cell its original count is at most a constant times \((\log n)^3\) times the stamp count bound.

There are \(O(n^7)\) possible grid levels. For each fixed one, all stamps up to 1 occur in its first \(K+1\) stamps except with probability at most
\[
       \Pr(T_K\le1)\le e(\mathbb E e^{-W/n})^K
                    \le e\exp(-c_5K/\sqrt n).
\]
We used \(e^{-T_0}\le1\) and (4); for the final estimate use \(1-\mathbb E e^{-a|G|}\ge c a\) for \(0<a\le1\). Taking \(K=\lceil c_6\sqrt n\log n\rceil\) with sufficiently large \(c_6\) gives failure \(O(n^{-4})\) after the level union bound. Irrespective of \(T_0\) and of how many stamps precede 1, the full first \(K+1\) stamp score has the law of the deterministic-length \(J\)-walk score in \(C_\varepsilon\). The exponential score tail in §1, with another sufficiently large constant times \(\log n\), bounds **all** these scores by \(O(\log n)\) times their common mean outside probability \(O(n^{-4})\). No independence between different levels, or between the level stamp counts and their horizontal scores, is used.

The mean for that deterministic walk is \(K^{\beta(C_\varepsilon;V)+o(1)}\) by §2. Since \(A_m\le n\) on all exceptional events, the preceding comparison gives \(a_m(C)\le n^{\beta(C_\varepsilon;V)/2+o(1)}\) for every fixed \(\varepsilon>0\). Only now let \(\varepsilon\downarrow0\), using (3). This proves the matching upper bound and (1).

## 5. Planar covariance

Whitening sends coordinatewise order of Brownian motion with positive definite \(2\times2\) covariance \(\Sigma\) to the order of standard Brownian motion in the cone \(\Sigma^{-1/2}\mathbb R_+^2\). Its two generating rays have angle \(\theta\) with
\[
       \cos\theta
       =(\Sigma^{-1})_{12}/\sqrt{(\Sigma^{-1})_{11}(\Sigma^{-1})_{22}}
       =-\rho.
\]
By rotation invariance we may center the cone about one fixed ray. As \(\rho\downarrow-1\), these cones decrease to that ray, so §§1 and 4 give (2), and main P5d gives the identical limit for the nonsingular walk exponents. This is a one-sided limit of nonsingular covariance exponents. It is not the weak Brownian coordinate-order exponent at rank one with perfect negative correlation, where both coordinates being ordered requires them both to stay constant on the restriction.
