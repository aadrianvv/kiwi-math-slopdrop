# Logarithmic face-count variance and a joint CLT for genuinely planar Gaussian walks with drift

Research draft, 19 December 2026. A nonmonotone planar extension of the [graph-hull joint CLT](../s0740-steele-joint-hull-face-count-stable/steele-random-walk-hull-joint-face-count-central-limit.md).

**Theorem.** Let \(Z_i\) be iid Gaussian vectors in \(\mathbb R^2\) with nonsingular covariance and nonzero mean, and let \(P_n=\operatorname{conv}\{0,Z_1,Z_1+Z_2,\ldots,\sum_{i\le n}Z_i\}\). Apply a fixed invertible linear change of coordinates sending the increment law to \((1+\sigma U_i,V_i)\), \(\sigma>0\), with \(U_i,V_i\) independent standard normal variables. (Rotate onto the mean axis, remove vertical/horizontal covariance by a horizontal shear, and rescale.) Let \(\widehat F_n^+,\widehat F_n^-\) be the upper/lower edge numbers in these coordinates. Let \(F_n^+,F_n^-\) be the corresponding graph-hull counts using the same \(V_i\) and deterministic horizontal increments 1. Then
\[
 \sup_{n\ge2}\left\|\,(\widehat F_n^+,\widehat F_n^-)-(F_n^+,F_n^-)\,\right\|_{L^2}
 <\infty .
 \tag{1}
\]
Consequently the centered vector divided by \(\sqrt{\log n}\) has the same nondegenerate Gaussian limit \(N_2(0,\Gamma)\) as the graph hull, and its **actual** covariance matrix divided by \(\log n\) tends to \(\Gamma\). In particular, if \(E_n\) is the intrinsic number of edges of \(P_n\),
\[
 \frac{E_n-2H_n}{\sqrt{\log n}}\Rightarrow N(0,2+2g),
 \qquad
 \operatorname{Var} E_n=(2+2g+o(1))\log n>0
\]
asymptotically, with the universal Brownian block coefficient \(g=\Gamma_{12}\) specified in the graph-hull companion. In these coordinates the horizontal increments are negative with positive probability, so this is not a directed or randomly rescaled graph walk.

**Original scope and priority.** [Steele (2002), §11, printed pp. 246–247](https://repository.upenn.edu/oid_papers/40#page=12) separately asks for a face-count variance estimate for genuinely two-dimensional random walks under the assumptions of Baxter's expectation formula; this is in addition to his graph-hull CLT question. The result above supplies the sharp estimate and CLT for the fully two-dimensional Gaussian nonzero-drift subclass, not the zero-drift case or all Baxter laws. The expected count \(2H_n\) is classical (Baxter, as reviewed by Steele); the marked mean used here has the same deletion/cyclic proof, explained below. The related [Wade–Xu planar nonzero-drift CLT](https://arxiv.org/abs/1301.4059) concerns **perimeter length**, not the number of edges. Targeted searches did not locate the Gaussian drift count covariance or limit. The new mechanism is an \(L^2\)-bounded same-endpoint coupling of all logarithmic slope blocks.

## 1. A killed Gaussian walk bound

Let \(p_h\) denote the centered Gaussian density of variance \(h\) and \(g_h(x,y)\) the transition subdensity of its unit-time walk from \(x\ge0\), requiring all first \(h\) positions to be nonnegative and ending at \(y\ge0\). For all \(h\ge1\),
\[
 \Pr_x(\min_{1\le i\le h}S_i\ge0)
  \le \frac{C(1+x)\sqrt{\log(h+2)}}{\sqrt h},
 \qquad
 g_h(x,y)\le
   \frac{C(1+x)(1+y)\log(h+2)}{h^{3/2}} .
 \tag{2}
\]
To prove the first bound, realize the walk at integer times of Brownian motion. The deviations from linear interpolation on the \(h\) unit intervals are standard bridges, independent of the integer skeleton. With probability at least \(1-O(h^{-3})\) every downward deviation is \(\le C\sqrt{\log(h+2)}\), by the bridge reflection formula and a union bound. On this event a surviving walk forces Brownian motion to stay above the resulting lower barrier. Brownian reflection gives the first bound. For the second, split the killed kernel into three times of comparable length. Bound the middle transition by the unrestricted \(O(h^{-1/2})\) density, and integrate the first/last using the first bound and symmetry of the killed Gaussian kernel. Enlarge constants for \(h=1,2\).

Also
\[
 \Pr_0(\min_{1\le i\le h}S_i\ge0,\ S_h\le C_0\sqrt h)\ge c/\sqrt h .
 \tag{3}
\]
Force the first increment into \([1,2]\), then keep the continuous Brownian interpolation above zero and require its endpoint in \([\sqrt h,2\sqrt h]\). The reflected Brownian killed density \(p_{h-1}(y-x)-p_{h-1}(y+x)\) integrates there to \(\gtrsim h^{-1/2}\) uniformly in \(x\in[1,2]\); small \(h\) are covered by constants. By the Markov property, (2)–(3) show that the conditioned positive centered meander of length \(h\), at time \(1\le d\le h\), has density bounded by
\[
 C(1+x)^2(\log(h+2))^{3/2}
          \frac{\sqrt h}{d^{3/2}\sqrt{h-d+1}},\qquad x\ge0 .
 \tag{4}
\]
At \(d=h\), use no final survival test. One summation used below is
\(\sum_{d=1}^h \sqrt h/[d\sqrt{h-d+1}]\le C\log(h+2)\), by splitting at \(h/2\).

For a Gaussian bridge of length \(\ell\) conditioned to stay nonnegative at the internal integer times, the normalization in the killed bridge is
\(g_\ell(0,0)=p_\ell(0)/\ell\asymp\ell^{-3/2}\): all rotations of the zero-sum bridge increments are equidistributed, and exactly one starts at the minimum of partial sums indexed \(0,\ldots,\ell-1\). With the same reasoning the nonpositive bridge is obtained by rotating at the maximum. By (2), a one-time margin of the positive excursion at distance \(d\) from the closer endpoint has density
\[
  \le C(1+x)^2(\log(\ell+2))^2 d^{-3/2}.
 \tag{5}
\]
Moreover, if \(N_\ell(K)\) counts the sites of that excursion of height at most \(K\), then for every fixed positive integer \(p\),
\[
 E N_\ell(K)^p\le C_p (1+K)^{3p}(\log(\ell+2))^{p+1}.
 \tag{6}
\]
Indeed the \(r\)-point ordered density at distinct internal times with consecutive gaps \(d_0,\ldots,d_r\) is the product of killed kernels divided by \(g_\ell(0,0)\), with \(r\le p\); both endpoints are zero. On \([0,K]^r\), integration gives the factor at most \(C_r(1+K)^{3r}\); the kernel logarithms are at most \((\log(\ell+2))^{r+1}\). The largest gap is \(\ge \ell/(r+1)\), so its inverse \(3/2\)-power cancels the bridge denominator; the remaining gaps sum with weight \(d^{-3/2}\). Choosing the largest gap entails at most \(r+1\) cases, and once the other gaps are specified its size is fixed. Add the endpoints and convert factorial to ordinary moments.

## 2. Expected old/new face disagreement by time span

Write \(X_k=\sum_{i\le k}(1+\sigma U_i)\), \(Y_k=\sum_{i\le k}V_i\), and first consider only upper edges. A pair of indices \(i,i+\ell\) is a graph upper edge if its intermediate path lies below its chord and, after deleting the \(\ell\)-step bridge, the projected outer walk \(Y_k-sk\) is maximized at the deletion seam \(i\). Here \(s=y/\ell\) where \(y\) is the bridge's vertical increment. The same test for the planar upper edge uses projection \(Y_k-s'X_k\), with \(s'=y/x\) where \(x\) is its horizontal increment. Conditional on the displacement \((x,y)\), the bridge fluctuations are independent of the outer increment list. The seam criterion is exact because each projected bridge displacement is zero and both policies put the outside vertices on the nonpositive side of the supporting line with vertical normal component \(+1\). It applies regardless of the sign of \(x\); vertical edges have probability zero. Conditional coincidences of distinct maxima are null.

For fixed displacement \((x,y)\), subtract each bridge's linear interpolation in its two coordinates. The two residuals are independent centered Gaussian walk bridges; the reference inside test uses the vertical bridge and the true inside test its linear combination with \(-s'\) times the centered horizontal bridge. Their two cyclic maximizing indices are \(J,J'\). Both tests at once hold for exactly one cyclic start if \(J=J'\), and for none otherwise; by cyclic invariance the probability of both on the presented bridge is \(\Pr(J=J'\mid x,y)/\ell\). Each separate test has probability \(1/\ell\). For the outside length \(N=n-\ell\), write \(K,K'\) for the maximizing indices of the two projected outer walks. For each candidate \(i\) the conditioned outer list after deletion has the same iid law. Thus summing the pair-face probabilities over \(0\le i\le n-\ell\) sums \(\Pr(K=i,K'=i\mid x,y)\) for common faces, and \(\Pr(K=i\mid x,y)\) or \(\Pr(K'=i\mid x,y)\) for a single model. In particular, the expected graph, respectively planar, number of \(\ell\)-span upper edges with slopes in a deterministic set \(D\) is
\[
 \ell^{-1}\Pr(y/\ell\in D),\qquad
 \ell^{-1}\Pr(y/x\in D).
 \tag{7}
\]
The expected number of lost graph edges of span \(\ell\) is
\[
 \frac1\ell E\!\left[1-\Pr(J=J'\mid x,y)\Pr(K=K'\mid x,y)\right].
 \tag{8}
\]
The same expected number describes gained planar edges at that span, by subtracting the common count from each of the equal unrestricted means \(1/\ell\). This product is conditional bridge/outer independence, not independence of the two rankings of one path.

We prove the numerator in (8) is \(O(\ell^{-c})\) uniformly in \(n\ge\ell\). Fix \(\delta=1/100\). Discard the displacement event where
\[
 |x/\ell-1|>\ell^{-1/2+\delta}
       \quad\text{or}\quad
 |s|\notin[\ell^{-1/2-\delta},\ell^{-1/2+\delta}].
 \tag{9}
\]
Its probability is \(O(\ell^{-\delta})\) by the independent Gaussian totals (the lower vertical cutoff uses bounded density). For sufficiently large \(\ell\) on the good event, \(|s'|\le2|s|\), \(s,s'\) have the same sign, and \(|s-s'|\le2|s|\ell^{-1/2+\delta}\).

**Inside.** Rotate the vertical centered bridge so its maximizing index is zero. Its negative is the conditioned nonnegative excursion from §1, by the unique cyclic representative and cyclic invariance. The horizontal bridge after that same random rotation still has its original Gaussian bridge law, independently of the rotated vertical path: conditional on the latter's original path the rotation is deterministic and preserves the horizontal law. To change the maximizing index, the excursion margin at some internal distance \(d\) from the closer endpoint must be at most
\(|s'|\sigma |G_d|\) in law for the test at that point, where \(G_d\) has centered normal law with variance \(\le d\), independent of the margin. Apply (5), integrate up to the random threshold and union over the points. With \(a=|s'|\sigma\le C\ell^{-1/2+\delta}\), the expectation of \(a|G_d|(1+a|G_d|)^2\) is at most \(C\ell^{-1/2+3\delta}\sqrt d\). The sum of \(d^{-1}\) and the displayed logarithms give a polynomially small error.

**Outside.** After reversing time and subtracting the endpoint of both projected paths if needed, their drifts are \(-|s|,-|s'|\). Their difference is a centered horizontal Gaussian noise of step standard deviation \(\sigma|s'|\), plus a deterministic drift of magnitude \(|s-s'|\); the horizontal noise is independent of the reference projection (which uses only the vertical noise and deterministic time). Fix \(\epsilon=10^{-6}\) and crop each projected outer path at horizon
\[
 H=\min\{N,\lfloor\epsilon |s|^{-2}\log\ell\rfloor\}.
\]
The two maxima agree with those of the cropped paths except on an event of probability \(O(\ell^{-c_1})\) for some \(c_1>0\). Indeed if \(H<N\), a Gaussian walk of negative drift comparable to \(-|s|\) and bounded step variance has probability at most \(e^{-c s^2 H}\) of ever being nonnegative after time \(H\), by the exponential supermartingale and Ville's inequality after \(H\); time 0 is available. If \(H=N\), there is no crop error.

Condition on the maximizing index of the reference cropped path. Read both margin processes away from this index. The two uses of reference increments are disjoint, and the index event is exactly that each margin process stays nonnegative; hence they are independent Gaussian meanders with drift \(+|s|\) and \(-|s|\) and their respective horizons \(h\le H\). Zero-length sides need no estimate. The horizontal noise is still independent of these conditioned reference paths, and its difference at distance \(d\) from the reference maximum has centered normal law of variance \(d\) before the factor \(\sigma s'\), for every fixed conditioned index. A change of maximum requires at least one margin to be below the threshold
\[
 x_d=\sigma |s'|\,|G_d|+|s-s'|d
 \tag{10}
\]
at some such distance. No independence of thresholds at different distances is required.

We give the drift comparison at a whole-meander event, so no small conditional probabilities are discarded by a union over horizons. A drift \(r=\pm |s|\) of length \(h\ge1\) has tilt \(e^{rW_h-r^2h/2}\) relative to a centered walk \(W\). The drifted survival probability is at least
\(c h^{-1/2}\exp[-C_0|r|\sqrt h-r^2h/2]\) by (3). On surviving paths with \(W_h\le4\sqrt{h\log\ell}\), the Radon–Nikodym derivative of the conditioned drifted law relative to the conditioned centered law is at most
\[
 \frac{\Pr_0(\mathrm{survival})}{\Pr_r(\mathrm{survival})}
       e^{|r|4\sqrt{h\log\ell}-r^2h/2}
 \le C\sqrt{\log(h+2)}\ \ell^{\,4\sqrt\epsilon+o(1)}
\]
by (2), \(|r|^2h\le\epsilon\log\ell\) and (3). The conditional probability of an endpoint above \(4\sqrt{h\log\ell}\) is \(O(\ell^{-5})\): the unconditioned \(N(rh,h)\) Gaussian tail is at most \(\ell^{-(4-\sqrt\epsilon)^2/2}\), and the survival lower bound above is at least \(\ell^{-1}\) eventually, since \(h\le\epsilon\ell^{1+2\delta}\log\ell\). These estimates are uniform over the allowed \(s,h\), and include independent horizontal noises in the product law.

Under the centered conditioned law, use (4) and independence of each threshold from its marginal excursion height. By (9), \(h\le\epsilon |s|^{-2}\log\ell\), and (10),
\[
 E[x_d(1+x_d)^2]\le C \ell^{-1/2+5\delta}
                           (\log\ell)^{C}\sqrt d .
\]
For example \(x_d/\sqrt d\) is bounded in law by \(C\ell^{-1/2+\delta}\sqrt{\log\ell}(1+|G|)\) for \(G\) standard normal, while \(\sqrt d\le C\ell^{1/2+\delta}\sqrt{\log\ell}\); expand the three moments. Integrate (4) to that threshold and sum over \(d\), using the sum following (4). The result is \(O(\ell^{-1/2+5\delta}(\log\ell)^C)\); the tilt comparison still leaves a strictly negative exponent. Combine the two sides, late crop and (9). Thus (8) and the equal means show that the expected lost and gained counts each satisfy the uniform bound
\[
                 \mathbb E(\text{lost or gained upper edges of span }\ell)
                      \le C\ell^{-1-c}.
 \tag{11}
\]

## 3. Uniform planar band moments and summable \(L^2\) comparison

Let \(0<a\le1\), \(T=a^{-2}\), and consider an upper slope band \([a/e,a]\). For the graph and planar counts in this band, first prove that, at any fixed horizon \(n\), their \(L^4\) norms are bounded by \(C(1+\log(T+2))^C\), uniformly in \(n\). (The graph moments in fact have a uniform constant by the marked cycle bound.) For the planar walk, every supporting vertex beyond any time \(u\) is ruled out if \(X_k>0\) and \(Y_k-(a/e)X_k<0\) for all \(k>u\), since time 0 beats all those points for every slope in the band. If \(R\) is the last index violating either inequality (take at least zero), then
\(\Pr(R>u)\le C e^{-c u/T}\) for \(u\ge T\): the two tests are Gaussian negative-drift late bounds as used in §2, with drift 1 or \(a/e\). Hence for \(m=\lceil T(\log(T+2))^2\rceil\) the \(L^4\) contribution from \(R>m\) is uniformly bounded (use the crude count bound \(R+1\) there and its tail). On \(R\le m\) we may crop at \(n\wedge m\), and except on an event of probability \(Ce^{-c\log^2(T+2)}\) the horizontal displacement error \(\sup_{k\le m}|X_k-k|\) is \(\le C\sqrt m\log(T+2)\), by the Gaussian maximal tail. On its complement use the crude count bound \(m+1\), also with bounded fourth contribution.

On the remaining event, in the crop, the two support functions differ at slope \(s\in[a/e,a]\) by at most \(a \sup_{k\le m}|X_k-k|\). Therefore each **planar** contact time in the band has its vertical height within \(K=2a C\sqrt m\log(T+2)=O((\log(T+2))^2)\) of the upper graph majorant at that time: use the graph support at the same slope as an upper bound on the graph majorant. The number of planar band kinks is at most the number of these graph-near-chord indices. The entire graph majorant in the crop consists of cycle-model faces; conditional on cycle lengths and vertical block totals, the Gaussian bridge residuals are independent and are cyclically rotated at their maxima. Their sorting into face order uses only slopes, so conditional on those data (6) bounds the fourth norm of the near-chord count on each face by a polynomial in \(1+K\) and \(\log(m+2)\), uniformly in length. Sum by conditional Minkowski and then use the \(O(\log(m+2))\) fourth norm of the graph total face count (uniform permutation cycles). This proves the claimed polylogarithmic fourth-moment bound for planar slopes.

Next the **expected absolute band-count difference** is \(O(T^{-c_2})\) for some \(c_2>0\) as \(T\to\infty\), uniformly in \(n\). Split spans at \(T^{1/2}\). For smaller spans, the expected number of graph or planar edges in the band is at most \(C T^{-1/4}\) by (7): the independent Gaussian \(y\) of variance \(\ell\) gives \(\Pr(y/x\in[a/e,a])\le Ca E|x|/\sqrt\ell\le C a\sqrt\ell\), and the same bound for \(y/\ell\). For the larger spans, missed and extra edges in any band have expected total \(O(T^{-c/2})\) by (11) summed over spans. If an edge survives in both graphs, we also need to count slope-band migrations. At large spans the displacement event \(|x/\ell-1|>\tfrac12\ell^{-1/4}\) contributes at most \(\sum_{\ell\ge T^{1/2}}C\ell^{-1}e^{-c\sqrt\ell}\) by the marked mean for graph edges (the same deletion identity holds with any mark on both totals). Otherwise the two slopes can fall on different sides of a band endpoint only if the graph slope lies within its relative \(C\ell^{-1/4}\)-neighborhood. The probability of that for the normal \(y/\ell\) is bounded by \(Ca\sqrt\ell\,\ell^{-1/4} e^{-c a^2\ell}\) at both endpoints. After dividing by \(\ell\) and summing, this is \(O(a^{1/2})\). These bounds prove the expected difference estimate. Thus the probability that the integer counts differ is \(O(T^{-c_2})\), and Hölder with the two fourth-moment bounds gives an \(L^2\) difference at most
\(C(1+\log(T+2))^C T^{-c_2/4}\). It is summable over \(a=e^{-j}\), \(j\ge0\).

Slopes \(\ge1\) in the upper boundary have uniformly bounded \(L^2\) counts for both models, by the same late support test at slope 1, now with exponential tail in ordinary time. Negative upper slopes are handled by reflecting the horizontal coordinate and reversing the sequence from its terminal point, using \((X_n-X_{n-k},Y_{n-k}-Y_n)\) for the planar graph and the same transform for the time graph. This retains iid increment laws \((1+\sigma U,-V)\), and transforms negative upper slopes into positive upper slopes. For the lower counts use \(-Y\) from the beginning. All deterministic band-endpoint ties have probability zero. Sum the \(L^2\) estimates by Minkowski to get (1). Finally (7) over all spans gives \(E\widehat F_n^\pm=H_n\) exactly. The graph-hull companion's joint CLT and actual covariance limit, together with (1), now yield both asserted limits for the genuinely planar walk.
