# Stochastic coalescents: a sharp continuity criterion under linear smaller-mass domination

Research proof, 19 December 2026.

[Aldous, *Bernoulli* 5 (1999), §5.4, Open Problem 6](https://doi.org/10.2307/3318611) (Open Problem 13 in the [author preprint](https://www.stat.berkeley.edu/users/aldous/Papers/me78.pdf#page=43)) asks for the stochastic coalescent's Feller property on the mass-one simplex. The unrestricted conjecture is false, even for the [bounded Hölder kernels previously constructed in this project](aldous-stochastic-coalescent-holder-counterexample.md). [Evans–Pitman (1998), Theorem 2](https://www.numdam.org/item/AIHPB_1998__34_3_339_0.pdf#page=12) use a weighted mass condition for general Lipschitz kernels. [Fournier (2006), Theorem 2.4 and Corollary 2.5](https://link.springer.com/content/pdf/10.1007/s00440-005-0492-x.pdf#page=4) completely remove that mass condition in the Lipschitz case and prove the analogous result in the stronger \(d_\lambda=\sum|x_i^\lambda-y_i^\lambda|\) topology under an appropriate relative Lipschitz bound. These are genuine earlier results, not claimed here. The new comparison uses an amplitude envelope instead of any difference bound; it allows arbitrary continuity in the feasible interior and only \(\ell^1\) convergence of approximations even when their \(\lambda\)-moments diverge. We did not find this envelope criterion or the exact converse in the primary literature.

Let \(\mathcal S\) be the decreasing summable nonnegative sequences of total mass at most one with the \(\ell^1\) metric. The finite coalescent on such a list merges each unordered positive pair of masses \(x,y\) into \(x+y\) at rate \(K(x,y)\) and reranks. The feasible triangle is \(x,y\ge0,\ x+y\le1\); values at an empty coordinate do not produce a merger.

**Theorem.** Fix \(0<\lambda\le1\). Suppose a symmetric nonnegative measurable \(K\) on the feasible triangle satisfies
\[
 K(x,y)\ \le C\min(x,y)\max(x,y)^{\lambda-1}\qquad(x,y>0).
 \tag{1}
\]
The following are equivalent:
1. \(K\) is continuous on the positive part of the feasible triangle, with relative continuity also along \(x+y=1\).
2. The finite unit-mass chains admit a weakly Feller extension to all the unit-mass states with \(\sum_i x_i^\lambda<\infty\), in the \(\ell^1\) topology.

In the affirmative case the extension is unique, càdlàg and strong Markov. It is also defined for total mass at most one, conserves its initial mass, never increases its \(\lambda\)-moment, and satisfies the usual merger generator formula on bounded Lipschitz test functions in the martingale sense. For every finite-moment initial state, **every** sequence of finitely supported approximations converging in \(\ell^1\) converges in law on the whole Skorokhod path space; no uniform \(\lambda\)-moment bound is assumed for the approximating sequence. In particular \(\lambda=1\) gives the full mass-one simplex for all kernels dominated by \(C\min(x,y)\), and within that class actual continuity, not any prescribed modulus, is the exact criterion. "Feller" here means weak continuity of the time-\(t\) law, as in Aldous, not a local-compactness \(C_0\) convention.

## 1. Identical-head comparison without a kernel difference estimate

For a finite ranked state \(x=(x_i)\) and integer \(N\ge1\), let \(x^{[N]}=(x_1,\ldots,x_N,0,\ldots)\), without rescaling its total mass. Couple its process and the process from \(x\) as follows. Initially take the first \(N\) positive particles as matched clean particles (with separate matching labels for duplicates), and mark every particle outside that head as unpaired. At any time the clean clusters have one-to-one labels with exactly the same masses in both processes. Couple each clean–clean merger simultaneously at its common rate; its result is again clean and paired. Run all other merges in their respective processes. If an unpaired cluster merges with a clean cluster, mark the resulting cluster and the clean cluster's counterpart in the other process unpaired. That latter change is a marking only, not a merger. Each coordinate process has its correct finite rates.

Let \(B(t)\) be the sum of unpaired masses across both processes. It is nondecreasing. A merger of an unpaired mass \(b\) into a clean mass \(a\) increases it by \(2a\). By (1),
\(K(a,b)\le C b a^{\lambda-1}\) both when \(a\ge b\) (equality in the envelope) and when \(a<b\) (the ratio to that bound is \((a/b)^{2-\lambda}\le1\)). Thus, conditional on the current paired states, the instantaneous drift of \(B\) is bounded by
\[
 2C B(t)\sum_{\text{clean}}a^\lambda
       \le 2C B(t)\sum_{i\le N}x_i^\lambda .
\]
The last inequality holds because clean–clean merger never increases the sum of \(\lambda\)-powers, and loss of a clean cluster only decreases it. Merge choices involving no clean cluster do not change \(B\). Sorted matching has minimum \(\ell^1\) cost among matchings with zero padding; by matching the clean clusters first, the state distance is at most \(B(t)\). Gronwall therefore gives the finite-path estimate
\[
 \mathbb E\sup_{0\le t\le T}\|X^x_t-X^{x^{[N]}}_t\|_1
 \ \le\ \left(\sum_{i>N}x_i\right)
     \exp\left(2CT\sum_{i\le N}x_i^\lambda\right).                     \tag{2}
\]
In particular only the common head moment enters. The comparison also applies exactly to any two nested finite truncations by taking the larger truncation as \(x\).

## 2. Path law and Feller continuity in the unweighted topology

The envelope satisfies \(K(x,y)\le C\min(x,y)^\lambda\), so continuity at either empty coordinate is automatic upon setting \(K=0\) there. A finite list of length \(N\) may be represented by partitions of \(N\) labels, allowing zero-mass labels to remain inert. When initial mass vectors converge, every one of finitely many partition-state merger rates converges by continuity, both at boundary sums and at zero labels. Couple chains by shared merger clocks up to their first discrepancy: its probability by time \(T\) tends to zero since it is at most \(T\) times the maximal sum of rate differences over this finite collection of partitions. On matched partition paths the ranked mass distance is at most the initial \(\ell^1\) distance. Hence the finite-head path laws converge, even in a coupling with the uniform-on-\([0,T]\) distance tending to zero in expectation.

For any \(x\in\mathcal S\) of finite \(\lambda\)-moment, choose an increasing subsequence \(N_r\) with \(\sum_{i>N_r}x_i\le2^{-r}\). Glue the pairwise couplings (2) of consecutive truncations by regular conditional distributions on the standard Borel Skorokhod path space. The couplings need only share their common path marginal; no incompatible shared-clock assumption is used across three processes. For each integer \(T\), the sum of the expected uniform distances between consecutive paths is finite. Thus their almost-sure uniform-on-compacts limit exists, is càdlàg, has fixed total mass \(\|x\|_1\), and has \(\lambda\)-moment at most \(\sum x_i^\lambda\) by Fatou. The moment is in fact nonincreasing: for any finite \(J\), the ranked tail mass \(\sum_{i>J} X_i(t)\) is nonincreasing along the finite chains since merging increases every top-\(J\) mass sum; this passes to the uniform limit. Equal total masses and this majorization imply a nonincrease of the concave moment at all pairs of times with finite initial moment. One direct justification is the integral representation \(u^\lambda=\lambda(1-\lambda)\int_0^\infty \min(u,v)v^{\lambda-2}\,dv\) for \(0<\lambda<1\). The sum of \(\min(X_i(t),v)\) is \(\|x\|_1-\max_J[\sum_{i\le J}X_i(t)-Jv]\), hence nonincreasing pointwise in \(v\). The case \(\lambda=1\) is mass conservation.

For completeness the limiting law is independent of every truncation choice. On each finite horizon put a bounded complete \(J_1\) metric on the Skorokhod space, which is dominated by the uniform distance when the identity time change is used. Inequality (2) bounds the associated \(1\)-Wasserstein distance between the finite truncation laws, even when their total masses differ. Consequently the distance from the finite \(N\)-head path law to the limit is bounded by the right side of (2) with the full tail of \(x\), by letting the other truncation increase to infinity. The same holds for bounded \(J_1\) Wasserstein distances on \([0,T]\) for every \(T\). Furthermore, for any finite candidate approximants \(x^{(r)}\to x\) in \(\ell^1\), first compare each to its own \(N\)-head using (2). For fixed \(N\) the head moments and the tail masses converge to the corresponding quantities of \(x\), even if \(\sum_i(x_i^{(r)})^\lambda\to\infty\). The finite-head comparison just proved, followed by \(N\to\infty\), shows convergence to the same limit. These statements also hold for the joint law of any finite collection of deterministic time evaluations, using the very same bounds in the uniform path comparison and the uniform realization of the target truncations.

The same truncation–triangle argument gives continuity of the time-\(t\) transition law and path law at each \(x\) with finite moment, among all finite-moment initial states in \(\ell^1\). Indeed the distance from any of their \(N\)-head path laws is bounded using (2) and passage to the larger truncation limit, so for a convergent sequence one can again first take its limit at fixed \(N\). Convergence on the entire Skorokhod space follows from the finite-horizon statement. One may use the standard local \(J_1\) criterion at every deterministic continuity horizon of the limit; in fact every deterministic time is such a horizon almost surely. To see the latter, for a ranked state \(z\) and its single merger of indices \(i<j\), their \(\ell^1\) difference is at most \(2z_j\). Hence for finite truncations of the fixed initial state \(x\), the expected variation rate is at most
\[
 2C\sum_{i<j}z_j^2z_i^{\lambda-1}
 \le 2C\sum_{i<j} z_i^\lambda z_j\le 2C\sum_i x_i^\lambda .
 \tag{3}
\]
Variation over intervals is lower semicontinuous under uniform convergence; the same bound times interval length passes to the target, whose fixed-time jumps therefore have zero probability.

To verify the Markov property, write the conditional identity for each finite truncation with bounded continuous tests on the finite past and at a single later time, and use the just-proved finite-dimensional convergence. The transition operator applied to the later test is again bounded and continuous on the finite-moment state space. More explicitly, on the varying random states in this passage the bound (3) and \(\sum z_i^\lambda\le\sum x_i^\lambda\) hold, so their common range lies in a closed subspace of \(\ell^1\) where continuous bounded tests extend to \(\ell^1\); one can also use almost-sure uniform convergence in the gluing. A monotone-class argument gives the deterministic-time Markov property, hence the semigroup law. For the completed right-continuous natural filtration, first let deterministic times decrease from above in the Markov identity using càdlàg paths and Feller continuity. Then approximate a bounded stopping time from above by finite-valued stopping times and do the same, followed by bounded localization for general finite stopping times. This gives the strong Markov property. Weakly continuous transition laws on the dense finite states uniquely prescribe the extension.

For a bounded Lipschitz function \(f\) on \(\mathcal S\), the generator expression is
\[
 \mathcal L f(z)=\sum_{i<j}K(z_i,z_j)[f(c_{ij}z)-f(z)],
\]
where \(c_{ij}z\) merges and reranks. By (3) it is absolutely convergent and bounded on every finite-moment sublevel. The part with \(j>J\) is bounded by \(2C\operatorname{Lip}(f)(\sum_i z_i^\lambda)\sum_{j>J}z_j\); the remaining finite terms are continuous. Therefore \(\mathcal Lf\) is continuous on each fixed moment sublevel in \(\ell^1\). Transfer the finite-chain martingale identity through the original initial state's uniformly coupled truncations using this uniform bound, Fubini, and bounded continuous past tests. This proves the claimed martingale generator. No assertion of uniqueness for a separately specified martingale problem is needed.

## 3. Continuity of the kernel is necessary

Let \((a_r,b_r)\to(a,b)\) be any sequence in the positive feasible triangle. Pick a fixed integer \(H\) so large that if the leftover mass \(1-a_r-b_r\) (or \(1-a-b\)) is split into \(H\) equal fillers, each is less than \(\min(a,b)/10\), for all large \(r\). The fillers are omitted if their mass is zero; equivalently keep \(H\) persistent empty labels. The resulting finite unit-mass starting vectors converge in \(\ell^1\).

Pick a bounded continuous scalar cutoff \(F\) of the largest mass, equal to one in a small neighborhood of \(a+b\) and zero below a slightly lower threshold, chosen strictly between \(\max(a,b)+\min(a,b)/4\) and \(a+b\). Its starting value is zero for all sufficiently large \(r\) and at the limit. Among single mergers, the target pair \(a_r,b_r\) produces \(F=1\) and every other single merger produces \(F=0\), uniformly for large \(r\) and at the limit. This includes equal target masses, since there are still two target labels and no other mass can produce a near-target sum in one merger. All total rates are bounded by \(C\binom{H+2}{2}\), since \(K\le C\). A uniform Poisson domination of the number of mergers and the first-jump law give
\[
 \left| \mathbb E F(X^{(r)}_t)-t K(a_r,b_r)\right|\le C_H t^2
\]
for \(t\in(0,1]\), also for the limiting starting vector. A Feller extension would make the two expectations converge for every fixed \(t>0\). Divide by \(t\), take a limsup in \(r\), then let \(t\downarrow0\) to deduce \(K(a_r,b_r)\to K(a,b)\). This proves the converse, even at relative boundary points \(a+b=1\).