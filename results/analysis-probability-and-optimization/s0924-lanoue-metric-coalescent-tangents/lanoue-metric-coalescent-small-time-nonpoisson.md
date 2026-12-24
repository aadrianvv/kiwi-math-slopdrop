# The small-time metric-coalescent tangent is not Poisson

[Lanoue, *The Metric Coalescent*, arXiv:1406.1131 (2014), Open Problem 4, printed p. 58](https://arxiv.org/pdf/1406.1131#page=58) asks whether, in a shrinking window about \(s_0\in[0,1]^2\), the metric coalescent from an absolutely continuous measure has a translation-invariant Poisson limit after multiplying displacements by some \(\psi(t)\uparrow\infty\) and multiplying atom masses by \(\psi(t)^2\). The nonzero Poisson prediction is false. The following treats the literal square with uniform starting measure and allowed power-law rates, and also the analogous scaling in higher or lower dimensions.

**Theorem.** On \(Q=[0,1]^d\), let \(P_t\) be Lanoue's metric coalescent with initial probability measure \(dx|_Q\), and meeting rate \(r^{-\alpha}\) at separation \(r>0\), with \(\alpha>d\). Fix \(s_0\) in the interior of \(Q\). For any deterministic \(\psi(t)\to\infty\), write
\[
 \Xi_t^\psi=\sum_{x:P_t\{x\}>0}\delta_{(\psi(t)(x-s_0),\,\psi(t)^d P_t\{x\})}.
 \tag{1}
\]
Use the vague topology on point measures on \(\mathbb R^d\times(0,\infty)\). Every subsequential limit of (1) that is a translation-invariant Poisson point process is identically empty. At the natural scale \(\psi(t)=t^{-1/\alpha}\), (1) instead has a nonzero, translation-invariant, non-Poisson limit. Its positive marks and sites are the atoms and atom masses of the infinite-volume wealth scaling limit at time 1, equivalently of the Poisson-priority construction in §3 below.

The conclusion uses \(d=2\) and the mass multiplier \(\psi(t)^2\) in the literal original problem. A slow scale can trivially produce the empty Poisson process (we identify this case below); there is no nonzero Poisson answer for this instance. The result does not claim a tangent law for every allowable rate function.

## 1. A uniform repulsion estimate

Use Lanoue's finite-token approximation with \(n\) i.i.d. uniform starting sites and initial masses \(1/n\). Two solvent sites merge all their tokens into the fair winner. The finite approximation converges at each fixed positive time in total variation on its token coupling, with finite-sample support included in the limiting support [Lanoue, Theorem 1.2 and Lemmas 2.11–2.12](https://arxiv.org/pdf/1406.1131#page=19). Since the limiting support at positive time is finite on this compact space, every limiting atom is in the finite-sample support for all sufficiently large \(n\), for that fixed time on the coupling. In particular probability bounds for counts and close pairs of sites transfer to the continuum coalescent. Alternatively the existence of two distinct support points in an open window at distance less than a given positive number is an open event for vague measure convergence.

Let \(b=\psi(t)t^{1/\alpha}\). In a bounded scaled spatial window \(W\), the original sites lie in \(s_0+\psi(t)^{-1}W\). Within this set all pair rates are at least \(c_W\psi(t)^\alpha\), where \(c_W>0\) depends on its fixed scaled diameter. Losses to the exterior can only reduce the number of solvent sites in it. The pure-death comparison (or integrating \(m'\le-c_W\psi(t)^\alpha m(m-1)/2\) for its expected count while \(m>1\)) gives
\[
 \mathbb E N_{W}(t/2)\le1+C_W b^{-\alpha}
 \tag{2}
\]
uniformly over finite sample sizes and hence also in the coalescent. If two sites in \(W\) are alive at \(t\) with scaled separation less than \(\delta\), they were both alive at \(t/2\) and cannot have met in \((t/2,t]\). Condition on the finite model's past at \(t/2\). On the event \(N_W(t/2)\le K\), there are at most \(K^2\) candidate pairs, each having conditional probability at most \(\exp(-b^\alpha/(2\delta^\alpha))\) of no meeting in that interval. Thus, first in the finite model and then in the coalescent by the support approximation,
\[
 \Pr\{\text{two distinct solvent sites in }W\text{ at scaled distance}<\delta\}
 \le \frac{1+C_W b^{-\alpha}}K+K^2 e^{-b^\alpha/(2\delta^\alpha)}.
 \tag{3}
\]
No independence of the survival events is assumed. For any \(b\ge b_0>0\), take \(K\) the integer ceiling of \(\exp(b_0^\alpha/(8\delta^\alpha))\) to get \(C_{W,b_0}e^{-c_{b_0}\delta^{-\alpha}}\) for small \(\delta\).

Suppose along a sequence with \(b\ge b_0>0\) that (1) tends to a nonzero translation-invariant Poisson point process. Its intensity is \(dx\) times a locally finite mark intensity, so some open mark interval \(I\) with compact closure in \((0,\infty)\) has finite positive intensity. In a fixed open cube \(W\), the event of two points of \(\Xi\) with marks in \(I\) at **distinct** spatial positions at distance less than \(\delta\) is open in the marked vague topology: take disjoint neighborhoods of the identified spatial positions, small enough in both coordinates. Its limiting probability is therefore at most the bound in (3). On the other hand the Poisson law assigns probability at least \(c\delta^d\) to this event. Indeed subdivide an inner cube into \(\Theta(\delta^{-d})\) disjoint cubes of diameter \(<\delta\); in each, the count with marks in \(I\) is Poisson of mean \(\Theta(\delta^d)\), independently. The chance that at least one has count at least two is \(\Theta(\delta^d)\). Homogeneous spatial intensity ensures distinct positions almost surely. This contradicts the superpolynomial upper bound as \(\delta\downarrow0\).

## 2. All slower scales lose their positive marks

It remains to exclude a nonzero Poisson limit along \(b=\psi(t)t^{1/\alpha}\to0\). We show more: (1) tends vaguely to the zero point measure in probability in this case.

Fix a compact spatial set \(A\) and \(a>0\). In the finite model use \(Y_i=\psi(t)(X_i-s_0)\) for initial locations in scaled coordinates and \(Z_i\) for the *number of tokens* owned by site \(X_i\) at time \(t\). The scaled wealth measure is \(M=\frac{\psi(t)^d}{n}\sum_iZ_i\delta_{Y_i}\). Conditional on the initial locations, [Aldous–Lanoue–Salez, Lemma 2.7, p. 9](https://www.stat.berkeley.edu/users/aldous/Papers/me141.pdf#page=9) gives
\[
 \mathbb E[Z_iZ_j\mid (X_\ell)_\ell]
   =e^{-t\|X_i-X_j\|^{-\alpha}}\le1\quad(i\ne j),\qquad
 \mathbb E[Z_i^2\mid(X_\ell)_\ell]
   =1+\sum_{j\ne i}(1-e^{-t\|X_i-X_j\|^{-\alpha}}).
 \tag{4}
\]
The integral of \(1-e^{-t\|z\|^{-\alpha}}\) on \(\mathbb R^d\) is \(C_{d,\alpha}t^{d/\alpha}\), by scaling, finite because \(\alpha>d\). Since \(X_j\) has bounded density, each term's conditional integral over \(X_j\) given \(X_i\) has this upper bound. Take \(0\le h_\delta\le1\) continuous, supported on \(y,y'\) in a fixed compact enlargement of \(A\) and \(\|y-y'\|<\delta\), and equal to one on the diagonal of \(A\). For example multiply continuous spatial cutoffs by a continuous function of the separation that is one at zero and zero for distances at least \(\delta\). Then
\[
 \mathbb E (M\otimes M)(h_\delta)
 \le C_A\big(\psi(t)^d/n+b^d+\delta^d\big).
 \tag{5}
\]
For the diagonal terms, the probability that \(Y_i\) is in the fixed spatial enlargement is at most \(C_A\psi(t)^{-d}\); multiplying by the factor \(\psi(t)^{2d}/n^2\), summing over \(i\), and using the diagonal in (4) gives the first two terms. Off diagonal, two independent starting sites have probability at most \(C_A\delta^d\psi(t)^{-2d}\) of being in that enlarged window and within scaled distance \(\delta\); use the product bound in (4).

For fixed \(t,\psi(t),\delta\), the finite measures converge to the rescaled continuum wealth measure; the compact continuous pairing in (5) passes to it (use bounded total mass \(\psi(t)^d\) at this fixed \(t\), or Fatou). The presence of an atom in \(A\) with scaled mass at least \(a\) makes the pairing at least \(a^2\). Let \(n\to\infty\), then \(\delta\downarrow0\), to conclude that this probability is at most \(C_Aa^{-2} b^d\). Thus every compact marked window, whose marks are bounded away from zero, is empty with probability tending to one when \(b\to0\). On an arbitrary subsequence supporting a supposed nonzero Poisson limit, either extract \(b\to0\), or extract a subsequence bounded below by some \(b_0>0\); §§1–2 rule out both. This proves the negative part of the theorem for every scale. The same bound with a fixed compact spatial window and test \(h\) supported on its full square gives uniformly bounded second moments of its rescaled total wealth on the natural scale.

## 3. The actual marked tangent at the natural scale

Put \(R=t^{-1/\alpha}\) and \(\nu^R=R^d(x\mapsto R(x-s_0))_\#P_{R^{-\alpha}}\). There is a particularly direct coupling with a finite priority cutoff, using Lanoue's **ordered** infinite token process rather than first fixing a finite sample size. In that construction the owner locations of the first \(n\) tokens at any fixed time, given \(P_t\), are i.i.d. from \(P_t\), by its conditional paintbox exchangeability [Lanoue, proof of Lemma 7.5, p. 38](https://arxiv.org/pdf/1406.1131#page=38). The first \(n\) tokens move under the clocks among them alone, because higher indices cannot take wealth from lower ones (construction, pp. 6–7).

Give the ordered tokens the successive marks of an independent Poisson process of rate \(R^d\) on \((0,\infty)\). Keep the number \(N_\Lambda\sim\mathrm{Pois}(\Lambda R^d)\) whose new marks are \(\le\Lambda\), and use mass \(1/\Lambda\) per kept token. This number is independent of the owner locations at all times in the full model. Let \(\nu^{R,\Lambda}\) denote the rescaled locations of these tokens at time \(R^{-\alpha}\) with their new masses. At fixed \(P_t\), a Poisson sample of the conditional-i.i.d. owner locations has mean \(\nu^R\), and for \(g\in C_c(\mathbb R^d)\),
\[
 \mathbb E|\nu^{R,\Lambda}(g)-\nu^R(g)|^2
  =\frac{R^d}{\Lambda}\mathbb E P_{R^{-\alpha}}\big(g(R(\cdot-s_0))^2\big)
  \le \Lambda^{-1}\int_{\mathbb R^d} g^2 .
 \tag{6}
\]
The mean of \(P_t\) is its initial uniform law, by fair games and finite-token approximation. No independence between the full coalescent and its subsample is presumed; (6) is conditional on the full measure.

Before their games the kept sites in rescaled coordinates form **exactly** the restriction of a Poisson cloud of intensity \(dx\,du\), \(u\le\Lambda\), to \(Q_R=R(Q-s_0)\). This uses the Poisson labeling rate \(R^d\) and the independent spatial density \(R^{-d}\) on \(Q_R\). The winner always has the smaller label, and the rescaled rates at scaled time 1 are \(\|x-y\|^{-\alpha}\). Thus the cutoff dynamics, as \(R\to\infty\), can be obtained by successively enlarging \(Q_R\) in the same whole-space Poisson cloud and with the same pair clocks. The local dependence is finite: with a fixed starting site the expected number of simple paths of \(m\) decreasing first-clock times in \((0,1]\) is at most
\[
 \frac{(\Lambda\int_{\mathbb R^d}(1-e^{-\|z\|^{-\alpha}})\,dz)^m}{m!}.
\]
This follows from Poisson factorial moments and the identical nonatomic integrated time laws for each displacement. Loop erasure preserves the time order; each vertex has finitely many incident first clocks before time 1. Therefore the entire influence set for a fixed compact window is finite a.s., and, since \(s_0\) is interior, the cutoff test integral stabilizes as \(Q_R\) exhausts space. This is the same cutoff process as in [the long-range lattice scaling theorem](../s0379-aldous-lanoue-salez-spatial-density-limit/PROOF.md); it does not invoke a finite-total-mass process on all of space.

Nested cutoffs are coupled by the same Poisson labeling, so (6), comparing two cutoffs through \(\nu^R\) and taking the local cutoff limit, makes the whole-space cutoff test integrals Cauchy in \(L^2\) as \(\Lambda\to\infty\). Convergence together and tightness of local masses identify the vague limit of \(\nu^R\) as the time-1 wealth measure \(\mu_1\) of that construction. Its mean is Lebesgue measure, by the uniform second moments after (5). It has locally finite support by (2) at \(b=1\): the same expectation bounds for local counts and the openness of the event of \(K+1\) distinct support points give probability \(O(1/K)\) for that event in the limit. The limit is nonzero and translation invariant, either by the homogeneous cutoff construction or by the wealth-process theorem.

It remains to justify convergence of the **marked** atom measure in (1), not merely of total mass. On any fixed compact spatial window, the counts and total wealth are tight by (2) and the mean-mass bound. By (3), outside an arbitrarily small-probability event the sites are separated by at least some fixed \(\delta>0\), uniformly in \(R\). On a slightly larger window, vague convergence of measures under such a spacing bound and a total-mass bound gives convergence of all marked test integrals supported in the original window with marks bounded away from zero. Indeed, on each subsequence the bounded lists of atom positions and weights have a further convergent subsequence, and spacing prevents two positions from merging. The vague weighted limit identifies each positive limit weight in the interior of the larger window, and a vanishing weight contributes nothing to a compact marked test. On a Skorokhod coupling for the wealth measures this deterministic conclusion applies along the good subsequences; the probability of the complementary events can be made arbitrarily small. Taking finitely many marked tests at once gives convergence to the atom point measure of \(\mu_1\) (the uniform local count bound supplies tightness). This proves the asserted natural marked tangent. It is non-Poisson by §1.

**Priority and scope.** The literal 2014 Open Problem 4 specifies a shrinking spatial window and the square of its spatial scaling for the marks, not merely an unmarked density exponent. The present negative result permits every such scale, and gives an actual repulsive limit at the natural scale in the uniform power-law example. Targeted searches for the problem number and “shrinking window” located Lanoue's original source but no exact prior negative answer or this marked tangent. [Şengül's small-time coalescent tangents](https://doi.org/10.1214/15-AIHP727) concern \(\Lambda\)-coalescent genealogy metric spaces, not this Euclidean fixed-location metric coalescent. No statement is made here about other rate kernels, other initial densities, or the originally conjectured normalized wealth of a uniformly sampled solvent lattice site.
