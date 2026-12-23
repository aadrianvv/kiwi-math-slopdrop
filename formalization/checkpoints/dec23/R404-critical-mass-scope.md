# R404: critical finite mass and the area-ensemble interface

The ranked statement is the **leading** near-critical probability at an individual integer size (and its compact relative and all-parameter weighted absolute errors), not convergence of its finite differences. This checkpoint does not certify that statement.

## Native results

At criticality let $V$ be the actual origin open-cluster volume under independent triangular-lattice site percolation, $q_n=P(V=n)$, and $T_n=P(n\le V<\infty)$. The finite-event exclusion is literal.

* [DirectCriticalTail](../../KiwiLean/R404/Dec23DirectCriticalTail.lean) gives $b n^{-5/91}\le T_n\le B n^{-5/91}$ eventually, with $0<b,B<\infty$. The lower price comes from [one large interior mark](../../KiwiLean/R404/Dec23CriticalGridTail.lean) and [one exterior record](../../KiwiLean/R404/Dec23CriticalVolumeTailLower.lean), not from assuming a local mass or a continuum volume law. The [upper price](../../KiwiLean/R404/Dec23CriticalVolumeTailUpper.lean) splits at radius $n^{48/91}$ and pays the clipped first moment.
* [CriticalLocalUpper](../../KiwiLean/R404/Dec23CriticalLocalUpper.lean) gives $n^{96/91+j}|\Delta^j q_n|=O_j(1)$. The leading identification only needs $j=0,1$. These estimates and the direct tail share one input: the one-arm disk limit from the original separately formalized [R398 theorem](../../optional/r398/KiwiLean/R398/SharpOneArm.lean). The optional composition must be replayed against that exact dependency provider before recording a new native certificate for it.
* [MovingFisherFourier](../../KiwiLean/R404/Dec23MovingFisherFourier.lean) gives all-cardinality bounds for a genuinely varying central-window physical parameter. This is not a full fixed-$\lambda$ near-critical limit.

## What remains at zero tilt

The critical tail **order** does not imply a limit or a pointwise lower bound. If a positive amplitude $c_V=\lim n^{5/91}T_n$ is established, control of the two first discrete derivatives of $T_n$ identifies the leading density coefficient as $5c_V/91$. A dyadic mass band tests this without presuming a local law. Cut away clusters larger than $AR$ in radius and smaller than $bR$ in radius, average over a core, and use the exact finite mean and second moment to pass from the unmarked cluster ensemble. Here $R=n^{48/91}$. Native status of each source is recorded in the accompanying JSON; source-only reductions are not a formalization of the continuum theorem.

[Camia–Conijn–Kiss, Theorems 4.20 and 8.2](https://arxiv.org/abs/1507.01371) give the **critical** unmarked cluster-support/area convergence at a fixed macroscopic cutoff. The measure unit in that paper is $\eta^2/\pi_1^\eta(\eta,1)$, not automatically $\eta^{91/48}$, and its microscopic square-annulus event is not literally a single-hex disk arm. A finite Euclidean radial shell with radii $r<h$ calibrates this deterministic factor by its bare mean, $c(r^{-5/48}-h^{-5/48})>0$. Local second moments give uniform integrability. Continuity levels may be chosen at cofinal cutoffs; the hard volume-band endpoints can alternatively be smoothed using the actual lattice upper bound $q_n=O(n^{-96/91})$.

There is also a shorter disk-normalized literature interface: [Camia (2024), Eq. (1.15), §§2–3](https://arxiv.org/abs/2203.08167) explicitly formulates convergence of the unlabelled area measures using the probability that the *hexagon cluster* of the origin meets the Euclidean unit circle. The [closed-tile disk comparison](../../KiwiLean/R404/Dec23CamiaDiskNormalization.lean) squeezes this probability between center-arm probabilities at radii $R$ and $R-1$. The ratio of the two counting-measure units then converges to the reciprocal of the original R398 prefactor. This is not an identification of the original square and disk conventions.

A paper reference is not a Lean axiom. Full geometric identification with the published ensemble, and the actual near-critical compact, positivity, and far-parameter conclusions, remain separate obligations.

## Exact critical coefficient, separately from existence

[CriticalTailLeading](../../KiwiLean/R404/Dec23CriticalTailLeading.lean) and [PowerTauberian](../../KiwiLean/R404/Dec23PowerTauberian.lean) now have native standard-only receipts. For any proposed real coefficient, the actual finite-tail limit $n^{5/91}T_n\to c_V$ is equivalent to $n^{96/91}q_n\to(5/91)c_V$. The forward implication uses the two actual first-mass lattice estimates and a subsequential floored-grid Taylor argument. No monotonicity of the masses and no continuum density assumption enter. Neither the two-sided tail power nor this equivalence alone asserts existence of the limit.

[SealedMassBand](../../KiwiLean/R404/Dec23SealedMassBand.lean) pays only finite clusters crossing the outer cutoff and verifies finite-box readability. [CamiaDiskNormalization](../../KiwiLean/R404/Dec23CamiaDiskNormalization.lean) verifies the hexagon-disk normalization just described. Both are now native.

### Pending leading-only constructions

The source [LeadingRankedReduction](../../KiwiLean/R404/Dec23LeadingRankedReduction.lean) separates the first-difference compact estimate from ordinary finite-volume **interval** intensities, exterior decay, and the actual positive-record construction. The width squeeze uses intervals of positive limiting relative width, cofinal in two freely chosen edges, not a local-density assumption. The code at [LeadingExterior](../../KiwiLean/R404/Dec23LeadingExterior.lean) derives the arbitrary outside powers by interpolation from the actual finite tail and a first lattice derivative at the characteristic scale. These and the continuum-to-interval inputs are not asserted as checked unless their precise files occur in the accompanying strict receipt manifest. No published continuum theorem is being added as a Lean axiom.

### Native leading-only interpolation

[CriticalDyadicBand](../../KiwiLean/R404/Dec23CriticalDyadicBand.lean) checks that the critical tail amplitude is equivalent to convergence of the single ordinary dyadic size-band amplitude, including the coefficient $1-2^{-5/91}$. [LeadingAtomTailSlope](../../KiwiLean/R404/Dec23LeadingAtomTailSlope.lean) proves at **every** $p$ that $q_n^2\le 2D\,P_p(n\le V<\infty)$ if $|q_{j+1}-q_j|\le D$ throughout $j\ge n$. [LeadingExteriorInterpolation](../../KiwiLean/R404/Dec23LeadingExteriorInterpolation.lean) verifies the resulting single-atom power gain. [LeadingBandSqueeze](../../KiwiLean/R404/Dec23LeadingBandSqueeze.lean) proves the uniform $O((i+w)/n)$ interpolation bound between the scaled point atom at $n$ and the mean of the true size-band $[n+i,n+i+w)$ on each bounded scaled tilt window, from just the literal compact first-difference estimate. No boundary-null volume hypothesis or derivative limit occurs in these implications.

For zero tilt there is a separate direct route from [Camia, Theorem 1.1](https://arxiv.org/abs/2203.08167) through *whole-plane* normalized connectivity of fixed tuples. It clips only the set of sites counted, not the connecting paths. The actual absolute normalization comes from the checked closed-hexagon disk squeeze. Whole-plane moment source interfaces and measured-support moving aperture lemmas in this checkpoint are work in progress, not assertions that this continuum theorem has been independently formalized.
