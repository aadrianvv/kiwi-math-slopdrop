# R404 GPS state/trajectory prior: precise scope

This is a checkpoint, not a Stauffer badge. The process below is triangular
**site** percolation with independent Bernoulli marks, in the actual Kiwi
physical conventions. No literature result is introduced as a Lean axiom.

## Quantifiers and a real correction

The older `GPSWeakTrajectoryInput.meshSlice` demanded the exact biased
marginal for every positive R. Its `fourArm R` counts four alternating
non-origin paths to hexagons meeting the boundary of the physical square.
For 0<R<1/4, that square can meet only the origin tile, so this event is
empty. Lean's division by zero would assign the *same* time to every
interior bias. Distinct biases give distinct genuine quad-state laws: a
probe rectangle inside a single pixel has crossing probability exactly p.
Thus this was too strong for a real prior. The ranked implication does not
use it. There is exactly one consumer of the slice identity in the shared
510-file R404 source: `GPSWeakTrajectoryInput.to_weakStateLimit`; it uses
eventual equality along a positive sequence of radii tending to infinity.
Our repaired contract uses *one* cofinal set of R for **all** p in (0,1).
The arbitrary compact time interval, target τ, approximation sequence p(R),
finite mark family and ranked uniform λ windows keep their original
quantifiers. No time-dependent cutoff is needed for this correction.

## What the actual discrete process buys

The mesh-side trajectory can be constructed on probability-one independent
uniform marks indexed by all of ℤ². The critical bias is 1/2; at real time
t with rate r≥0 the bias is exp(rt)/2 on the negative half-line and
1−exp(−rt)/2 on the nonnegative half-line. This is monotone and one-time
laws are the literal infinite product site laws (not finite marginals only).
At a positive rate its inverse is the native signed-log GPS expression at
every p in (0,1). Each sample has an actual càdlàg configuration path, and
for every prescribed real time the configuration path is continuous almost
surely on all sites simultaneously. Both assertions survive continuous
encoding. None of these *microscopic* no-jump assertions may be used as if
the analogous continuum statement followed automatically from weak
path convergence. The cofinal evaluation proof does not make that inference.

The two members of the source clock are separately verifiable under a small
lossless import proposal. The complete file bodies of
`TriangularClockThreads.lean` and `TriangularClockSquare.lean` outside imports
match the incumbent byte-for-byte, including all definitions and all proofs.
The proposal moves elementary Voronoi lemmas and the measurable finite-read
interface from their previous large dependencies into small shared modules.
It does not replace the clock with a graph box or algebraically comparable
weight. `refactor-identity.json` records the full original and proposed SHAs
and common body hashes. The standard shared clock and optional refactor
are distinguishable in all receipts.

## What is actually missing for the continuum process

1. **Schramm–Smirnov critical joint state and pivotal measures.** For the
   actual embedded triangular configurations, joint convergence in the quad
   space with the cutoff pivotal measures; the pivotal limit is a function
   of the same critical configuration. Quantitative one-arm and individual
   Cardy crossing lemmas, even native ones on R398 finite domains, do not
   give this joint statement. See Garban–Pete–Schramm,
   [Pivotal, cluster and interface measures](https://arxiv.org/abs/1008.1378).
2. **Cutoff marked network determination and stability.** Use the marked
   configurations to decide a macroscopic quad crossing continuously almost
   surely, and bound the probability/distance of a disagreement with the
   full dynamics as the cutoff goes to zero, uniformly in the fine mesh.
   Convergence of one-dimensional Poisson counts alone does not determine
   the network or imply the uniform error.
3. **Common process and topology.** Construct the resulting full-plane
   càdlàg limit, convergence on compact time windows and continuity a.s. at
   each deterministic time. GPS [Theorems 9.4, 9.5, 9.8 and Proposition
   9.6](https://arxiv.org/pdf/1305.5526) are the exact relevant published
   results. The fixed-state convergence and crossing-continuity in
   Theorem 9.5 must not be conflated with mere path-space convergence.
   Native `TriangularShortcutEncodedSubbasis` proves continuity of the
   *discrete* quad encoding once its real Schramm–Smirnov realization and
   subbasis are identified; it does not construct the full continuum law.

A narrower possible route uses a convergence-determining family of finite
monotone crossing tests at fixed rational near-critical parameters, plus
a quantitative pivotal modulus to handle changing parameters. It bypasses
full process topology but does **not** eliminate the critical-state /
joint-pivotal convergence and macroscopic uniqueness problem. OpenAI
`math/lean` 213 and 214 concern different percolation models/theorems; its
paper catalogue's closer #224 uses the triangular near-critical *reference
law* for a Voronoi universality result and its current lean/docs listing
does not contain a #224 source module. No actual native GPS process
provider has been identified in the checked sources. The remaining gap is
a substantial foundational formalization, not a one-line application or an
estimate of a few recompilations.

## Cutoff and integral developments

The conditional independent Bernoulli marking uses an actual product measure
and its Laplace integral, not a transfer axiom. Under convergence in law of
the **unmarked weighted intensity alone**, the Poisson formula survives
averaging over arbitrary random pivotal environments: the pointwise error
is bounded by twice the site-mark probability, uniformly over cardinalities
and spatial test weights. No independence of the pivotal environment from
the critical configuration, no coupling of environments across meshes, and
no uniform expected-number-of-sites bound is required. The initial-white
finite activation-pattern identity is separately proved for the original
uniform marks. Joint macroscopic convergence of the unmarked pivotal measures
and the critical quad state is not obtained by this calculation.

There is also a native alternative to assuming full GPS path convergence.
For each time and error tolerance, assume that a fixed-cutoff encoded law
converges and that the full finite mesh state is coupled to it with a
uniform tail bound. Native Levy-Prokhorov compactness then *constructs* a
continuum weak state law along the joint fine-mesh / prescribed-time
filter. The filter is proved nontrivial at **every real time** by explicit
inverse-bias sequences. Convergence holds for every diverging positive
real mesh sequence and every independently chosen interior bias sequence
approaching that time. The required geometric finite-cutoff convergence
and probability estimate are still open, not renamed as checked results.

## Literal crossing-state topology and compact crossings

Following Schramm--Smirnov, *On the scaling limits of planar percolation*,
§3 ([primary source](https://arxiv.org/abs/1101.5820)), take closed lower
sets of the quad parameter space. A direct ultrafilter construction yields
compactness; open predecessor/successor sections and approximation from
below yield Hausdorffness, second countability and metrizability. This does
not assume the existence of a critical scaling limit. Separately, a compact
connected crossing can be cut to a smaller closed strip even when it has no
path representation, using separation in the compact space of connected
components. The full compact-crossing event is closed under Hausdorff/
Vietoris variations of a rectangle and its two marked sides, with the
colored ambient set fixed and closed. Direct source receipts below identify
what has passed in the present checkpoint.

The state now uses literal global charts and literal connected compact
crossings. Its strip relation is an open sufficient quasicrossing
comparison. This constructs a topology satisfying the required R404
readout; equality with every detail of the published Schramm--Smirnov
quad topology, and transfer of a continuum law from that published
topology, are **not inferred**. Locally finite closed mosaics yield an
actual continuous encoding of infinite Boolean configurations and have
their exact compact crossing set as state. The planar specialization uses
the original Euclidean triangular Voronoi formula, including closed edges.

The physical specialization, including the calibrated law on actual
càdlàg paths, is now verified in the unchanged shared source tree.
The entire adapter proofs `GPSPlane.nativeEncoding` and
`GPSCofinalTrajectoryInput.to_weakStateLimit` also pass against a
separate replay of the exact incumbent definitions. The latter is not
a fresh recompile of all incidental conformal dependencies in the
original import graph.

The obsolete all-mesh contract is now explicitly refuted in the isolated
canonical-name replay, not merely diagnosed informally: the literal 1/10
square clock is zero, the compact-crossing microscopic probe has marginal
exactly its bias for every faithful encoding, and the original trajectory
hypothesis would identify the 1/4 and the 3/4 marginals. The cofinal
replacement checked above restores the actual asymptotic role.

A distinct native result proves that finitely many strictly guarded quad
pairs, drawn from an arbitrary fixed dense family, detect all pairs of
states outside any prescribed open neighborhood of the diagonal. Thus a
finite set of literal measurable crossing bits controls the metric even
when their individual indicators are not continuous. A finite-pattern
probability law suffices to construct the weak limit through finite-valued
deterministic approximations.

The full two-time law on the whole countable lattice is now identified:
the joint initial critical field and the positive-time configuration in the
original marked coupling have the same law as the initial site field and
its coordinatewise union with a wholly independent Bernoulli activation
field of bias 1-exp(-rT). Consequently nonlocal pivotal eligibility
measurable with respect to the whole critical configuration can be used
without conditioning on a single null configuration.

## New canonical results: physical time marks, compact paths, unmarked moments

`GPSHereditary.after_isCadlag` constructs a continuous-from-the-right,
left-limited hereditary crossing trajectory from **every** monotone
rational-time state chain. The space of such rational chains is compact
and metrizable. `GPSPlane.skeleton_recovery` on the true infinite
triangular marks is pointwise for all real times, and
`GPSPlane.mesh_subsequential_skeleton` obtains a single subsequence on
which the whole rational process law converges. This does not claim
Skorokhod convergence, absence of fixed jumps, or uniqueness of the limit.
`GPSMarks.actual_laplace_eq` identifies the actual cutoff statistic under
the original infinite product of site marks, with arbitrary nonlocal
measurable dependence on the *whole* critical configuration. The result
makes no conditional-independence assertion on a null fiber.
`GPSBump.expected_bump_of_local_second` extracts the unbounded mean of a
nonnegative bounded continuous spatial test from weak convergence of
random finite measures and a uniform second moment of mass **inside the
actual test window only**. This is the analytic transfer needed from
Garban–Pete–Schramm's fixed-annulus pivotal-measure theorem, not a proof
of that theorem itself.
The canonical construction `GPSPlane.state_law_from_positive_crossings`
now produces each common weak law from scalar convergence of just finite
positive intersections of literal mesh crossing events on a dense family
of charts. The scalar events are physically measurable; no limiting
crossing state, negative-pattern law, coupling or trajectory is supplied.
Their convergence in the actual percolation model is still a nontrivial
external mathematical input, not a consequence of this reduction.
`GPSBump.weighted_sum_limit` now applies that result to the literal
random finite atomic measure `a Σᵢ 1_{Aᵢ} δ_{zᵢ}`, giving convergence
of the deterministic finite weighted sum of the actual one-point event
probabilities. The events need not be independent or local in the
configuration. `GPSMarks.physical_cox_limit` now obtains the annealed
Laplace limit directly for newly opened initially white sites under the
original infinite triangular mark law, assuming only convergence of the
unmarked weighted intensity and vanishing activation rate.
`GPSPlane.weak_skeleton_slice` gives moving physical one-time weak laws
along a common rational skeleton limit at every almost-sure continuity
time, without imposing a Skorokhod topology on the full path space.
`GPSPlane.physical_subsequential_process` gives one deterministic subsequence for the whole physical rational process and its associated càdlàg state process. All sequences of times approaching any real outside a *single deterministic countable exceptional set* induce weak convergence along this subsequence. It is not a uniqueness or whole-sequence claim and it is not Skorokhod trajectory convergence.
`GPSPlane.native_state_from_crossings` now matches the verbatim original weak-state signature via the exact native quad encoding and cofinal clock: only positive joint physical crossing probabilities on a dense family are its additional inputs (signature receipt, not a duplicate cold replay).
`GPSMarks.physical_split_field` disintegrates the actual physical product of triangular site uniforms into its entire critical coloring and an independent uniform mark field; `process_from_split` reconstructs *all signed evaluation times at once*, including the deterministic threshold ties. `physical_spaceTime_poisson` proves a nonasymptotic annealed first-activation Laplace estimate for arbitrary nonlocal critical cutoffs and time-dependent tests on each site. Sites do not acquire independent activations in each time bin. Its absolute error is at most twice the largest activation probability, independent of the number of sites and the mass. `GPSBump.scaled_measure_laplace` transfers an independently changing coefficient under weak convergence of unmarked random finite measures, with no moment requirement.

## Physical two-sided driving law and discrete stability

The genuine first-activation fields are now separated into two independent sign
clocks, independent of the complete initial critical coloring, using one
auxiliary uniform field and a conditional swap. The original process itself is
preserved pointwise for all times. For arbitrary measurable pivotal masks,
weak convergence of the unmarked finite point measure implies the actual
joint two-sign annealed spatial Laplace formula in each fixed time window:
the limiting conditional functional is exp(-T∫[(1−exp(−φ))+(1−exp(−ψ))]dM).
The spatial tests need not be compactly supported. No moment or separate
marked-intensity hypothesis appears. See the exact receipts for
`signed_unmarked_driver`, `physical_two_clocks`, `signed_laplace_bound`, and
the single-sign `physical_pivotal_driver`.

The exact product-lattice Russo difference identity for finite joint *actual
charted-quad physical mosaic* crossings has now also passed. A changed
finite crossing under any choice among activated omitted sites exposes an
unstable pivotal with all other admissible colors held fixed. Its activation
bit is independent of that witness event. The resulting union bound has the
correct small activation factor; the analytic multiscale six-/four-arm
control and stable geometric network evaluation are **not** asserted by that
finite bound. Topological state pushforward by plane homeomorphisms is continuous;
at nonzero time the canonical power clock obeys an exact moving-scale identity.

`Dec23GPSAnnulusDriver` in the draft directory is the composed literal
fixed-annulus two-sign endpoint (not counted as a direct strict original
until its full prior closure is replayed). Its disk-arms→square-clock calibration
input is separately sourced and verified at edab094df7dfb101e27a4285c176672d03da4076.

## Scaling, cutoff metric margins, actual local arms

The exact physical dilation identity now acts on the entire metrized hereditary
state law, so for the power-normalized clock (site rate R^(-3/4)) nonzero moving
times all follow from a weak law at the one reference time with the same sign.
At the critical time there is a separate verified lattice Russo bound from
the normalized near-critical pivotal counts and the critical crossing tests.
Neither fixed-sign weak input is inferred merely from compactness.

For the thickening of a true physical quad, a strictly easier guard is
automatically crossed by any colored continuum which crosses the thickening
and approaches both ends, with a radius chosen strictly positive uniformly
in the state. Accordingly finite almost-crossing discrepancy probabilities
bound uniform-in-time physical state-metric failure, without measurability
of an uncountable supremum. The exact annealed unprotected discrepancy sum is
also strict. For *a lattice connection in any permitted region*, a site
pivotal with a protected surrounding box forces two disjoint open arms and
two disjoint closed arms in the same actual failed field. This statement
does not impose a cyclic landing order; the geometric interpolation, arm
stability probability and finite-network limit must still be accounted for.

A separate strict arc lemma trims every embedded normed-space arc to two
ordered inner endpoints in arbitrarily given end neighborhoods, each with
a true straight access segment from the complement of the same trimmed
subarc. This is a geometric input into a Jordan-curve-extension route,
not yet by itself ambient straightening of arbitrary plane arcs.

## Literal local stability geometry, 08:07 UTC

The exact finite nearest-hexagon discretization of any charted compact crossing, and the converse lifting any qualifying site walk to a genuine compact connected colored tube-crossing, are checked. Small disjoint terminal collars can be cropped without a smoothness assumption. A difference between an exact crossing and failure even of the almost-crossing therefore forces a changed site *outside the two end collars*. At every physical radius satisfying the explicit mesh-guard inequality (including a positive constant times R for each fixed guard), the standard-only native theorem `GPSPlane.true_guarded_four` produces a single admissible intermediate coloring and two disjoint open and two disjoint closed lattice walks. This is a geometric four-flank event, **not an assertion that the cyclic order is alternating**. The precise probability such an intermediate can occur when the initial point is not epsilon-important remains to be bounded. The two-time-sign mark eligibility and independence of this local switched-core condition from the site’s own activation bit have passed in their canonical modules.

`PivotalTest.signed_annulus_driver` was independently executed with unchanged literal conclusion by the native full-input replay at [6217a303](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/6217a3036a838a8c1fa0fe246a77ddd5c2c62f43/formalization/checkpoints/dec23/R404-signed-driver-inlined.lean). See `signed-annulus-independent.json` for hashes and scope; this is not mislabelled as an independent standalone 181-module rebuild. This result uses a true unmarked fixed-annular weak law and local tight second moment, not a pre-assumed disk/square amplitude ratio or signed-mark law.

The all-time metric sums, count rescaling and stable interpolation of two signed clock fields over physical time bins are exploratory until they appear in the direct strict manifest. No full ranked result or full network convergence is claimed.

## Original signed time-window bound and local developing arms, 08:21 UTC

The actual physical process now satisfies `protected_cutoff_cost` and `signed_window_metric_bound` on all of the signed continuous-time window, with a genuine product-law local omitted-pivot cost, no assertion about a.s. cylinder events on an uncountable time set, and only finitely many physical probes. `quad_mesh_count` supplies the exact quadratic site count that matches the critical four-arm exponent and activation rate. These are native on the original common source, not a significance threshold estimate. Separately `ClockBins.mass_sandwich` supplies the true first-arrival physical spacetime quadrature in arbitrary disjoint bins, no independent re-timing per bin or total-mass bound. `LatticeCycle.actual_cycle_fork` proves that both arcs from the two actual incident edges of the separator reach the shell as disjoint closed paths avoiding the central hexagon. The subsequent complete angular landing argument, Cox readout with initial state carried jointly, and probabilistic comparison against the real epsilon-cutoff are drafts until each appears in the source-matched strict receipt. The GPS/Smirnov process and unmarked pivotal scaling limits and near-critical cluster-area inputs have not become new Lean axioms.

## Literal alternating clock event, 08:39 UTC

The original common-source theorem `GPSPlane.true_guarded_alternating` now passes native Lean at the standard three axioms. A guarded discrepancy in the true scaled Voronoi mosaic exposes a changed site whose true finite punctured box has four pairwise-disjoint paths, in the cyclically alternating order of the *six exact incoming directions* of the project's original `Clock.Threads`. This is not a two-open/two-closed count or a guessed separation rule. The checked physical pivot module is accompanied by the actual-star sector proof, separator-arc splitting, parity and order conversion, and the original `TriangularClockThreads`. Other newly checked independent modules are the mass-uniform disjoint first-arrival time-bin kernel and the homeomorphism matching a specified boundary arc on its full two-arc Jordan model. None assumes a continuum marked law. The local four-arm stability estimate of GPS Lemmas 8.4–8.5, the continuum critical pivotal-measure limit, and the network convergence still remain proof obligations. Drafts include actual two-field finite one-bit exposure, two-spoke winding, finite switched-network and explicit sampled Poisson-cloud constructions; only source-hash-matched compiler receipts count as strict.

### Signed clock and developing-pivot work, 08:54 UTC

The original imported `Dec23GPSJointClockReadout.joint_clock_readout`
is now strict. The initial (not independent) critical state is carried
in the joint weak limit with the unmarked empirical pivot measure; both
physical time directions, and a distinct spatial test for each disjoint
time bin, are then observed. This is a joint Laplace-functional convergence
result, not a assertion of full path-law tightness or network convergence.
`Dec23GPSFinitePoissonCloud.actual_cloud_laplace` now strictly constructs
the continuum law with a genuine independent Poisson count and sequence of
iid spatial samples (including mass zero), and proves its exact Laplace
transform. The combined signed conditional Poisson-cloud readout is staged.

The genuine arbitrary-activation local four-arm event is measurable,
punctured, monotone in outer radius, and independent of its own activation
gate. The actual compact quad metric error on an entire signed time window
now reduces to the alternating local four-arm discrepancy of one admissible
intermediate configuration, not four unrelated flanks. Exact joint
translation of the base colors and activation field reduces site prices to
the literal origin event in `Dec23GPSCenteredDeveloping`. The finite
scaled one-point-to-trajectory adapter is in replay; no blanket marked
four-arm bound is presumed proved.

The staged nonlinear GPS Lemmas 8.4–8.5 route uses the two-spoke winding
invariant to separate the two same-color rays in the full punctured box.
Thus an arm-event pivot is a genuine single-color terminal pivot, with
opposite colored arms obtained by the existing literal protected-pivot
theorem. A freely filled inner box preserves the single-hex root and
angular order, while making annular tests measurable on exactly the
physical annulus. One activated site and three other disjoint supports
factor under the true two-field law; a dyadic count of those sites and
a double induction give the expected exponent 3/4. These stages are
listed in `draft/` until their individual receipts succeed. The analytic
route uses the critical, **unmarked** two-scale four-arm comparison:
the fixed-inner radius up-to-constants power in Du–Gao–Li–Zhuang (1.6)
plus critical quasi-multiplicativity; their Lemma 2.6(3) exponent with
an o(1) alone does not give a sharp uniform prefactor. No false claim
of proving those critical priors or the continuum GPS trajectory is made.

## Finite network and work-in-progress continuum approximation

Native network_of_fixed_background, true_switch_network and network_guard construct one physical finite graph for the entire signed time window in a bounded buffered quad. Its initial-state wires are fixed; the bits of initially retained vertices change. It computes the true discrete tube event and sandwiches actual physical crossings, without a continuum genericity hypothesis.

Two current proof chains are staged. One proves GPS's exceptional *developing* four-arm estimate: a single-site change pivotal for four alternating arms is pivotal for one isolated monochromatic terminal connection by a discrete winding separation; independent holes and dyadic spatial counting then lead to a small factor of the cutoff to the 3/4. The other proves a true mesh stabilization: all macroscopic channels at an initially four-armed hex attach to one of the four distinguished annular sectors unless there are five disjoint ordinary arms; the cost is charged only at an activated initial four-arm site. With no fifth arm, repainting a whole small box in the switch color preserves every connection of the exterior boundary, even when the real walk revisits the collar. These files are checkpointed in draft unless separately promoted by the exact-source receipt. This is not a proof of critical Smirnov, GPS unmarked pivotal-measure convergence, or full near-critical weak convergence.

At this checkpoint the topological bottleneck has direct native receipts: opposite_clusters, essential_wire, second_pivot, wildcard_crop and static_mixed_bound on the literal old lattice geometry. The four-arm pivot is therefore not a new unproved geometric premise. The rest of the nonlinear bootstrap is still under replay.

The additional Poisson coupling candidates establish finite laws rather than asserting uniqueness from Laplace values: the iid-sampled cloud has void functional exp(-μ(A)), disjoint cell occupancies have the independent Bernoulli law, and the two statistics 0^N and 2^(-N) bound the probability of multiple hits in a cell by μ(A)^2/2. Such draft sources are not reported as native until their exact per-source receipts land.


## Initial-cluster port method and actual finite Poisson sampler

The true one-point centered developing-arm reduction of the entire signed physical window, the finite Poisson void law, the quadratic same-cell collision bound, disjoint two-field annulus independence, the dyadic nonlinear bootstrap and the no-fifth-channel geometric alternative have direct native records in this checkpoint when listed in the strict inventory. Per-file receipts, not source length or a diagnostic aggregate, determine strict status.

For a positive-time open crossing, or a negative-time closed crossing, activated sites only add that color. A new deterministic proof reconstructs the actual crossing after filling the activated balls from ordinary unmodified critical clusters of diameter at least the separation scale. Distinct balls, the two terminals, and all activation subsets use the same graph. The continuity module tests spatial incidence at the actual moving lattice ports, retaining their true one-mesh collar and excluding only equality at the chosen width. The nonlinear Poisson Feller and true empirical first-clock comparison are further separate source modules. Do not treat a file under draft/ as a passed module. The pipeline is meant to use the matched critical domain-cluster ensemble of Camia–Conijn–Kiss (arXiv:1507.01371, Theorem 7.1) together with the unmarked Garban–Pete–Schramm pivotal measure (arXiv:1008.1378, Theorem 4.3) on the same initial scaling configuration, not a hypothesis of convergence of the marked trajectory itself. Those external unmarked continuum assertions have NOT been natively derived here. There is no full R404 badge.


## Assumption-free finite marked approximations and cluster scores

The observed Poisson readout now covers bounded nonlinear functions of the critical datum and **all** sampled positions on every discrete count stratum, continuously including zero intensity; see `Dec23GPSCloudFeller`. This is a Feller theorem about the explicit Poisson-count/iid-position kernel, not weak convergence of the critical pivotal measure itself.

`local-core-split-identity.json` records byte-level identities of the common true-lattice arm, finite readout, risk and network primitives extracted from the older all-chart modules. Canonical compatibility wrappers and their new imports are included together to avoid duplicate declaration names; a source counts as independently re-elaborated only if its current exact source is in the direct inventory. The original source snapshot is the parent checkpoint, not a second compilation of every modified wrapper. The standalone protected physical central-pivot core and its reduced local importance consumer have both been strictly replayed.

The physical finite cluster geometry, per-count event and first-clock proof sources are preserved. In particular `PhysicalClusterBag` uses all large connected components of a finite **unmodified** lattice frame (quotiented as a compact set of compact sets), not input labels on independently sampled macroscopic pieces. Any source under `draft/` remains in progress. Neither marked trajectory convergence nor the ranked profile is asserted. The unmarked critical joint cluster / pivotal measure scaling law and its precise physical realization remain essential.

## Fixed-time clock and surgical transfer: current boundary

The exact physical `single_vs_painted_disk` compares the original one-hex toggle and the filled mesoscopic ball for either color and either switch state, preserving all outer-boundary connections when the four original arms are present and a fifth annular arm is absent. `physical_cluster_wire_limit` reads incidences from the genuine finite ensemble of old clusters rather than assuming a law for a new random domain with holes. `first_arrival_law` identifies the observed bits of one empirical Poisson space-time sampler with the actual retained-site exponential first clocks jointly at every finitely many test times; multiple arrivals at one site are not mistaken for independent bits in distinct time bins. The finite three-zone recurrence and localized two-pivot price use three true independent physical regions and the central activating clock. These are geometric, finite-measure, and finite-site results. No claim follows here of native critical joint-law convergence, full near-critical process convergence, or the complete ranked R404 result.

The earlier local-core-split slice-hash list specifically describes the immutable b5618579b6578d41354f5a58ca41ac3469330788 stage. Its ArmSeparation wrapper was subsequently refined by separating the finite cyclic order and the actual planar exterior winding; exact *current* source and dependency hashes of individual compiled units are in strict.json. The two shell-fee declarations were also separated verbatim to keep the arithmetic module off an expensive geometric import path.

## Fixed-pattern local-patch route (in progress)

Every actual negative switch can split the old open component. The proposed fixed-grid proof deletes the fired squares and reconstructs physical walks through overlapping local critical pieces, with whole macroscopic overlap children as edges (not set contacts). The CCK 7.1/8.2 external results concern only simply connected domains. A small rectangular patch meets at most one separated larger hole; the residual is star-shaped whenever nonempty. Parent identities use the mass of a macroscopic critical child, with the wrong parent charged to actual two-component BK crowding at all its sites and Fatou removing small collars. No multiply connected CCK theorem, ranked trajectory convergence, or numerical green badge is assumed. The literal receipt inventory distinguishes finished stages from staged proofs.


## Genuine pooled clocks, and an alternative layout of the physical bootstrap

The sources with individual direct receipts now include the same two independent physical exponential clocks over *all* requested observation times and the joint nonlinear Poisson sampler, along with the ordinary finite-port network and the signed marked five-arm price. Counting a candidate old switch requires all three independent events: an actual firing, the microscopic initial four arms, and a distinct fifth annular channel. The resulting explicit vanishing at every fixed protective radius appears in the receipt for Dec23GPSMarkedNoFifth, not as an assumption of convergence of switch networks.

A new source route removes the sharp moving-inner critical four-arm estimate: it retains the rooted d=2^(5/4) normalization and only c=2 in all other rows. At dyadic shell n the centered second-pivot gives one d^(-n); the other two zones have row-specific and annular normalizations. The shell ratio satisfies 4c/(d*u_i)≥sqrt(2)>1. At the outer endpoint its prefactor exactly recovers (4/d)^j. Truncating at the actual importance radius leaves a positive square-root gain, so the *same* clock R^(-3/4) works, without separately assuming ordinary quasi-multiplicativity. For fifth arms the weaker exponent 3/2 leaves a 1/4 gain. These analytic/physical joins are staged, not green unless their exact sources have their own native receipts. DGLZ's (1.6) fixed-inner and Lemma 2.6(3) upper powers are the ordinary unmarked priors, not native proofs of DGLZ.

Fixed square-grid assignment uses a regular small translation of assignment coordinates *after fixing* all outer circles. Thus a preassigned line is never claimed to have zero pivotal mass by diffuseness alone. The fixed, physically perforated board is addressed by ordinary local simply connected rectangles clipped by at most one larger rectangular hole. A positive-mass overlap child cannot belong to two limiting parents: its entire prelimit population is charged to a genuine two-component BK crowding event in each small collar. K-cell queries require one common component, not a family of unrelated pairwise connections. The additional owner/collar and patch modules are drafts when their own receipts are absent. We continue not to claim a native proof of the critical continuum laws, GPS trajectory, or ranked R404.

## Native fixed-pattern transfer additions

The literal annulus rim for GPS is centered at a *fixed* physical location before taking the mesh limit; site membership is tested using actual closed hexagons. The grid retention contains all full microscopic arm witnesses cofinally and never supposes an all-scale positive clock. A shared uniform per cell gives its Poisson bit from the unmarked cell mass even when that mass vanishes. The physical patch graph uses entire macroscopic overlap children so a boundary contact alone cannot connect two parents; all supplied component assignments are unmarked. The whole anomalous child population can be billed to a genuine two-component BK event. Apertures and terminal level sets are chosen at regular deterministic levels before decoding.
 
The new graph-ownership, empirical grid, two-exponent, guarded decoder, and paired-fire layers are only strict where listed in strict.json; all other source in draft is work in progress. The collision geometry pays two firing rates, two rooted four-arm factors and one rough exponent-one annulus; the small-separation bill is proportional to the square root of the relative separation. The proposed finite guard-table decoder tolerates true crossings versus buffered positive tests without asserting continuity of arbitrary exact quad indicators. No passing native proof of the original full G.P.S. trajectory or scored R404 profile is asserted here. No public ranking or main branch change.


## Signed-time zero and guarded finite reports (23 Dec, 11:53 UTC)

* The exact pooled conditional two-sign physical process and its measurable
  intensity formula now include the *whole closed* time window, including
  zero, repeated or coinciding observations, and an identically zero time
  window. Both atomless clock variables are treated separately.
* Short fixed microscopic-inner exponent 5/4 + moving-inner exponent 1
  are kept distinct. The mixed first/old/outer shell inequality and pure
  two-power row bootstrap are strictly checked; small-scale pair/fifth and
  omitted-window composition are still partial unless listed in the matching
  receipts. The cost of the fifth bad channel already vanishes with only
  weakened variable-inner polychromatic powers.
* Finite fixed rectangle and overlap patches meeting at most one larger
  erased square are star-shaped; their simply-connected property is verified.
  Matched unmarked whole child containment in each patch stabilizes under
  unique full-child ownership; mere boundary intersection is never enough.
  One common ordinary cluster hitting EVERY terminal has a genuine single
  connected graph witness on the deep physical patches. Indexed patch labels,
  area exclusion of competing owners, and two-sign weak closure are distinct
  steps, not all claimed as complete. The test decoder needs only buffered
  finite compatible boolean tables, not fixed unknown sharp-quad frontiers.
* Separate priors: Yao, arXiv:2104.01211, Thms 3.1–3.2 directly address
  subcritical open macroscopic supports wholly contained in a frame at mesh
  1/L(p); they do not assert unrestricted supercritical open components or a
  signed microscopic area law. Yao arXiv:2611.15209, Thms 1.2/1.5 concern
  oriented cluster-boundary loops, not areas. Neither external work is
  asserted natively ported. GPS's unmarked pivotal and critical fixed-area
  observables and CCK's critical support/area fields are distinct as before.

### Actual signed multi-terminal tests and fixed-hole graphs (12:10 UTC)

* Now strict: after rounding separated fired sites to occupied or deleted mesh boxes, the TRUE simultaneous one-component-all-terminals test is stable (including k > 2); this compares the original physical lattice switches to rounded masks on the no-extra-channel event. GPSNetwork.Overlap.matched_patch_table then constructs the finite graph report from matched ordinary critical macroscopic pieces in fixed simply connected patches AND their overlaps, without falsely equating different pairwise paths with one common component. Every label, limiting owner and gate read is tracked. Physical crowd counting and the matched-mesh whole-child population estimate are strict. Precise statuses of the remaining limit geometry are in strict.json, not inferred from source presence.
* True signed process tested against a k-tag aperture: new separate sources derive a single time-uniform exceptional-event bound on the ORIGINAL uniform marks. Expose one decisive site first, then choose far representatives on surviving connected annular circuits; no factor for witnesses or number of switch orders. Absolute error consists of the same single-site angular sum as for the metric trajectory plus k ordinary independent-annulus failure tails. This sandwiches a smaller and larger aperture; it does not assert continuity of an arbitrary sharp hard-disk test. Relative Harris refinement applies only when conditioning on an increasing TRUE physical success, not on the nonmonotone truncated rule.
* Yao 2104.01211 Thms 3.1–3.2 concern open SUBcritical support at the author's length scale. The standard-only Hausdorff-to-physical-gates projection does not promote that result to the other sign. Critical CCK matched supports assume simply connected physical domains. The independent physical-to-native critical micro-area, GPS, and DGLZ inputs remain explicitly distinct. This is not a full ranked badge.

### Ordinary unmarked readings, realized clocks and raw arm costs (12:28 UTC)

* Native additions include moving real observation times with zeros and repeats on the true heterogeneous signed cell clocks; the open Portmanteau bill ruling out a wrong second whole-child owner; Hausdorff continuity of a single unlabelled component hitting all the gates at a regular common aperture; and the true measured population of crowding sites. These do not postulate joint convergence of marked trajectories.
* The ordinary fixed-disk critical inputs needed by the fifth-channel risk have now been connected directly to all dyadic scales with distinct microscopic four-arm 5/4 and variable-inner estimates. The actual pair-fired disjoint zone estimate and raw three-zone counting sum are strict. The final normalized cutoff/separation error must still be checked in the exact combined chain, with status determined by source-matched receipts only.
* Increasing-arm protected terminal representatives may be chosen *after* exposing a decisive site; their actual physical circuits and the macroscopic diameter witnesses have now been checked. The positive conditional-Harris, full union-bound, and limiting aperture code continue separately.
* Independent parent-domain and child-domain discretizations in the critical CCK paper need not preserve intersections. The new buffered-atlas sources instead nest an independently meshed, narrower connector inside both parents. The physical deep walk supplies one large child; all reported edges give outer physical paths; this needs only the ordinary inner/outer mesh approximation with a positive margin. A canonical Borel graph read removes ambiguity in label order/choices on good records. Unchecked adapter sources are kept as drafts, not proof receipts.
* CCK arXiv:1507.01371 Lemma 4.18 proves probability convergence of a finite-frame pair linkage for two disjoint open piecewise-smooth terminals under critical quad coupling. Yao arXiv:2104.01211 Lemma 3.4 establishes its subcritical open version at the author's characteristic length. GPS arXiv:1309.0269 Lemma 2.5 gives signed one-arm continuity for piecewise-smooth topological annuli; its literal statement does not equate arbitrary rectangle-clipped pairs and annular arm events. These statements engage ordinary fields, not microscopic tagged conditional probabilities or areas.

## Frozen handoff: original mixed two-field recurrence and raw unmarked records (23 Dec)

Direct strict additions include the physical mixed-origin and nonlinear omission chain
(`GPSPlane.mixed_omitted_point_vanishes`), cofinal extended-mapping
theorem for genuine unmarked records (`GPSRead.weak_record_read` and corresponding
cofinal corollary; exact namespaces in source), positive fifth-channel geometry,
and the own-bit local factor and all-terminal signed budget. The omitted wildcard
bound uses fixed-micro mixed four exponent 5/4 and variable-inner exponent 1,
not a new signed-arm hypothesis. The separately native raw signed clock +
annular normalization aggregate continues to be identified by its immutable input.

For the next owner, do not claim a continuum signed trajectory from these alone.
Literal `TriangularShortcutPrimitiveDecisions` supplies whole-plane disks and
annular decision mismatch, at common regular radii, for genuine signed ordinary
quad convergence + real unit arm/circuit estimates + geometric arc straightening.
`TriangularShortcutWeakJoint` handles joint finite reads. The full original
`ShortcutArcStraightening` theorem is stronger than just an interior chart
of an accessible trimming; the licensed complete Schoenflies dependency has
not been restored as an axiom-free object here. `Dec23GPSOriginalWeakWindow`
combines actual nonlinear omission with former native metric supremum;
the memory-safe localization split is in source but its final composite has
not passed this freeze. `GPSBufferedAtlas`, the genuinely unmarked matched
parent/connector mesh-law join, disjoint chart buffers, unlabelled-record
measurability and permutation-lifting sources retain their explicit draft
status where not accompanied by exact direct receipts. No final weak marked
process or ranking badge is asserted. Do not warm the whole older cone
just to use the elementary components. The current productive route for
the macroscopic image is the finite joint disk-pair cylinder with cropped
whole-plane paths and regular signed-time state; do not confuse this with
separate marginal probabilities or Yao's subcritical-only open-cluster theorem.

## Replay inventory

Direct strict source at the normal `formalization/KiwiLean/R404/` paths. See `strict.json` for hashes of all exact source and dependency objects plus the compiler axiom traces.

- `KiwiLean.R404.Dec23GPSAbsoluteAnnuli`
- `KiwiLean.R404.Dec23GPSActivatedClocks`
- `KiwiLean.R404.Dec23GPSActualFeeDefinitions`
- `KiwiLean.R404.Dec23GPSActualFiniteFee`
- `KiwiLean.R404.Dec23GPSActualRowCount`
- `KiwiLean.R404.Dec23GPSAllSignedRead`
- `KiwiLean.R404.Dec23GPSAlmostCrossing`
- `KiwiLean.R404.Dec23GPSAngularRiskCore`
- `KiwiLean.R404.Dec23GPSAnnealedCutoffError`
- `KiwiLean.R404.Dec23GPSAnnealedCutoffRead`
- `KiwiLean.R404.Dec23GPSAnnealedPivotal`
- `KiwiLean.R404.Dec23GPSAnnularDiameter`
- `KiwiLean.R404.Dec23GPSAnnularPivots`
- `KiwiLean.R404.Dec23GPSArcBoundaryMatch`
- `KiwiLean.R404.Dec23GPSArcNearest`
- `KiwiLean.R404.Dec23GPSAreaCircle`
- `KiwiLean.R404.Dec23GPSArmBootstrap`
- `KiwiLean.R404.Dec23GPSArmSeparation`
- `KiwiLean.R404.Dec23GPSAtomicPivotalMean`
- `KiwiLean.R404.Dec23GPSBinnedKernel`
- `KiwiLean.R404.Dec23GPSBumpExpectation`
- `KiwiLean.R404.Dec23GPSCadlagMarks`
- `KiwiLean.R404.Dec23GPSCalibration`
- `KiwiLean.R404.Dec23GPSCanonicalPatchRead`
- `KiwiLean.R404.Dec23GPSCenteredDeveloping`
- `KiwiLean.R404.Dec23GPSCenteredRiskCore`
- `KiwiLean.R404.Dec23GPSCircuitAperture`
- `KiwiLean.R404.Dec23GPSCircuitTerminals`
- `KiwiLean.R404.Dec23GPSClockIntervals`
- `KiwiLean.R404.Dec23GPSClockLandingOrder`
- `KiwiLean.R404.Dec23GPSClockOppositeOrder`
- `KiwiLean.R404.Dec23GPSClosedCrossings`
- `KiwiLean.R404.Dec23GPSCloudEventLaw`
- `KiwiLean.R404.Dec23GPSCloudFeller`
- `KiwiLean.R404.Dec23GPSCloudSeparation`
- `KiwiLean.R404.Dec23GPSCloudStratum`
- `KiwiLean.R404.Dec23GPSClusterWireScore`
- `KiwiLean.R404.Dec23GPSCofinalCutoffs`
- `KiwiLean.R404.Dec23GPSCofinalRecordRead`
- `KiwiLean.R404.Dec23GPSCollisionPrice`
- `KiwiLean.R404.Dec23GPSCommonTerminalGraph`
- `KiwiLean.R404.Dec23GPSConditionalFirstClock`
- `KiwiLean.R404.Dec23GPSConditionalMarks`
- `KiwiLean.R404.Dec23GPSContinuityTimes`
- `KiwiLean.R404.Dec23GPSContinuousScales`
- `KiwiLean.R404.Dec23GPSContinuumStrip`
- `KiwiLean.R404.Dec23GPSCriticalStability`
- `KiwiLean.R404.Dec23GPSCycleFork`
- `KiwiLean.R404.Dec23GPSDyadicCount`
- `KiwiLean.R404.Dec23GPSDyadicPriceAlgebra`
- `KiwiLean.R404.Dec23GPSDyadicWeights`
- `KiwiLean.R404.Dec23GPSDyadicZones`
- `KiwiLean.R404.Dec23GPSEmpiricalClock`
- `KiwiLean.R404.Dec23GPSExteriorReplacement`
- `KiwiLean.R404.Dec23GPSExteriorStarWinding`
- `KiwiLean.R404.Dec23GPSFifthChannel`
- `KiwiLean.R404.Dec23GPSFifthChannelCost`
- `KiwiLean.R404.Dec23GPSFifthScaling`
- `KiwiLean.R404.Dec23GPSFifthWeakScaling`
- `KiwiLean.R404.Dec23GPSFiniteBallRead`
- `KiwiLean.R404.Dec23GPSFiniteFeeCost`
- `KiwiLean.R404.Dec23GPSFiniteFeeLens`
- `KiwiLean.R404.Dec23GPSFinitePatterns`
- `KiwiLean.R404.Dec23GPSFinitePoissonCloud`
- `KiwiLean.R404.Dec23GPSFiniteQuadGuards`
- `KiwiLean.R404.Dec23GPSFiniteReadCore`
- `KiwiLean.R404.Dec23GPSFiniteReadFrontier`
- `KiwiLean.R404.Dec23GPSFiniteRecurrence`
- `KiwiLean.R404.Dec23GPSFixedCellMass`
- `KiwiLean.R404.Dec23GPSFixedGridKeep`
- `KiwiLean.R404.Dec23GPSFixedPatchCover`
- `KiwiLean.R404.Dec23GPSFixedPatchDomains`
- `KiwiLean.R404.Dec23GPSFoldedClocks`
- `KiwiLean.R404.Dec23GPSFourAnnularChannels`
- `KiwiLean.R404.Dec23GPSFourFanGeometry`
- `KiwiLean.R404.Dec23GPSFourRays`
- `KiwiLean.R404.Dec23GPSFrozenCenterCore`
- `KiwiLean.R404.Dec23GPSGateRims`
- `KiwiLean.R404.Dec23GPSGateScores`
- `KiwiLean.R404.Dec23GPSGridClockKernel`
- `KiwiLean.R404.Dec23GPSGridFootprints`
- `KiwiLean.R404.Dec23GPSGuardDecoder`
- `KiwiLean.R404.Dec23GPSGuardedPatchWalk`
- `KiwiLean.R404.Dec23GPSHalfPowerScales`
- `KiwiLean.R404.Dec23GPSHausdorffPorts`
- `KiwiLean.R404.Dec23GPSHereditaryMetric`
- `KiwiLean.R404.Dec23GPSHereditaryState`
- `KiwiLean.R404.Dec23GPSHomogeneousZones`
- `KiwiLean.R404.Dec23GPSIndependentAnnuli`
- `KiwiLean.R404.Dec23GPSIndependentPhysicalClocks`
- `KiwiLean.R404.Dec23GPSIndexedPatchRead`
- `KiwiLean.R404.Dec23GPSJointClockReadout`
- `KiwiLean.R404.Dec23GPSLimitFromCutoffs`
- `KiwiLean.R404.Dec23GPSLiteralCircle`
- `KiwiLean.R404.Dec23GPSLocalActivation`
- `KiwiLean.R404.Dec23GPSLocalArmExposure`
- `KiwiLean.R404.Dec23GPSLocalBump`
- `KiwiLean.R404.Dec23GPSLocalCollar`
- `KiwiLean.R404.Dec23GPSLocalCyclicArms`
- `KiwiLean.R404.Dec23GPSLocalCylinders`
- `KiwiLean.R404.Dec23GPSLocalImportant`
- `KiwiLean.R404.Dec23GPSLocalPatchShape`
- `KiwiLean.R404.Dec23GPSLocalPivotArms`
- `KiwiLean.R404.Dec23GPSLocalSurgery`
- `KiwiLean.R404.Dec23GPSLocalTileCount`
- `KiwiLean.R404.Dec23GPSLocalTileFacts`
- `KiwiLean.R404.Dec23GPSLocalTilePath`
- `KiwiLean.R404.Dec23GPSLocalTubeFlip`
- `KiwiLean.R404.Dec23GPSMacroRadius`
- `KiwiLean.R404.Dec23GPSManyGateScore`
- `KiwiLean.R404.Dec23GPSManyTerminalSurgery`
- `KiwiLean.R404.Dec23GPSMarkedDyadic`
- `KiwiLean.R404.Dec23GPSMarkedFifthPrice`
- `KiwiLean.R404.Dec23GPSMarkedNoFifth`
- `KiwiLean.R404.Dec23GPSMarkedPathLaw`
- `KiwiLean.R404.Dec23GPSMarkedWeakFifth`
- `KiwiLean.R404.Dec23GPSMatchedOwners`
- `KiwiLean.R404.Dec23GPSMesoscopicSwitch`
- `KiwiLean.R404.Dec23GPSMixedAlgebra`
- `KiwiLean.R404.Dec23GPSMixedEnergy`
- `KiwiLean.R404.Dec23GPSMixedOmission`
- `KiwiLean.R404.Dec23GPSMixedOrigin`
- `KiwiLean.R404.Dec23GPSMixedRecurrence`
- `KiwiLean.R404.Dec23GPSMixedShell`
- `KiwiLean.R404.Dec23GPSMonotoneBalls`
- `KiwiLean.R404.Dec23GPSMonotoneChains`
- `KiwiLean.R404.Dec23GPSMonotoneCutoff`
- `KiwiLean.R404.Dec23GPSMovingCellClocks`
- `KiwiLean.R404.Dec23GPSMovingSkeleton`
- `KiwiLean.R404.Dec23GPSMovingTime`
- `KiwiLean.R404.Dec23GPSMultiSwitch`
- `KiwiLean.R404.Dec23GPSMultiTimeClocks`
- `KiwiLean.R404.Dec23GPSNetworkSyntax`
- `KiwiLean.R404.Dec23GPSObservedPoissonCloud`
- `KiwiLean.R404.Dec23GPSOccupiedHexBags`
- `KiwiLean.R404.Dec23GPSOriginRiskShells`
- `KiwiLean.R404.Dec23GPSOverlapGraph`
- `KiwiLean.R404.Dec23GPSOwnBitCore`
- `KiwiLean.R404.Dec23GPSOwnerAssignment`
- `KiwiLean.R404.Dec23GPSOwnerCollar`
- `KiwiLean.R404.Dec23GPSOwnerGraph`
- `KiwiLean.R404.Dec23GPSOwnerMeshScale`
- `KiwiLean.R404.Dec23GPSOwnerOpenPrice`
- `KiwiLean.R404.Dec23GPSOwnerStability`
- `KiwiLean.R404.Dec23GPSPairFirePrice`
- `KiwiLean.R404.Dec23GPSPatchLabelKernel`
- `KiwiLean.R404.Dec23GPSPhysicalClockArms`
- `KiwiLean.R404.Dec23GPSPhysicalClusterBag`
- `KiwiLean.R404.Dec23GPSPhysicalCox`
- `KiwiLean.R404.Dec23GPSPhysicalCrowdPopulation`
- `KiwiLean.R404.Dec23GPSPhysicalCutoffError`
- `KiwiLean.R404.Dec23GPSPhysicalDGLZCost`
- `KiwiLean.R404.Dec23GPSPhysicalDilation`
- `KiwiLean.R404.Dec23GPSPhysicalGuardMetric`
- `KiwiLean.R404.Dec23GPSPhysicalNetwork`
- `KiwiLean.R404.Dec23GPSPhysicalParentCharge`
- `KiwiLean.R404.Dec23GPSPhysicalPivotExtraction`
- `KiwiLean.R404.Dec23GPSPhysicalPivotalLaplace`
- `KiwiLean.R404.Dec23GPSPhysicalQuadEncoding`
- `KiwiLean.R404.Dec23GPSPhysicalSkeleton`
- `KiwiLean.R404.Dec23GPSPhysicalSpaceTime`
- `KiwiLean.R404.Dec23GPSPhysicalWeakFifth`
- `KiwiLean.R404.Dec23GPSPivotalThinning`
- `KiwiLean.R404.Dec23GPSPoissonCutoff`
- `KiwiLean.R404.Dec23GPSPoissonOccupancy`
- `KiwiLean.R404.Dec23GPSPoissonVoid`
- `KiwiLean.R404.Dec23GPSPooledSigns`
- `KiwiLean.R404.Dec23GPSPositivePatterns`
- `KiwiLean.R404.Dec23GPSPowerRate`
- `KiwiLean.R404.Dec23GPSProductLayers`
- `KiwiLean.R404.Dec23GPSProtectedFailure`
- `KiwiLean.R404.Dec23GPSProtectedPhysicalArms`
- `KiwiLean.R404.Dec23GPSProtectedTerminalRisk`
- `KiwiLean.R404.Dec23GPSProtectedTerminals`
- `KiwiLean.R404.Dec23GPSQuadAction`
- `KiwiLean.R404.Dec23GPSQuadColoredState`
- `KiwiLean.R404.Dec23GPSQuadComparison`
- `KiwiLean.R404.Dec23GPSQuadLawFromCrossings`
- `KiwiLean.R404.Dec23GPSQuadParameters`
- `KiwiLean.R404.Dec23GPSQuadPredecessors`
- `KiwiLean.R404.Dec23GPSQuadRusso`
- `KiwiLean.R404.Dec23GPSQuadTiling`
- `KiwiLean.R404.Dec23GPSReferenceSigns`
- `KiwiLean.R404.Dec23GPSRegularGrid`
- `KiwiLean.R404.Dec23GPSRoundCoordinates`
- `KiwiLean.R404.Dec23GPSRoundedSurgery`
- `KiwiLean.R404.Dec23GPSRowBase`
- `KiwiLean.R404.Dec23GPSScaledMeasureLaplace`
- `KiwiLean.R404.Dec23GPSSecondPivot`
- `KiwiLean.R404.Dec23GPSSharpRate`
- `KiwiLean.R404.Dec23GPSShiftedGridKeep`
- `KiwiLean.R404.Dec23GPSSignedCloudRead`
- `KiwiLean.R404.Dec23GPSSignedCutoffDriver`
- `KiwiLean.R404.Dec23GPSSignedUnmarkedDriver`
- `KiwiLean.R404.Dec23GPSSignedWindowCore`
- `KiwiLean.R404.Dec23GPSSingleAngularCost`
- `KiwiLean.R404.Dec23GPSSiteToGrid`
- `KiwiLean.R404.Dec23GPSSpaceTimeLift`
- `KiwiLean.R404.Dec23GPSSpaceTimePoisson`
- `KiwiLean.R404.Dec23GPSStarSectors`
- `KiwiLean.R404.Dec23GPSStateAction`
- `KiwiLean.R404.Dec23GPSStaticMixedWord`
- `KiwiLean.R404.Dec23GPSTwoPowerBootstrap`
- `KiwiLean.R404.Dec23GPSTwoSidedClocks`
- `KiwiLean.R404.Dec23GPSUncoloredPivotalDriver`
- `KiwiLean.R404.Dec23GPSUniformClock`
- `KiwiLean.R404.Dec23GPSUniformMarks`
- `KiwiLean.R404.Dec23GPSUniformPoisson`
- `KiwiLean.R404.Dec23GPSUnmarkedSupportRecords`
- `KiwiLean.R404.Dec23GPSUnmarkedWordClip`
- `KiwiLean.R404.Dec23GPSUnstablePivot`
- `KiwiLean.R404.Dec23GPSUnstablePivotCost`
- `KiwiLean.R404.Dec23GPSViewCommonGraph`
- `KiwiLean.R404.Dec23GPSWildcardAnnulus`
- `KiwiLean.R404.Dec23GPSWildcardCore`
- `KiwiLean.R404.Dec23GPSWrongParentBudget`
- `KiwiLean.R404.Dec23GPSZeroClock`

The fully literal incumbent signature extraction and exact adapter bodies are separately saved under `formalization/optional/r404-gps-signature-replay`, with byte offsets and SHA-256 values in `signature-identity.json`. These draft adapter sources count as checked only when accompanied by an explicit matching signature receipt.

The optional variant is in `formalization/optional/r404-gps-clock-refactor`. The two clock modules have unchanged entire nonimport bodies. Five variant modules passed; the accompanying three modified legacy reexports (PeelGauge, PeelConvex, TriangularCylinderHarris) describe a proposed coherent import refactor and are NOT counted as freshly replayed. Full-rank-facing / physical compatibility and obstruction files in `draft/` are explicit, not marked verified. No `sorry` or custom axiom has been used to check any claim in the receipt. No completed R404 badge is asserted.
