# Second scout: open problems one step from a full solution

*AI-generated research draft. It has not been peer reviewed. Nothing here is a proof.*

**How this was made (22 December 2026).** File lists of all assigned folders; titles, abstracts and "not proved / limits" text of their notes; the limits phrases of all geometry notes, and the openings of about 75 of them. No proof was rechecked, so "proved" always means "the note claims a proof". Every chance is a guess. One random-complexes note in `topology/` was skipped as out of scope.

Note paths are relative to `research/major-open-problems-2026-12-16/`.

**Bottom line.** The assigned folders hold few single-gap targets: most notes there answer their question fully or only give criteria. Only target 1 looks as good as the first scout's best entries. Two findings need no proof agent:

- **Adaricheva et al., Question 1 may already be settled in full by files in this repository** (first entry of "Do not assign").
- The equality claim in Theorem 22 of Lassak's survey, the subject of its Problem 8, looks wrong as printed (see the Lassak entries there).

**Pre-check.** For each listed target: a web search, arXiv, Zenodo's own search, zbMATH Open, OpenAlex and hexagonmath.org's own query interface. These were title-word searches. Lists of citing papers were read only for target 1. An empty result is weak evidence, especially for old papers with unusual wording. Crossref was not used.

---

## Worth an agent

### 1. Lassak's survey, Problem 5: the largest perimeter of a reduced spherical polygon

**Area** spherical convexity. **Chance (guess)** medium to high.

- **Source.** M. Lassak, *Spherical geometry: a survey on width and thickness of convex bodies*, [arXiv:2012.13652v3](https://arxiv.org/abs/2012.13652), Problem 5, p. 24; first posed in his *Reduced spherical polygons*, Colloq. Math. 138 (2015). "Is it true that the perimeter of every reduced spherical polygon of thickness below π/2 is less than or equal to that of the regular spherical triangle of the same thickness? Is the maximum value attained only for this regular spherical triangle?"
- **Known.** The third question of Problem 5 (the regular n-gon has the least perimeter) is proved in Liu–Chang, [arXiv:2204.06317](https://arxiv.org/abs/2204.06317) (Rocky Mountain J. Math. 56 (2026), 727). Thickness exactly π/2 is Chang–Liu–Su, Results Math. 2020. No note in this repository treats the spherical maximum. The nearest are the hyperbolic notes `geometry/lassak-sagmeister-ordinary-hyperbolic-polygons-*`.
- **Missing piece.** Exactly the two quoted questions. Closing them finishes Problem 5.
- **Why closable.** Liu–Chang Lemma 3.1 writes the perimeter as 2ΣF(φ_i) with F convex and increasing, φ_i being the angle at the i-th crossing point. Convexity gave them the minimum. For the maximum, the φ_i must be bounded from above.
- **Method.** Find the exact constraint on Σφ_i. In the plane it is π; on the sphere it is larger by an area term. Combine it with an upper bound for each φ_i (survey Corollary 11 bounds the related angles by π/6 plus the excess), then use convexity. Alternatively, deform a pentagon to a triangle by merging vertices and show that the perimeter increases.
- **Numerical hint, weak.** Random reduced pentagons and heptagons of thickness 6°, 29° and 57° all had perimeter below the triangle's: largest ratio 0.977 in 136 samples, only 9 of them heptagons. The run timed out before reaching 74° and 86°. The sampling does not search for the maximum, so test degenerate shapes and thickness near 90° first.
- **Watch out.** In the hyperbolic plane the extremizers reverse at large width, so the spherical proof must use the sign of the curvature.
- **Pre-check: not found.** Two web searches this session and two earlier; arXiv, Zenodo, zbMATH and OpenAlex for "reduced spherical polygons", "reduced spherical perimeter", "Lassak spherical convex"; hexagon for "reduced spherical", "spherical polygon perimeter", "Lassak". Titles citing the 2015 paper, the survey and the 2020 paper (OpenAlex) were read. **Not checked:** the journal version of Liu–Chang, and the contents of "Extremal problems for spherical convex polygons" (Arch. Math. 2022) and "Diameter and circumradius of reduced spherical polygons" (2023). The agent should open these first.

### 2. Michael's nowhere-zero selection problem

**Area** topology / functional analysis. **Chance (guess)** medium.

- **Note.** `topology/michael-nowhere-zero-constant-codimension.md`
- **Source.** E. Michael, *Some problems*, in *Open Problems in Topology* (1990), Question 3.2 / Problem 395, pp. 275–276; restated as Question 32 (p. 37) in V. Gutev, *Selections and higher separation axioms* (2020). As the note reports it: does every lower semicontinuous field of closed linear subspaces of deficiency one, or of finite deficiency, in an infinite-dimensional Banach space have a continuous nowhere-zero selection?
- **Proved in the note.** Yes over every paracompact Hausdorff base when the Banach space is separable and the codimension is a constant k.
- **Missing piece (quote).** "It makes no claim for varying finite codimensions or nonseparable targets."
- **Why closable.** The deficiency-one clause lacks only nonseparable targets. The proof uses a countable family of transverse k-dimensional spaces taken from a dense set; metric spaces have σ-discrete bases that can often replace a countable one.
- **Method.** (a) Replace the countable charts by σ-discrete, locally finite ones, or reduce to a separable subspace on which the field stays infinite-dimensional. (b) For varying codimension, stratify by codimension and extend stratum by stratum. Lower semicontinuity makes the sets {codimension ≤ k} open or closed; check which.
- **Watch out.** Read the printed wording first; I took it from the note. Part (b) is needed for the finite-deficiency clause, and a counterexample there is possible.
- **Pre-check: not found.** Two web searches; the four databases for "nowhere-zero selection", "lower semicontinuous selection nonzero Banach", "continuous selections finite codimension"; hexagon for "selection semicontinuous", "nowhere zero selection", "paracompact". The site topologybyexample.com lists the general problem as open according to the note; I could not confirm this on the page.

### 3. Grünbaum's octagon question for symmetric Jordan curves

**Area** plane topology. **Chance (guess)** low to medium.

- **Note.** `geometry/grunbaum-octagon-ordered-jordan-alternative.md`
- **Source.** Grünbaum's remark to problem K17 in V. Klee's 1960 collection *Unsolved Problems in Intuitive Geometry*, p. 48: "Must a centrally symmetric Jordan curve contain the vertices of an affine-regular octagon?" (wording checked in the scan).
- **Proved in the note.** Every such curve contains a concentric affine-regular octagon, or eight distinct collinear points that are its rank-one linear image. A true octagon exists for an open dense set of symmetric curves, for curves meeting each ray from the centre at most three times, and when the largest and smallest radius on each ray differ by a factor at most 1+√2.
- **Missing piece (quote).** "No full octagon claim is made when the eight distinct collinear points can occur."
- **Why closable.** One degenerate configuration is left, and it needs a curve that winds back several times along one line.
- **Method.** Show that the rank-one solutions contribute an even count, or that a rank-one solution on such a curve forces a second, genuine one. Smooth curves may be a first step. A counterexample would also settle the question: try a curve oscillating strongly along one axis.
- **Watch out.** Passing from generic to all curves by limits is the step that fails in square-peg problems. The answer may be no.
- **Pre-check: not found.** One web search; the four databases for "affine regular octagon inscribed Jordan", "Grünbaum octagon symmetric", "inscribed affine-regular polygon symmetric curve"; hexagon for "octagon", "inscribed Jordan", "affine-regular octagon" (the hits read were about vertex index and centring, not Jordan curves).

### 4. Griesmer's thinning problem in groups of bounded exponent

**Area** dynamics / harmonic analysis. **Chance (guess)** low to medium.

- **Notes.** `dynamics/bohr-unbounded-torsion.md`, `dynamics/bohr-nontorsion.md`, `dynamics/bohr-dense-four.md`
- **Source.** J. Griesmer, [arXiv:2108.02190](https://arxiv.org/abs/2108.02190), §6, p. 17 (Monatsh. Math. 2022). Problem 6.1: "Prove or disprove: there is a set S ⊆ Z which is dense in the Bohr topology of Z such that if S′ ⊆ S is also dense in the Bohr topology, then for all m ∈ Z, S′ − m is a set of chromatic recurrence." Then: "The variants of these problems where Z is replaced by another countable abelian group are equally interesting."
- **Proved in the notes.** No such set exists in any countable abelian group that is nontorsion or has unbounded exponent: every Bohr-dense set can be thinned to a Bohr-dense set with finite chromatic number.
- **Missing piece (quote).** "Bounded-exponent groups are not covered."
- **Why closable.** One class of groups is left, for example infinite sums of copies of Z/p. Bohr sets there are finite-index subgroups, so the problem becomes finite combinatorics in vector spaces over F_p.
- **Watch out.** A negative answer would also produce a Bohr recurrent set that is not chromatically recurrent, which is Katznelson's question for that group. Circle rotations are not available, so a new idea is needed. §5 of the paper gives a candidate set in F_2^ω.
- **Method.** Look for finite sets in F_p^n that meet every subspace of codimension at most d while their Cayley graphs have bounded chromatic number, then combine them in disjoint coordinate blocks. Alternatively, prove the opposite for p = 2.
- **Pre-check: flagged.** The integer case is a very active area: Hexagon 2612.01885 and 2612.02592 (December 2026), arXiv:2603.05490, arXiv:2603.11376, arXiv:2511.21680. Nothing found on bounded exponent: one web search; the four databases for "Bohr recurrence chromatic Cayley", "subset Bohr dense recurrence groups", "cubelike graph chromatic"; hexagon for "Katznelson", "Bohr recurrence", "Bohr abelian chromatic". Recheck on the day of any claim.

---

## Listed, but not first choice

### 5. Meunier's conjecture for 3-stable Kneser graphs, odd surplus

- **Note** `topology/meunier-three-even.md`. **Source** F. Meunier (J. Combin. Theory Ser. A, 2011): the chromatic number of the s-stable Kneser graph is n − sk + s. **Chance (guess)** low to medium.
- **Proved** s = 3 and n = 3k + t with t even. **Missing (quote)** "No lower bound for odd t beyond previous work is asserted here."
- **Limits** Closing this settles s = 3 only, not the printed conjecture. It is graph colouring by topology, close to the excluded area.
- **Pre-check: flagged.** [arXiv:2607.12912](https://arxiv.org/abs/2607.12912) has s = 3 for large n; also arXiv:2610.17884 and Zenodo 24536120. One web search; the databases and hexagon for "stable Kneser", "Meunier".

### 6. Rolewicz (1966): four plane norms with no common three-dimensional host

- **Notes** `geometry/rolewicz-four-compatible-plane-norms.md`, `geometry/rolewicz-four-plane-local-norm-embedding.md`. **Source** Álvarez Paiva, [MathOverflow 153824](https://mathoverflow.net/questions/153824/an-open-problem-in-convex-geometry), after Rolewicz. **Chance (guess)** low to medium.
- **Proved** The circle, square, hexagon and octagon fit in one body; so do any four nearly Euclidean norms. **Missing (quote)** "These statements do not answer the main existence question for arbitrary four prescribed shapes."
- **Method** Look for four polygons that fail, by a finite linear-programming obstruction; or prove that four always fit, using planes through a common axis.
- **Pre-check: not found.** One web search; the databases for "Rolewicz central sections normed", "Rolewicz isometric universal", "central sections norms compatible planes"; hexagon for "Rolewicz".

### 7. Klee's K22 for plane sections of polytopes, N divisible by three

- **Note** `geometry/klee-universal-polygon-star-sections.md`. **Source** V. Klee, K22 (1960), p. 56. **Chance (guess)** low to medium.
- **Proved** The least dimension of a polytope having every convex N-gon as an affine plane section lies between ⌈2N/3⌉ and ⌈(2N+1)/3⌉, so it is known unless 3 divides N, and also for N = 6. **Missing (quote)** "this note leaves the one-dimensional gap when N≥9 is a multiple of three."
- **Limits** K22 also asks about higher-dimensional sections, so this closes the planar polytope part only.
- **Method** Extend the N = 6 construction to N = 9, or find a parity obstruction.
- **Pre-check: not found.** One web search; the databases for "universal polygon sections polytope", "Klee polyhedral sections convex bodies"; hexagon for "universal polytope", "Klee section". Lindenstrauss's 1966 notes on Klee's paper were not read.

### 8. Larman (2009): a topological K_{d+1} in every extreme 1-skeleton

- **Note** `geometry/larman-skeleton-smooth-cap-conical-corner.md`. **Source** D. Larman, *The skeleta of convex bodies*, Banach Center Publ. 84 (2009), pp. 57–59. **Chance (guess)** low.
- **Proved** Yes if the body has a C¹ patch containing an exposed point, or a suitable polyhedral corner; dimension three was known. **Missing (quote)** "not a claim for arbitrary convex bodies."
- **Pre-check: not found.** One web search; the databases for "skeleton convex body Larman"; hexagon for "skeleton convex body".

### 9. Lassak (2003): a plane projection of diameter at most √2 times the width

- **Note** `geometry/lassak-reduced-body-planar-projection-golden-ratio.md`. **Source** M. Lassak, Arch. Math. 80 (2003), p. 559. **Chance (guess)** low to medium.
- **Proved** The factor (1+√5)/2 in every dimension, and √2 when the minimum-width normals can be consistently oriented. **Missing (quote)** "not a proof of √2 in the remaining cases."
- **Method** Study the smallest non-orientable case: three pairwise far-apart normals in dimension three.
- **Pre-check: not found.** One web search (nearby but different: arXiv:2606.28612, arXiv:2612.11865); the databases for "reduced body projection width"; hexagon for "reduced body projection".

### 10. Bianchi's cross covariogram problem in the plane

- **Note** `geometry/bianchi-planar-cross-covariogram-c2.md`. **Source** G. Bianchi, Problem 3 of his covariogram papers ([arXiv:0805.1805](https://arxiv.org/abs/0805.1805) treats polygons). **Chance (guess)** low.
- **Proved** Uniqueness among pairs with C² boundary and positive curvature. **Missing (quote)** "No uniqueness against arbitrary competitor pairs is asserted." Nonsmooth bodies are also open, so there are two gaps.
- **Pre-check: flagged.** arXiv:2508.03887 and Hexagon 2611.00679 are close (one body instead of two). One web search; the databases and hexagon for "cross covariogram", "covariogram".

---

## Do not assign

**Settled, or apparently settled, inside this repository**

- **Adaricheva et al., Question 1** (smallest size *and* smallest convex dimension of a convex geometry not representable by plane ellipses).
  - *Size:* `research/opus-research/ellipse6/PROOF.md` gives 7, with a referee report.
  - *Convex dimension:* `geometry/adaricheva-kincses-ellipsoid-convex-dimension-threshold.md` gives 4. Its negative half rests on a very recent preprint by Goel ([Hexagon 2612.00626](https://hexagonmath.org/abs/2612.00626v1), also Zenodo 24910679).
  - `ellipse6/PROOF.md` says the dimension half is "not addressed here", and its referee report calls that half open; neither cites the other note. **Suggested action:** have a referee check the dimension note and the Goel input, then link the two. No new proof is needed.
- **Lassak's survey, Problems 1, 2, 6, 7, 9, 10, 11:** covered by repository notes or known results. Problem 11 is true on the 2-sphere and false in higher dimensions according to the notes.

**Settled elsewhere**

- **Lassak's survey, Problems 3 and 8, and the minimum part of Problem 5:** Liu–Chang, arXiv:2204.06317; see also Musielak 2023 (doi 10.1007/s12215-023-00899-z). My side check: at thickness 45° the printed bound of Theorem 22 gives 60°, while the regular triangle has side 50.18°, so the bound is not attained there.
- **Lassak's survey, Problem 4:** Lassak, arXiv:2509.12427, assuming that the projections of the vertices fall inside the opposite sides.
- **Fox's trapezoidal conjecture for alternating closed 3-braids:** full version claimed in Zenodo 25188558 (14 December 2026).
- **Convergence in shape of Steiner symmetrizations** (Bianchi–Burchard–Gronchi–Volčič, Problem 6.2): arXiv:2611.21167 for convex bodies, Zenodo 25069496 for measurable sets, and the repository note `geometry/steiner-compact-shape-moments-and-lift.md` for compact sets.
- **Loewner / Grünbaum centroid sections, unrestricted:** arXiv:2606.19865.
- **Goaoc's Conjecture 4:** Zenodo 23127955.
- **Katznelson's question for the integers:** Hexagon 2612.01885 and 2612.02592 (negative).
- **Kalantzopoulos–Saroglou j-Santaló conjecture:** refuted; only a refinement for even j is left.

I read these outside papers only in part or by abstract, and verified none of them.

---

## Near misses

- **Barba et al., Conjecture 1** (`geometry/barba-centered-simplex-odd-prime-power.md`): infinitely many dimensions remain, and it may fail there. Not pre-checked.
- **Schneider, AIM 2007, Problem 14(a):** only constant-width and local cases done.
- **Kuperberg's cross-polytope cover in dimension 4:** only cubic support terms and small perturbations.
- **Armstrong's question on constant width with all geodesics closed:** local, finite-harmonic rigidity only.
- **Zamfirescu's three farthest points:** a nonempty open set settles Conjecture 1; Conjecture 2 is a different problem.
- **Oren–Pak–Pinchasi odd area:** interval products only; the disk is untouched.
- **Edmonds's centre conjecture:** lower bound on the number of centres only.
- **Ou–Pan constant k-width:** large even k only, with no explicit threshold.
- **Martini–Mustafaev–Zarbaliev cylinders:** large even dimensions only.
- **Mecke–Thomas:** nondivisible codimension at least 3 remains.
- **Tabachnikov's hyperbolic outer billiards:** small tables only.
- **Boyle's strong shift equivalence over the nonnegative reals:** eventual rank two only.
- **Laugesen–Siudeja Neumann heat trace:** late times only.
- **Payne's index shift:** round shells only.
- **Ivrii's conjecture:** quasianalytic boundaries only.
- **Rényi's conjecture on derivatives:** finite-order outer functions only.
- **Makai–Martini 2^(d−k) bound:** codimension two only.
- **Dol'nikov-type Conjecture 1.5:** affine-regular difference body only.
- **Brandenberg et al., Open Question 3.1:** a contact criterion only.
- **Banach's product problem:** false for four factors; the nonseparable three-factor case is open.
- **Weil's classification of twice-iterated projection bodies:** smooth factors remain.
- **Santaló's area–perimeter–diameter diagram:** one endpoint of the lower arc only.
- **Bonnesen in dimension three:** local results only.
- **Auerbach projective sections:** odd k in small codimension remains.
- **Ghomi's unit-width problem:** a gap theorem only.
- **Boroński's pseudo-solenoids, Adler's conjugacy question, Croft–Falconer–Guy weighted Crofton:** the general case remains, with no single gap.
- **Logic notes** (Cherlin–Latka density, permutation joint embedding, Abraham–Bonnet–Kubiś second problem): no single gap.
- **Functional analysis, harmonic analysis, geometric measure theory, optimal transport, and most operator theory and PDE notes:** nothing with a single gap.
