# Scout 5: open problems found through problem collections

*AI-generated triage list, 23 December 2026. Not peer reviewed. Nothing is proved here. "Lead" means an idea that has not been carried out; numerical remarks are experiments, not proofs.*

## How this was made

1. A script read every note in the 21 allowed folders of `research/major-open-problems-2026-12-16/` (2,388 notes), extracted titles, source sentences, links and limitation sentences, and clustered the notes by cited source. The excluded folders were not scanned.
2. The collections that are freely readable were opened. For each one, noted problems were tabulated and the remaining problems were read for neighbours of solved ones.
3. Candidates were searched on arXiv, Zenodo, OpenAlex and zbMATH Open (scripts, two queries each), plus a general web search and a web search restricted to hexagonmath.org. That site's `/search` page was never queried. For four collections the list of citing works in OpenAlex was also read (Maz'ya 2018; Hayman–Lingham; Valentine 1953; Klee 1960). This removed roughly 40 problems that a table of notes alone would have suggested.

**Limits of the pre-check.** Keyword searches on Zenodo, OpenAlex and zbMATH often returned unrelated papers, so "nothing found" is weak evidence. Every prover should repeat the search. Note paths below are relative to `research/major-open-problems-2026-12-16/`.

**Main observation.** Between September and 19 December 2026 the Barker–Larman question (are bodies with constant sections tangent to an inner ball balls?) was answered negatively in dimension 3 (Hexagon preprint) and dimension 4 ([arXiv:2612.32525](https://arxiv.org/abs/2612.32525)). Both proofs are unrefereed. Their method, bifurcation from a ball at an isolated resonance followed by a Newton/KAM iteration, appears to apply to two unsolved neighbours on the same list. These are targets 1 and 2.

---

## Worth an agent (ranked)

### 1. Ryabogin–Yaskin–Zvavitch, Questions 19 and 20: equal sections at distance t on both sides

- **Statement** ([survey, p. 9](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=9)): "Question 19. Let K be convex body in Rⁿ containing the Euclidean ball of radius t > 0 in its interior. Suppose that A_{K,ξ}(t) = A_{K,ξ}(−t) for every ξ ∈ S^{n−1}. Is K origin symmetric?" Question 20 is the equivalent form: every slab of width 2t centred at the origin has maximal volume among its parallel translates.
- **Repository:** Questions 1, 4, 5, 6 and 17 of the list are done. `geometry/aguilar-ayala-jeronimo-morales-equal-parallel-tangent-chords-not-symmetric.md` proves the planar analogue in which the inner body may vary.
- **Missing piece (quoted):** "This construction allows the inner body to vary and does not settle Ryabogin–Yaskin–Zvavitch, Question 19, the related question with a prescribed inner Euclidean ball."
- **Lead.** For a body of revolution near the unit ball in R³, the linearised condition multiplies the odd harmonic of degree k by the Legendre value P_k(t). At t = √(3/5), P₃(t) = 0. A modular check found no other odd k ≤ 20,000 with P_k(t) = 0. The size of |P_k(t)|·k^{3/2} stayed above 0.077 in floating point for odd 5 ≤ k ≤ 20,000, so the small divisors look mild. The angle is an irrational multiple of π, since cos 2θ = 1/5. The even part of the body and t are free parameters, which gives more room than in the Barker–Larman case.
- **First step.** Prove that degree 3 is the only odd resonance at t = √(3/5) (large k by asymptotics with a lower bound for linear forms in logarithms, small k exactly). Then compute the cubic coefficient of the bifurcation and copy the Newton scheme from the preprints named below. Fallbacks: the plane (n = 2), or a computer-assisted a posteriori theorem as in arXiv:2612.32525.
- **Chance:** medium to high for a counterexample. Risk: the authors of the neighbouring results could do this at any time, so assign it first.
- **Pre-check (23 Dec).** Web: "convex body containing ball radius t, sections at distance t in directions ξ and −ξ equal volume…", and "equal areas of parallel sections at height t and −t… bifurcation odd Legendre". Hexagon-restricted: two searches. The full texts of [arXiv:2610.10229](https://arxiv.org/abs/2610.10229), [2609.10257](https://arxiv.org/abs/2609.10257), [2612.32525](https://arxiv.org/abs/2612.32525) and [2603.00002](https://arxiv.org/abs/2603.00002) were searched by keyword. No answer to Question 19 was found. Scripts (arXiv, Zenodo, OpenAlex, zbMATH): only Yaskin–Yaskina, *Thick sections of convex bodies* (Adv. Appl. Math. 71 (2015)); read its text, which could not be opened here, before starting.
- **Method sources:** arXiv:2612.32525; Hexagon [2610.00629](https://hexagonmath.org/2610.00629v1) (symmetric floating bodies, all d ≥ 3, same scheme); the Hexagon Barker–Larman preprint in dimension 3 (seen only in a search listing, identifier not found).

### 2. Ryabogin–Yaskin–Zvavitch, Question 9: slabs ("thick sections")

- **Statement** ([survey, p. 6](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=6)): "Question 9. Let K and L be origin-symmetric convex bodies in Rⁿ that contain the Euclidean ball of radius t in their interiors. Suppose that for some i (1 ≤ i ≤ n) V_i(K ∩ S_t(ξ)) = V_i(L ∩ S_t(ξ)), ∀ξ ∈ S^{n−1}. Is it true that K = L?" Here S_t(ξ) = {|⟨x,ξ⟩| ≤ t}.
- **Repository:** no note.
- **Missing piece (from the literature).** Yaskin and Yaskina proved uniqueness for polytopes, and arXiv:2603.00002 (v2, July 2026) treats polygons with more general inner sets. The general case is still called a conjecture there.
- **Lead.** Take i = n = 3, L a ball and K a body of revolution. The multiplier for even degree k is proportional to ∫₀ᵗ P_k, that is, to P_{k+1}(t) − P_{k−1}(t). It vanishes for k = 4 at t = √(3/7). A modular check found no other even k ≤ 20,000 with a zero there. Again cos 2θ = −1/7 makes the angle irrational. A non-ball with the slab volumes of a ball would answer the question negatively for i = n = 3.
- **First step.** The same as for target 1; one agent could treat both, since only the multiplier changes.
- **Chance:** medium to high. **Risk:** as for target 1.
- **Pre-check.** Web: "origin-symmetric convex bodies equal slab volumes… counterexample 2025 2026" and "Thick sections of convex bodies". Restricted to hexagonmath.org, zenodo.org and arxiv.org: "convex body slabs of width 2t constant volume… small divisors". Scripts: Yaskin–Yaskina 2015 only. Only the partial results above were found.

### 3. Klee K13 (Valentine): unique minimal convex sets of visibility

- **Statement** ([Klee, printed p. 37](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=41)): "Suppose X is a compact subset of Eⁿ such that each point of X lies in a unique minimal convex set of visibility. Must X include a point of visibility?" (A set of visibility V ⊂ X is one such that each point of X is visible from some point of V. A point of visibility sees all of X.)
- **Repository:** no note on K13. Neighbours done: K17, K18(ii), K18(iii), K19 (first problem) and K22 of the same list, and Valentine's m-convex sets in R³ (`geometry/calvert-valentine-three-dimensional-intersection.md`, `geometry/eggleston-valentine-three-dimensional-minkowski-sum-sharp.md`).
- **Missing piece (quoted from Klee):** Valentine "established an affirmative answer for n = 2 and obtained some related results in the n-dimensional case". Dimensions n ≥ 3 are open.
- **Lead.** The Valentine-type questions solved here fell to explicit polyhedral examples in R³ that have no planar analogue. The hypothesis can be tested on finite unions of convex polytopes.
- **First step.** Understand where the planar proof uses dimension two (separation by segments). Then search unions of a few tetrahedra or a non-starshaped 2-complex in R³ whose maximal convex subsets give each point one minimal set.
- **Chance:** medium. The hypothesis is strong, so a proof in all dimensions is also possible.
- **Pre-check.** Web and Hexagon-restricted searches for "minimal convex set of visibility": nothing. OpenAlex citing works of Valentine 1953 (14) and Klee 1960 (21): no title settles it. Valentine's article itself could not be opened. Scripts: only Valentine's own paper and the survey *Starshaped sets* (2020), which was not read in full.

### 4. Patel's problem (Pondicherry 2006): sharp order of starlikeness of p-valent convex functions

- **Statement** ([problem list, printed p. 276](https://www.math.utu.fi/projects/pondicherry/pondy06_openprob.pdf)): "If 0 < α < (p−1)/2, then find a sharp value of β > 0 such that K_p(α) ⊂ S*_p(β). Note that the last relation is known for α satisfying (p−1)/2 ≤ α < p."
- **Repository:** no note. Neighbours from the same list done: `analysis/barnard-pearce-omitted-length-sharp-endpoint.md`, `analysis/vuorinen-circular-width-logarithmic-bilipschitz.md`.
- **Lead.** The best dominant is q(z) = p(1−z)^{−2(p−α)} / ₂F₁(2(p−α), p; p+1; z). In nine numerical cases Re q on |z| = 1 was smallest in the limit z → 1. This suggests the sharp value β = α(2p−2α−1)/(2(p−1−α)).
- **First step.** Prove that inf Re q is the boundary limit at z = 1 for 0 < α < (p−1)/2, then check sharpness for the extremal function. Also check that the candidate agrees at α = (p−1)/2 with the known range.
- **Chance:** high, but the result is modest.
- **Pre-check.** arXiv, Zenodo, OpenAlex and zbMATH: nothing on this range. Web: Nunokawa (Kokyuroku 1164, 2000) gives a smaller, non-sharp β. A Studia UBB paper says of the analogous Ozaki-type problem that the sharp version "remains an open problem". Hexagon-restricted: nothing.

### 5. Nagy–Schütt–Werner, Problem 7: floating bodies of symmetric s-concave measures

- **Statement** ([arXiv:1809.10925, p. 38](https://arxiv.org/pdf/1809.10925#page=38)): "Do the floating bodies of all centrally symmetric s-concave measures with full-dimensional support exist?"
- **Repository:** `probability/nagy-schutt-werner-dupin-ellipsoidal-density-levels-counterexample.md` answers the next question, Problem 8, negatively. The three notes `geometry/nagy-halfspace-depth-*` and `geometry/nagy-simplex-halfspace-depth-characterization.md` together answer the two concrete questions in Problem 12 (a finite expectation is not enough; the simplex is characterised).
- **Missing piece (quoted):** "No claim concerns the separate s-concavity hypothesis of Problem 7." The survey credits Bobkov with existence for s ≥ −1, so the open range is s < −1.
- **Lead.** Test densities g^{−β} with g convex and even and β between d and d+1, so that the measure is finite but has no first moment. The barycentre argument of Meyer and Reisner is then unavailable.
- **First step.** Take d = 2 and look for a symmetric density of this type with a depth level curve whose envelope of cutting lines is not convex. Near mass 1/2 this becomes a condition on central sections.
- **Chance:** medium, either way.
- **Pre-check.** Two web searches and one Hexagon-restricted search: nothing. Scripts: one recent neighbour, [arXiv:2610.26108](https://arxiv.org/abs/2610.26108), whose abstract concerns another notion of depth. Bobkov's 2010 paper could not be opened, so the range s ≥ −1 is taken from the survey.

### 6. Hayman–Lingham 7.54 (Rippon): coefficients of iterated exponentials

- **Statement** ([arXiv:1809.07200, Problem 7.54, PDF p. 178](https://arxiv.org/pdf/1809.07200#page=178)): for φ_t(z) = e^{tz} − 1 and its iterates, "Are the coefficients in these formal power series for {φ_tⁿ(−1)}_{n=1}^∞ uniformly bounded by 1 in modulus?" The update reads "No progress on this problem has been reported to us."
- **Repository:** no note. Neighbours 7.48 and 7.53(a) are done.
- **Lead.** In exact rational arithmetic for n ≤ 40 and degree ≤ 70, the largest modulus for each n was 1, attained at tⁿ. All other coefficients were at most 0.595 in modulus.
- **First step.** Extend the table to high degree for small n, where growth would show first. If the bound persists, use Cauchy estimates on |t| = 1 for large degree and a recursion in n for low degree.
- **Chance:** medium. **Pre-check.** arXiv, Zenodo, OpenAlex, zbMATH, web and Hexagon-restricted searches: nothing.

### 7. Klee K19, second problem (Green): families closed under intersection, translation and reflection

- **Statement** ([Klee, printed pp. 52–53](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=56)): "Suppose F is a family of subsets of Eⁿ which includes each intersection of a subfamily of its members, each translate of one of its members, and each point-reflection of one of its members. Then if F includes some nonempty bounded open set, must F include some nondegenerate convex sets?"
- **Repository:** `geometry/klee-green-sharp-perpendicular-support-chord.md` solves the first problem of K19 only.
- **Missing piece (quoted from Grünbaum's comments in the same file):** affirmative in the plane by Eggleston; "The higher-dimensional case seems still to be open; I conjecture that the answer is negative for all dimensions ≥ 3."
- **Lead.** Look for a counterexample in R³ among bounded open polyhedral sets, where each member of the generated family is an intersection of translates of U and −U.
- **First step.** Reformulate: for which U is no intersection of translates of ±U convex with interior points? Then try small neighbourhoods of a spatial curve or a graph. Obtain Eggleston's 1971 planar proof first.
- **Chance:** low to medium. **Pre-check.** Web, Hexagon-restricted and the 21 citing works of Klee 1960: nothing. Scripts: only loosely related titles.

### 8. Gardner, modified Problem 3.2 for projections of dimension k ≥ 3

- **Statement** ([Gardner's update 3.0, p. 8](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=8)): "Suppose that 2 < k ≤ n − 1, and that K₁ and K₂ are convex bodies in Eⁿ such that K₁|S is congruent to K₂|S for all S ∈ G(n, k). Are K₁ and K₂ equal, up to a translation and a reflection in a proper subspace?" The update lists it as open.
- **Repository:** the companion question (directly congruent planar projections) has a positive answer. It was first posted by Yiheng Fang (Zenodo 24591325, [Hexagon 2612.00158](https://hexagonmath.org/2612.00158v1)) and proved independently in `research/opus-research/congruentproj/`.
- **Missing piece:** isometries of determinant −1 and all k ≥ 3.
- **Lead.** For k ≥ 3 any two small boundary patches are seen together by many k-planes, which should couple the pieces that Zhang reflects independently when k = 2.
- **First step.** Decide whether Zhang's k = 2 construction ([arXiv:1711.10445](https://arxiv.org/abs/1711.10445)) can survive for n = 4, k = 3. Then try the smooth case with generic projections.
- **Chance:** low to medium. **Pre-check.** Web: polytopes are known (Myroshnychenko–Ryabogin, arXiv:1611.09273), and nothing covers general bodies with k ≥ 3. Hexagon-restricted: only a planar-shadow preprint. Scripts: the k = 2 papers, arXiv:1801.08987 (directly congruent projections in R⁵), and Fang's preprint. None is stated for k ≥ 3 with reflections; read arXiv:1801.08987 first.

### 9. Bianchi–Gruber 1987, Conjecture 2: axially symmetric visual cones from one sphere

- **Statement.** Source: [Bianchi–Gruber, pp. 344–345](https://people.dimai.unifi.it/bianchi/lavori/bianchi_gruber_characterization_ellipsoids.pdf). Paraphrased from the repository note, because the scan was not transcribed here: if K lies inside a sphere and the visual cone of K from each point of the sphere is symmetric about an axis, then K is an ellipsoid.
- **Repository:** `geometry/bianchi-gruber-one-sphere-local-axial-cones.md` proves it for bodies close to a ball; `geometry/bianchi-gruber-distant-axial-visual-cones.md` proves it for viewpoints tending to infinity.
- **Missing piece (quoted):** "This is not a claim … of a theorem for bodies far from the ball or for arbitrary surrounding surfaces."
- **First step.** Prove the global statement for bodies of revolution, or run a continuation argument from the local theorem. Look for resonant radii, as in targets 1 and 2, when the body is allowed to be far from the sphere's centre.
- **Chance:** low to medium. **Pre-check.** Web: only partial results (arXiv:2401.03983, 2603.29130). Hexagon-restricted: nothing. Scripts: arXiv:2603.29130 and other characterisations, none of this conjecture.

### 10. Maz'ya 2018, §3.7: best constant in a trace inequality with capacity

- **Statement** ([Maz'ya's list, pp. 7–8](https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf#page=7)): "Find the best value of c_n in (3.7)", where (3.7) is ∫_{∂B₁}|u|² dω ≤ (c_n/cap(F)) ∫_{B₁}|∇u|² dx for Lipschitz u vanishing on a closed set F, and the known value is c_n = 2(n−1)n v_n.
- **Repository:** no note. About 38 notes treat other problems of this list.
- **Lead.** For each F the best constant is the reciprocal of a mixed Steklov eigenvalue, so the problem is to minimise eigenvalue divided by capacity. Small sets F give a lower bound for c_n.
- **First step.** Compute the ratio for spherical caps, concentric balls and boundary discs with n = 3, then guess the extremal family. **Chance:** low to medium.
- **Pre-check.** arXiv, Zenodo, OpenAlex, zbMATH, web, Hexagon-restricted, and the citing works of the list: nothing on §3.7.

### 11. Open problems on operator semigroups, Problem 25 (Latushkin): closed ranges

**[Note added by the coordinating session, 23 December 2026: do not assign. Already known: S. Król, Bull. London Math. Soc. 43 (2011), 17–25; see also Zenodo record 21935508. See [semigroup25](../semigroup25/STATUS.md).]**

- **Statement** ([arXiv:2410.00416, p. 19](https://arxiv.org/pdf/2410.00416#page=19)): "Consider the following properties of the generation A of a C₀-semigroups (T(t))_{t≥0}. (i) rg A closed. (ii) rg(1 − T(t)) closed for one t > 0. Does assertion (ii) imply assertion (i)?" Comment in the source: "The converse implication does not hold."
- **Repository:** Problems 2 and 21–23 have notes; 25 has none.
- **Lead.** Combine 1 − T(t) = −A∫₀ᵗT(s)ds with the identity t·y = ∫₀ᵗT(s)y ds − A∫₀ᵗ∫₀ˢT(r)y dr ds. Not checked.
- **First step.** Try a direct proof along these lines for an afternoon; otherwise test multiplication and nilpotent semigroups. **Chance:** high, but it may be a remark or folklore.
- **Pre-check.** Web: Latushkin–Tomilov (Illinois J. Math.) prove the equivalence for evolution semigroups only, as far as the abstract shows. Hexagon/Zenodo-restricted: nothing. Scripts: nothing related.

### 12. Croft–Falconer–Guy G5: how much smaller than every shadow can a door be?

- **Statement.** The book could not be opened. Per the repository note, G5 (printed p. 172) asks whether a convex body can pass through a convex door smaller in area than all its shadows and, if so, for the ratio.
- **Repository:** `geometry/croft-falconer-guy-convex-door-smaller-than-all-shadows.md` answers the existence question and shows that the supremum of (smallest shadow)/(door area) lies between 3/2 and 3.
- **Missing piece (quoted):** "The exact supremum is not asserted."
- **Lead.** Both bounds come from short arguments. The lower one uses a two-parameter family of tetrahedra with a pure screw motion.
- **First step.** Optimise numerically over tetrahedra and general screw motions, then sharpen the upper bound 3 for centrally symmetric doors. **Chance:** low for the exact value, medium for a better interval.
- **Pre-check.** Web, Hexagon/Zenodo-restricted searches and scripts: only Rupert-type and fixed-simplex hole results.

---

## Tables by collection

"R" means the result is in `opus-research/README.md` or an earlier scout list. "Open" lists problems with no note here that looked relevant. Settled neighbours are in "Do not assign".

| Collection | Problems with notes, and verdict | Open, no note |
|---|---|---|
| Klee 1960 | K6 finite levels only; K17 full (R); K18(ii), K18(iii) full; K19 first problem full; K22 (R) | K13; K19 second problem; K10, K11; K16 second question (= Busemann–Petty 5) |
| Gardner, *Geometric Tomography*, update 3.0 | 3.2 direct motions (R; Fang has priority), 7.6 (R); 1.5 no Hölder stability; 3.9 polynomial support only; 8.6–8.7 local ("not classifications of arbitrary star bodies"); 8.9 local; 9.5 local, including n = 10 | modified 3.1/3.2 with k ≥ 3; 1.1, 2.1, 2.2, 2.8, 4.4, 5.2, 5.6; 8.9(ii),(iii); 9.4 |
| Ryabogin–Yaskin–Zvavitch | 1, 5, 6, 17 full (R); 4 counterexample; 11 for polynomial supports; 14 local; 15, 16 partial (R) | 9, 13, 19/20; 10 and 12 are Gardner 8.9 and 3.2 |
| Lassak surveys (arXiv:2012.13652 and reduced bodies) | 1, 2, 4–11 noted; 5 and 10 full (R) | none new |
| Bezdek–Deza–Ye 2013 | Conjecture 2 full (`soltan-prescribed-face-dimensions-convex-bodies.md`); 1 excluded | 2 (planks), 3 for S⁴ and up, 6, 7, 9 |
| Hayman–Lingham, arXiv:1809.07200 | 3.33, 7.48, 7.53(a) full; 7.26 and 4.26 related notes; 2.15 partial (R) | 7.54, 7.57, 3.35 |
| Maz'ya 2018 | 4, 15, 16, 21, 23, 25, 28, 37, 46, 47, 53, 56, 59, 60, 61 noted; 30, 48 with restrictions; 49, §6.8 (R); 62 partial ("The other operators in the question are not covered here.") | §3.7 |
| Operator semigroups, arXiv:2410.00416 | 2 classification; 21–23 obstacle notes; 17 excluded | 25 |
| Pondicherry 2006 | Vuorinen width and Pearce length full; Herron 2(b) and Ma–Minda partial; Nayak real family | Patel; Miller 1; Mishra; Nayak 1 |
| Croft–Falconer–Guy (about 40 notes) | A38 intersection and sum full; G5 existence; A24 partial ("the original Q₃ ≥ q₂² and the sharp ball-normalized exponent remain open") | G5 ratio; A38 self-sums |
| Melzak 1965/1968 (17 notes) | 6, 7, 28, 35, 39 and others; 32 partial ("The exact arbitrary-n,m minimum remains open in this note.") | originals not readable |
| Scottish Book | 45, 55, 56, 80, 102(b), 129, 130, 155, 160 noted | 128 ("No claim is made") |
| Nagy–Schütt–Werner, arXiv:1809.10925 | 8 negative; 10 partial; 12: its two concrete questions settled by three notes | 7 |
| Buffière–Pournin, arXiv:2307.11366 | 6.1 full; 6.2 and 6.5 half-plane case | general case of 6.2 |
| Burdzy's list; Evans–Pitman–Tang, arXiv:1506.02021 | exit directions on flat and smooth screens; ellipse coupling; span problem 3.6 full | general open domains; 3.8 and 3.11 |
| Lyons–Pemantle–Peres | conductance, uniform sampling and flow dimension full; speed monotonicity only near regular trees | unrestricted leafless monotonicity |
| Aguilar-Ayala et al., arXiv:2308.02956 | Conjectures 1, 2, 4 noted (4 full, without regularity) | none |
| Ramm, math/0603631 | Problem 2 counterexample; 3.1 partial ("This does not settle the full hypersurface question.") | none |

---

## Listed, but not first choice

- **Hayman–Lingham 7.57 (Vuorinen)**, [PDF p. 178](https://arxiv.org/pdf/1809.07200#page=178): is M(Δ(E,F)) ≤ M(Δ(E,F*)), with F* the reflection of F? "No progress" is recorded. It looks like a direct case of the known theorem that polarisation does not increase the capacity of a condenser (Wolontis, Dubinin; a planar version is Proposition 2.12 of Betsakos–Solynin–Vuorinen, [arXiv:2205.08107](https://arxiv.org/abs/2205.08107)), together with modulus = capacity. Worth a one-page remark at most.
- **RYZ Question 13 (Gardner):** in R³, constant chords through a point and constant brightness: ball? No lead beyond the C² case.
- **Miller, Problem 1 (Pondicherry, p. 274):** best subordinant hₙ for z ≺ p + zp′ + … + zⁿp⁽ⁿ⁾. Concrete; no lead found.
- **Maz'ya Problem 62:** elliptic and heat operators are done; other constant-coefficient operators remain.
- **Bezdek–Deza–Ye Question 3 in S⁴** (spherical inradii of a covering): S² and S³ were done by others this month.
- **Auerbach, sections of odd dimension k:** proved for n ≥ 3k−2 (`geometry/auerbach-projective-sections-odd-high-codimension.md`). Smaller codimension needs new topology.
- **Hayman–Lingham 3.35**, annulus variant for closed sets. **Melzak 32**, exact minimum. **CFG A24**, sharp exponent.

## Do not assign (settled elsewhere, or claimed)

Most items below rest on preprints that were identified by title or abstract and not checked.

- **RYZ 7 and 8 / Barker–Larman** in dimensions 3 and 4: negative (Hexagon preprint, November 2026; [arXiv:2612.32525](https://arxiv.org/abs/2612.32525)). RYZ 18 is Barker–Larman's symmetry question, already in an earlier scout list.
- **Klee K7:** negative, by H. H. Corson, [Proc. AMS 16 (1965) 1015–1021](https://www.ams.org/proc/1965-016-05/S0002-9939-1965-0180917-5/) (judged from title and abstract). **K2** Ewald–Larman–Rogers. **K18(i)** draft aiXiv 2611.03114.
- **Schäffer, Problem 11:** Mani-Levitska, Israel J. Math. 54 (1986); see `opus-research/schaffer/`.
- **Hayman–Lingham:** 3.30 (known; Khavinson–Putinar–Shapiro 2007); 4.6 (Hexagon 2611.01106); 4.23 (Hexagon 2611.00700, arXiv:2612.02528, Zenodo 23422189); 4.24 (Zenodo 23908506, 25455508); 5.39 partly (Zenodo 23252437); 5.44 partly (Zenodo 21853315); 5.57 (arXiv:2609.18785); 5.69 and 8.13 (Zenodo 24642949); 6.6 (24458897); 6.50 (23649630); 6.112 (24875950); 7.23 (23509756); 7.28 (arXiv:2608.04540); 7.29 (arXiv:2608.02546); 7.31 (23292269); 7.37 (23443038); 7.42 (23332260); 7.58 (23441616); 7.62 (23116857); 7.66 (arXiv:2611.11844); 9.12 (24887221).
- **Maz'ya 2018:** §3.6 (arXiv:2606.18136); §3.8 (2611.20397); §3.9 and §9.4 (Hamamoto and others); §3.11 (2611.09009); §4.7 (2605.17663); §4.8 (2610.20800); §5.11–5.14 in many dimensions (2611.39554); §5.22 (doi 10.1007/s00020-026-02874-6); §6.4 (2611.12421); §10.1 (doi 10.2139/ssrn.6898020).
- **arXiv:2410.00416:** 12 (arXiv:2612.01420); 16 (answered in the source); 20 (Zenodo 24776330); 23 (24767537); 26 (arXiv:2612.01386); 30 (21953610).
- **Bezdek–Deza–Ye 3** on S² and S³ (Zenodo 25455354). **arXiv:2103.13182, Conjecture III** (Zenodo 25037004).
- **Gardner's list**, settled or tentatively settled according to his update 3.0: 1.2, 2.12, 2.13, 3.3, 3.5, 3.7, 3.8, 6.2, 7.4, 8.1–8.3, 8.5, 8.8, 8.9(i), 9.3, C.1.
- **Scottish Book** 19 (Ryabogin 2022) and 165 (Zenodo 25437883). **CFG A13**, first question (Zenodo 25467023).
- **Nagy–Schütt–Werner 12:** its two concrete questions are answered by notes in this repository; the general description of all such measures is not.

## Could not open

- AIM problem lists (`aimath.org/pastworkshops/…`): page not found.
- Croft–Falconer–Guy: only on document-sharing sites; quoted through repository notes.
- Melzak 1965/1968 (Cambridge): the robots rules disallow the files. Not tried by another route.
- Valentine 1953 (ams.org PDF): HTTP 403, stopped. Eggleston 1971 and Green 1952: not reached.
- renyi.hu: HTTP 403 for robots.txt, not used.
- Bobkov 2010 (author's page): TLS certificate error, not bypassed.
- Scottish Book, second edition: no download obtained.
- The Hexagon Barker–Larman preprint in dimension 3: known only from a search listing.
