# Third scout: problems in probability and analysis one step from a full solution

*AI-generated research draft. It has not been peer reviewed. This is triage: nothing here is a proof.*

**How this was made (22 December 2026).** A script read all 1556 notes in `probability`, `analysis`, `dynamics`, `pde`, `operator-theory`, `functional-analysis`, `harmonic-analysis`, `geometric-measure-theory`, `optimal-transport`, `stochastic-geometry`, `complex-analysis` and `spectral-theory`. It pulled out the title, the source sentences and every sentence with a limit phrase. I read the strong limit phrases of all folders, longer extracts for about 300 notes, and the openings of roughly 200. I opened the source paper for targets 1 to 6. No proof was rechecked, so "proved" always means "the note claims a proof". Every chance is a guess.

Note paths are relative to `research/major-open-problems-2026-12-16/`.

**Bottom line.**

- Most notes in these folders answer their question fully, or stop at a wide gap. Few have one clean missing case.
- Target 1 (Feldman's Question 1) is the best. I have a heuristic route to a full "yes".
- Targets 2 and 3 are the next best. Each has one sharply described missing class, and the existing notes already hold most of the machinery.
- Targets 4 to 6 are real single gaps, but riskier.

**Pre-check, and its limits.**

- For targets 1 to 6: web search, arXiv, Zenodo, zbMATH Open, OpenAlex, Crossref, and the query interface of hexagonmath.org. These were title-word queries, listed under each target.
- I also read the titles of papers citing the main source (OpenAlex) for targets 1 to 5. For Dwyer I saw 200 of the 232.
- Lower entries had fewer checks, as stated there.
- Not reached: the preprints.org page named in target 4. Crossref returned an error for "harmonic entire quadratic hypersurface", "circle packing site percolation" and "Riccati singular solutions punctured boundary classification".
- An empty result is weak evidence. Repeat the search on the day of any claim.

---

## Worth an agent

### 1. Feldman, Question 1: does H²(G) ⊆ A²(G) force G to be bounded?

**Area** function theory in the plane. **Chance (guess)** high for Question 1, low for Question 2.

- **Note.** `analysis/feldman-hardy-bergman-finite-connectivity.md`. Companion: `analysis/feldman-hardy-bergman-counting-converse-counterexample.md`, which answers Question 3 in the negative.
- **Source.** N. S. Feldman, *Pointwise multipliers from the Hardy space to the Bergman space*, Illinois J. Math. 43 (1999), 211–220, closing questions ([author PDF, p. 8](https://feldman.academic.wlu.edu/files/pdffiles/Multipliers.pdf#page=8)). "Question 1 If G is a region such that H²(G) ⊆ L²ₐ(G), then must G be bounded?" Section 1 adds: "for arbitrary regions of finite area it is not clear that boundedness holds."
- **Proved.** Questions 1 and 2, when the complement of G has finitely many components. Feldman had the simply connected case.
- **Missing piece (quote).** "No conclusion is made for infinitely many complementary components."
- **Why closable.** Question 1 needs no uniformization. The constants lie in H²(G), so G has finite area. Far out, almost all of the plane is therefore complement, which gives many test functions and makes G hard for Brownian motion to cross.
- **Method (heuristic, unchecked).**
  1. For a far disc B(c, ρ), let f be the normalized Cauchy transform of B(c, ρ) \ G. It is analytic on G, close to the conjugate of (z−c)/ρ inside the disc and to ρ/(z−c) outside.
  2. Apply the inclusion to fᵏ, with k about log(1/p), where p is the probability that Brownian motion from the base point hits B(c, 2ρ) before leaving G. This should bound the area of G near the circle |z−c| = ρ by about a power of p.
  3. Use the Ahlfors–Carleman type bound p ≤ exp(−c∫dr/θ(r)), where θ(r) is the length of G ∩ {|z| = r}.
  4. With Cauchy–Schwarz, F(R) = ∫ᴿdr/θ should satisfy F(R+h) − F(R) ≥ h²·exp(cF(R−4ρ)), up to powers of ρ. That blows up at a finite R, so G is bounded.
- **Watch out.**
  - A test at unit scale is not enough. It only gives area decaying like an iterated exponential, which is no contradiction. The radius ρ must shrink with R.
  - The factor (1 + error)²ᵏ must stay under control.
  - Step 3 needs a version valid for arbitrary open sets.
  - Do not promise Question 2 (a parametrization by a map with multiplier derivative). It looks much harder.
- **Pre-check: not found.** Two web searches. Databases: "Hardy space contained Bergman space region", "Hardy Bergman multiplier multiply connected", "Hardy space Bergman space inclusion bounded domain". Hexagon: "Hardy Bergman region", "Feldman multiplier Hardy", "Feldman Bergman", "Hardy Bergman inclusion". All 23 citing titles read; none is about this. arXiv:2504.04207 and arXiv:2502.08406 (first pages read, text searched) treat other questions.

### 2. Dwyer's conjecture on the mean size of the Delaunay triangulation

**Area** stochastic geometry. **Chance (guess)** medium to high for all convex bodies; high for polytopes.

- **Note.** `probability/dwyer-delaunay-mean-sharp-surface-correction.md`.
- **Source.** R. A. Dwyer, *Higher-dimensional Voronoi diagrams in linear expected time*, Discrete Comput. Geom. 6 (1991), 343–367, [p. 365](https://link.springer.com/content/pdf/10.1007/BF02574694.pdf#page=23): "it is reasonable to conjecture that (2.3) in fact holds for point set chosen from a uniform distribution on any convex body." Here (2.3) is the exact linear leading term for the ball.
- **Proved.** The leading term, and a universal surface term, for bodies with a uniform supporting outer ball.
- **Missing piece (quote).** "This contains all C²₊ bodies and nonsmooth lenses, but not flat facets. The unrestricted conjecture is not asserted."
- **Why closable.** Only the leading term is asked. It is enough that simplices whose circumball is not well inside K number o(n) on average. The note's interior estimate already covers centres inside K, for every convex body. Only centres outside K remain.
- **Method.** In the note's formula (3), bound the integral over exterior centres. Slice by the volume V of K ∩ B(z,r) and use economic cap coverings, or count vertices close to the boundary. For the cube, Har-Peled–Harb, [arXiv:2208.03829](https://arxiv.org/abs/2208.03829), Lemma 5.13, already shows that the boundary part is sublinear.
- **Watch out.** Huge circumballs that meet K in thin slabs near a facet or an edge are the danger. The surface term may fail for polytopes, so claim only the leading term. Check fixed n as well as Poisson input.
- **Pre-check: not found; one weak spot.** Three web searches. Databases: "Delaunay triangulation expected convex body uniform", "Delaunay simplices random points linear polytope", "Dwyer Voronoi conjecture". Hexagon: "Delaunay convex body", "Dwyer Delaunay". Known linear bounds without the constant: Bienkowski–Damerow–Meyer auf der Heide–Sohler (2005) and Har-Peled–Harb (cube). The agent should first check whether general limit theorems for stabilizing functionals (Penrose–Yukich and later) already give the constant for convex polytopes. I did not read those papers.

### 3. Aldaz–Render: entire Dirichlet data on every nonhyperbolic quadric

**Area** harmonic functions. **Chance (guess)** medium.

- **Notes.** `analysis/render-aldaz-elliptic-paraboloid-arbitrary-entire-data.md` and `analysis/khavinson-lundberg-render-ellipsoidal-cylinder-arbitrary-flat-dimension.md`.
- **Source.** J. M. Aldaz, H. Render, *The Dirichlet problem with entire data for non-hyperbolic quadratic hypersurfaces*, Results Math. 81 (2026), [arXiv:2404.16735](https://arxiv.org/abs/2404.16735). After Theorem 2: "The question whether a version of Theorem 2 holds without any assumptions on the order of f, is both open and interesting."
- **Proved (across the notes and earlier papers).** Ellipsoids; slabs; ellipsoidal cylinders with any number of flat directions; all elliptic paraboloids in dimension at least three; the planar parabola.
- **Missing piece (quotes).** "Parabolic cylinders with additional flat coordinates are also not asserted here." The other note "does not address quadratic graphs whose linear term is nonzero on the nullspace of the quadratic part."
- **Why closable.** After a rigid motion, the only class left with a real hypersurface seems to be (paraboloid or parabola) × ℝˡ with l ≥ 1. The cylinder note adds flat directions by expanding in (v·z)ᵏ and using contour integrals of exp(ζ v·z). The same step should work if the paraboloid problem is solved for Δ + ζ² with bounds exponential in |ζ|.
- **Method.** Redo the paraboloid note's transform with an extra frequency ζ, then apply the polarization step. Start with the parabola times a line: parabolic coordinates separate Δ + ζ² into Weber (parabolic cylinder) equations.
- **Watch out.** The paraboloid proof uses the scaling of its own frequency; two frequencies may interact badly on the contours. List the degenerate quadrics (empty set, flat, double plane) explicitly before claiming "every nonhyperbolic quadric". The result would rest on two unrefereed notes, so those need checking too.
- **Pre-check: not found.** One web search. Databases: "Dirichlet problem entire data paraboloid", "harmonic entire quadratic hypersurface", "Khavinson-Shapiro entire harmonic". Hexagon: "Dirichlet entire paraboloid", "Khavinson Shapiro", "parabolic cylinder harmonic entire". No citing papers for the 2026 article; two for its 2022 predecessor. Axler–Gorkin–Voss (2003) covers polynomial data only. The planar Khavinson–Shapiro conjecture is claimed in arXiv:2608.29909; that is a different question.

### 4. Maz'ya's problem on Riccati's equation with a boundary singularity (§6.8, "Problem 54")

**Area** nonlinear elliptic equations. **Chance (guess)** medium.

- **Notes.** `analysis/mazya-riccati-boundary-logarithmic-family.md` and `analysis/mazya-riccati-uniform-boundary-layer.md`.
- **Source.** V. Maz'ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations*, Integral Equations Operator Theory 90 (2018), [§6.8](https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf#page=28). The equation is Δu + αu_x² + βu_y² = 0 in a smooth bounded planar domain, with α and β smooth and positive and u = 0 on ∂Ω \ {O}. "Prove that either u = 0 on ∂Ω, or u has a logarithmic singularity at O and depends upon an arbitrary constant."
- **Proved.** For each constant C there is an exact solution u_C with the logarithmic profile. It is unique among solutions with that uniform profile, and u_C increases with C. Bounded solutions vanish.
- **Missing piece (quote).** "This does not assert uniqueness from a non-tangential profile alone, or that every unbounded solution has (1)."
- **Why closable.** Only the classification is missing: every unbounded solution is some u_C. The family is ordered, so a sliding argument is natural.
- **Method.** First get u = κ log(1/r) + O(1). For this, compare with exp(λu), which is superharmonic for λ = min(α, β) and subharmonic for the maximum. Blow up at O and prove a Liouville theorem for the frozen half-plane equation. Then slide u_C until it touches u. The difference of two solutions solves a linear equation without zero-order term, so a boundary Harnack inequality at O should finish.
- **Watch out.** The sharp κ lies strictly between the values given by the two comparisons, so the Liouville step is the real work. Solutions of changing sign need an argument. Coefficients must be positive on the closed domain.
- **Pre-check: flagged.** *Power-Law Boundary Singularities for a Planar Riccati Equation: A Counterexample to the Literal Formulation of Maz'ya's Problem 54*, [preprints.org 202606.1958](https://www.preprints.org/manuscript/202606.1958) (June 2026), refutes a looser reading in which the coefficients degenerate at O. I could read only a search summary. No classification was found in one web search; databases: "Riccati boundary singularity logarithmic Maz'ya", "Maz'ya unsolved problems Riccati", "Riccati singular solutions punctured boundary classification", "Hamilton-Jacobi gradient isolated boundary singularity classification"; Hexagon: "Riccati singular boundary", "Riccati Maz'ya", "Mazya"; or the titles citing Maz'ya's paper. Read "Boundary singularities of positive solutions of quasilinear Hamilton–Jacobi equations" (Calc. Var. 2015) and Maz'ya's chapter *Strong Singularities of Solutions to Nonlinear Elliptic Equations* first.

### 5. Drnovšek–Kandić, Question 4.4: a compact weighted shift as a commutator of positive operators

**Area** positive operators on sequence spaces; explicit matrices. **Chance (guess)** low to medium.

- **Note.** `analysis/drnovsek-kandic-positive-compact-commutator-donoghue-shifts.md`.
- **Source.** R. Drnovšek, M. Kandić, *Positive operators as commutators of positive operators*, Studia Math. 245 (2019), [arXiv:1707.00882](https://arxiv.org/abs/1707.00882). "Question 4.4. Is it possible to express the operator C from Example 4.3 as a commutator AB − BA of positive operators A and B with at least one of them compact?" C is the shift with decreasing weights w_i → 0 and divergent Σw_i. It is a test case of Problem 17 in [arXiv:2410.00416](https://arxiv.org/abs/2410.00416).
- **Proved.** Yes for every square-summable weight sequence, for example w_i = 1/i.
- **Missing piece (quote).** "The general decreasing nonsquare-summable sequence, and the unrestricted OPSO question, remain outside this argument."
- **Why closable.** The note shows that its obstruction belongs only to a block-diagonal B with blocks of size two. Larger blocks give more freedom.
- **Method.** Try blocks of size k for weights in ℓᵏ, then blocks of growing size for all null sequences. Solve small truncations by linear programming (A given B) to see which norms are possible for w_i = 1/√i and w_i = 1/log i. If the norms blow up, look for a trace-type obstruction instead.
- **Watch out.** Both factors must be upper triangular, by the note's argument. Entrywise nonnegativity is meant, not positive semidefiniteness. If the example is read as "some decreasing nonsummable sequence", the note already answers it; the open part is "every such sequence".
- **Pre-check: not found.** One web search. Databases: "positive commutator compact positive operators lattice", "commutator positive operators weighted shift". Hexagon: "positive commutator lattice", "Drnovsek", "Drnovsek Kandic", "compact quasinilpotent commutator", "weighted shift positive". Four citing titles read. "Positive commutators of positive square-zero operators" (Linear Algebra Appl. 2026) and arXiv:2501.03733 should be opened first.

### 6. Bañuelos–Kulczycki–Siudeja, Conjecture 5.7: the Dirichlet heat kernel diagonal in a ball

**Area** heat kernels. **Chance (guess)** low. It is listed for its importance.

- **Note.** `analysis/intrinsic-heat-diagonal-spherical-and-ball-ends.md`.
- **Source.** R. Bañuelos, T. Kulczycki, B. Siudeja, *Neumann Bessel heat kernel monotonicity*, [Conjecture 5.7](https://www.math.purdue.edu/~banuelos/Papers/BanKulSiu.pdf#page=18): the function p(t,x,x)/φ₁(x)² "is increasing as |x| increases to 1", for the Dirichlet kernel p and ground state φ₁ of the unit ball, for all t > 0. The note says it is also Problem 4 of an AIM list.
- **Proved.** All t in dimension one; small t and large t in every dimension; all t on spherical hemispheres.
- **Missing piece (quote).** "For d ≥ 2 the intermediate times in Bañuelos–Kulczycki–Siudeja Conjecture 5.7 remain open here."
- **Method.** Split into angular modes, take the ground-state transform, and test numerically which modes are monotone on their own. Dimension three is the natural start, since the radial mode is explicit there. Another route is to make both time ends quantitative and close the middle range by certified computation, one dimension at a time.
- **Watch out.** Single modes may fail to be monotone. A computation covers fixed dimensions only. A numerical counterexample search should come first.
- **Pre-check: not found.** One web search; databases: "heat kernel diagonal ball monotone Dirichlet intrinsic"; Hexagon: "Dirichlet heat kernel diagonal ball", "Kulczycki". Titles citing the Pascu–Gageonea paper (the Neumann case) were read. Titles citing the source itself were not.

---

## Listed, but not first choice

**Mårdby–Rowlett, Conjecture 6.2: sharp exponential rate in the heat trace of polytopes.** `analysis/mardby-rowlett-generic-polytope-first-circuit-sharp-heat-rate.md`
- **Done** All convex polygons, all simplices, generic simple polytopes. **Missing (quote)** "Equal minimum actions of distinct circuits, and nongeneric normal configurations in dimensions above two outside the simplex theorem, are not settled here."
- **Why not** Cancellation between tied circuits may make the statement case-dependent. The area is active: arXiv:2606.04937 (Neumann polygons, by Mårdby); Hexagon 2612.02166 and arXiv:2612.19796, which the note cites.

**Zindy: Sinai's walk in random scenery at the critical tail.** `probability/zindy-sinai-scenery-critical-logarithmic-tail.md` and `probability/zindy-sinai-scenery-finite-second-log-moment.md`
- **Done** The exponent-2 case that Zindy left open, and convergence under a finite second logarithmic moment. **Missing (quote)** "This manuscript does not classify the α = 1 boundary or the general dichotomy."
- **Why not** My rough count suggests that at α = 1 the answer depends on the constant in the tail, not only on an integral test. That would be a good theorem, but Zindy's stated question is already answered. No later paper found among the 11 citing titles.

**Broucke–Révész, Problem 4.6: Turán constants of a ball with a sphere removed.** `analysis/turan-punctured-ball-support-gap.md`
- **Done** Dimension three. **Missing (quote)** "The proof does not address all higher dimensions."
- **Why not** The note says that dimension three already refutes the general equality. Higher dimensions are an extension. Zenodo 24871043, *Support Restrictions and Attainment in the Turán Problem* (2026), may overlap; I could not open its record.

**Feldman, Question 2 for infinite connectivity.** Same note as target 1. A positive answer needs a disc map onto G with controlled derivative, so G must also have bounded inner diameter. A counterexample is plausible. Try only after target 1.

**Holroyd–Martin–Peres, Open Problem (i): asymmetric stable matching is never perfect.** `probability/holroyd-martin-peres-asymmetric-stable-matching-on-line.md`
- **Done** The line, for every intensity ratio. **Missing (quote)** "No claim is made about the other fixed dimensions or monotonicity in the ratio."
- **Why not** The proof uses intervals and does not carry over to the plane. Checked: databases for "stable matching Poisson asymmetric", Hexagon "Holroyd matching", four citing titles.

**Warning on targets 3 and 4.** The slab, cylinder and paraboloid notes, and the two Riccati notes, have not been refereed as far as I can see. Targets 3 and 4 depend on them.

---

## Do not assign

- **Feldman, Question 3** (converse with counting measure). Claimed settled in the negative in this repository: `analysis/feldman-hardy-bergman-counting-converse-counterexample.md`.
- **Albiac–Ansorena–Cúth–Doucha, Question 6.2** (canonical embeddings of Lipschitz-free p-spaces). Settled by Albiac–Ansorena, arXiv:2603.28193, Theorem 3.5, as the note `analysis/albiac-ansorena-cuth-doucha-p-metric-canonical-embeddings.md` itself records.
- **Maz'ya's §6.8 with coefficients positive only inside the domain.** A counterexample is claimed in preprints.org 202606.1958 (see target 4). Only the closed-domain version is a target.
- **Khavinson–Shapiro conjecture in the plane.** Claimed in arXiv:2608.29909.
- **Peled, Conjecture 8.2 (circle packings), without the degree bound.** `probability/peled-bounded-degree-circle-packings-uniform-exponential-decay.md` proves decay with a constant that depends on the degree. The full conjecture is site percolation on planar graphs, so it is out of scope for these agents, and it is not one step away.
- **Lyons–Pemantle–Peres speed monotonicity, Benjamini–Lyons–Schramm on lamplighter graphs, the Aldous–Fill graph chains, Alexy–Borbényi–Imolay–Tímár.** Graph-theoretic, or already judged by the earlier scouts.
- **Everything in the earlier lists that lives in these folders**, for example Barker–Larman, Hall's conjecture, Laugesen–Siudeja and Boyle's shift equivalence. See `scout/TARGETS.md` and `scout2/TARGETS.md`.

---

## Near misses

One line each: what is missing, and why I did not list it. No separate pre-check unless stated.

- `analysis/rudin-bergman-finite-valence-rigidity.md`: Rudin's orthogonality problem on the Bergman space, all finite-valent symbols done; infinite valence is the whole difficulty. Brief database check, nothing found.
- `analysis/marstrand-density-analytic-curved-norms.md`: De Lellis, Conjecture 10.9, done for analytic positively curved norms; general norms are hard. Hexagon check only.
- `analysis/rubel-newtonian-annular-count.md`: the unit-mass, force-only conjecture remains; the note's potential need not exist there.
- `probability/morters-peres-brownian-trace-sublinear-entropy-hitting.md`: planar Brownian trace and Lipschitz curves; smooth classes done, Lipschitz case hard.
- `probability/morters-peres-four-dimensional-brownian-drift-logarithmic-double-point-bounds.md`: a gap between two logarithmic exponents, no exact threshold.
- `probability/burdzy-lipschitz-screen-exit-law-lebesgue-decomposition.md`: Burdzy's McMillan Problem 1; smooth screens done, arbitrary domains wide open.
- `probability/burdzy-synchronous-ellipse-oscillation.md`: the Burdzy–Chen–Jones question on synchronous couplings, treated for ellipses only.
- `probability/liggett-mean-zero-planar-exclusion-stationary.md`: Liggett's exclusion problem, planar finite range done; three and more dimensions need a new idea.
- `probability/hoffman-johnson-junge-binary-frog-strong-recurrence.md`: the binary half done; the ternary half is a phase-transition question.
- `probability/muller-penrose-cheeger-large-fixed-log-density.md`: the slide's question is answered; radii just above connectivity are extra.
- `probability/hartarsky-de-lima-scaled-critical-time-pwit-upper.md`: one half of Question 4.4; the reverse inequality needs sharpness of a transition.
- `probability/penrose-continuum-ab-lens-threshold-upper-bound.md`: polynomial upper bound against a logarithmic lower bound.
- `probability/newman-doubly-random-polytopes-interior-facet-optimum.md`: the optimum is interior, but its value has no obvious closed form.
- `probability/banuelos-mariano-wang-cube-exit-moments.md`: the full-dimensional conjecture is refuted; the planar version is a hard extremal problem.
- `probability/gaussian-persistence-strict-spectral-monotonicity.md`: seems complete in the source's range; the remaining spectra are degenerate.
- `analysis/dyakonov-fourier-holes-lambda-two.md`: Dyakonov's Question 5 for Λ(2) hole sets only; other sets need different tools.
- `pde/mazya-elliptic-coercivity-chabauty-jet-criterion.md`: elliptic and heat operators done, "The other operators in the question are not covered here."
- `functional-analysis`, `harmonic-analysis`, `geometric-measure-theory`, `optimal-transport`, `operator-theory`, `complex-analysis`, `spectral-theory`: no clean single gap found beyond what scout 2 recorded.
