# Attempts to close problems left open on dot-research

AI-generated research drafts. None has been peer reviewed. Each folder holds a
`PROOF.md` (a question closed at the scope stated in the file) or a `STATUS.md`
(work in progress, partial, or not solved, with the obstructions found).

| Folder | Question | State |
|---|---|---|
| [races](races/PROOF.md) | Growth of the diameter of sumset races (Fox–Kravitz–Zhang) | Checked consolidation of two earlier drafts in this repository: the exponent is 2. The exact order is open up to a factor log H; [STATUS](races/STATUS.md) proves that the planar construction cannot remove its loss with O(log H) slices. |
| [pureo](pureo/STATUS.md) | Stanley's pure O-sequence conjecture for duals of rank-three matroids | Partial. The case of simple matroids is an independent check of a proof from another public repository (credited there), extended to equal parallel class sizes. Unequal class sizes are open. |
| [hutchmunch](hutchmunch/STATUS.md) | Hutchcroft–Münch conjecture on diffusive random walks in nonnegative curvature | Not solved. Two auxiliary statements, with the gaps in the attempted proof and the dead ends. |
| [gaussradon](gaussradon/STATUS.md) | Log-concavity of Gaussian convex-hull intersection probabilities (Conjecture 7.2 of arXiv:2507.01353) | Partial. Proved in every dimension for all but finitely many n, and for every n in dimensions up to 12 (computer-assisted). Dimensions 13 and above are open for a finite range of n. |
| [universalbp](universalbp/PROOF.md) | Alecu–Lozin–Malyshev Conjecture 4: universal bipartite permutation graphs need order n² vertices | Full proof of the conjecture. An independent AI [referee](universalbp-review/REPORT.md) checked every step and found no error. Not yet reviewed by a human expert, and one related GitHub repository still has to be read before claiming novelty. |
| [twinpeaks](twinpeaks/STATUS.md) | Burdzy–Pal question on the distance between twin peaks | Not solved. Exact data supporting the conjectured answer, two reductions, and counterexamples to the natural symmetrisation routes. |
| [kahnsaks](kahnsaks/STATUS.md) | Kahn–Saks monotonicity of the order polynomial | Partial. Proved when a chordal graph lies between the cover graph and the comparability graph (so for every poset whose Hasse diagram is a forest), and the step from 2 to 3 for every poset. General posets are open from the step 3 to 4. |
| [ryz15](ryz15/STATUS.md) | Ryabogin–Yaskin–Zvavitch Question 15: maximal sections that bisect the surface area | Partial. Central symmetry proved for all convex bodies of revolution in dimension four, and for real-analytic ones in every dimension from three. General bodies are open. |
| [tsuchiya](tsuchiya/PROOF.md) | Tsuchiya's Conjecture 2.6 on lower bounds for Ehrhart coefficients | Full proof for all d and r, computer-assisted (exact arithmetic for d ≤ 200, an analytic argument above). Tsuchiya had verified d ≤ 1000 by computer, so the new part is d > 1000. The coordinator read the argument and scripts line by line, and an independent AI [referee](tsuchiya-review/REPORT.md) rederived every step and rechecked the computations with separate code: no gap found. Not yet reviewed by a human expert. |
| [ellipse6](ellipse6/PROOF.md) | Smallest convex geometry that planar ellipses cannot represent (cardinality half of Question 1 of Adaricheva et al.) | Full proof that the answer is seven. Computer-assisted, with an exact certificate for all 199,572 six-point geometries. An independent AI [referee](ellipse6-review/REPORT.md) rederived the proof and rechecked every case exactly with separate tools; no error found. Not yet reviewed by a human expert. The convex-dimension half of the question is not addressed. |
| [meyer](meyer/PROOF.md) | Meyer's Problem 2 (AIM 2013): best ratio between a projection and a central section | Full proof that the order is √n in every dimension, up to absolute constants. An independent AI [referee](meyer-review/REPORT.md) rederived every step and found no error. Not yet reviewed by a human expert. The printed wording of the problem (the AIM page is offline) still has to be compared before calling the original question answered. |
| [hurwitz](hurwitz/STATUS.md) | Coulter–Do–Moskovsky Conjectures 3.13–3.14 on deformed monotone Hurwitz numbers | Partial. Interlacing proved for genus zero with three parts, relying on a formula of Zuo and Luo (arXiv:2612.31266, December 2026). Both conjectures are open in general. |
| [cssd](cssd/STATUS.md) | Codenotti–Santos–Schymura Conjecture D on covering radii | In progress. Partial claims in the notes have not been checked yet. |
| [disk](disk/STATUS.md) | Girard–Plagne conjecture for the planar disk | In progress. Notes not checked yet. |
| [grid](grid/STATUS.md) | Colouring the n × n grid with no 2 × 2 subgrid having both diagonals constant (MathOverflow 491045) | In progress. Notes not checked yet. |
| [pachtardos](pachtardos/STATUS.md) | Pach–Tardos Conjecture 3 on cross-intersecting families of vectors | In progress. Partial claims in the notes have not been checked yet. |
| [zieglermobius](zieglermobius/STATUS.md) | Ziegler's Möbius function conjecture for lattices of length four | In progress. |
| [mahler](mahler/STATUS.md) | Mahler's volume product conjecture | Nothing new from us. The agent found that the conjecture was settled by other people in 2026, in every dimension with equality cases (OpenAI manuscripts of 22 September 2026; Chen–Li–Xi–Xu, arXiv:2605.09334, for general bodies in dimension three; Fradelizi–Lin, arXiv:2612.35348), and stopped. The note records what it read and what it did not check. |
| [sylvester](sylvester/PROOF.md) | Sylvester–Blaschke random simplex conjecture | Partial; the conjecture stays open for every dimension from three up. In dimension three it is proved for every convex body with more symmetry than a tetrahedron allows (all centrally symmetric bodies, all bodies of revolution), conditional on an October 2026 preprint that simplices maximise the isotropic constant. Some unconditional statements as well. An independent AI [referee](sylvester-review/REPORT.md) rederived every step and found no error; it did not referee the preprint. Not yet reviewed by a human expert. |
| [thomas](thomas/PROOF.md) | Thomas's reduct conjecture (1991), stable case | **The stable case: full proof, refereed. The conjecture in general is not solved.** Theorem: every countable stable structure that is homogeneous in a finite relational language has only finitely many reducts (and the same for ω-categorical ω-stable structures interpretable in (Q;<)), answering two questions of Bodirsky and Bodor (arXiv:1810.05657, Section 10). An independent AI [referee](thomas-review/REPORT.md) rederived every step and found no error. It rests on classical structure theory (Lachlan; Cherlin–Harrington–Lachlan; Hrushovski) used as later papers quote it. No earlier proof was found, but two likely sources could not be read, so novelty is not established. Not yet reviewed by a human expert. |
| [slicing3d](slicing3d/PROOF.md) | Sharp slicing conjecture for origin-symmetric bodies (the cube maximises the isotropic constant) | Partial; the conjecture stays open for n ≥ 3. Proposed proofs that the cube is a strict local maximiser in every dimension with an explicit neighbourhood, that the conjecture holds in R³ for symmetric polytopes with at most 8 facets, and that the octahedron in R³ is another strict local maximiser (so local arguments alone cannot settle it). An independent AI [referee](slicing3d-review/REPORT.md) rederived all of it, rechecked the exact certificate with its own code and found no error; the simplex statement is superseded if the October 2026 preprint is correct. Not yet reviewed by a human expert. |
| [riesz](riesz/PROOF.md) | Which convex bodies admit a Riesz basis of exponentials | Partial. Other people settled the disk, balls, smooth bodies and triangles (Ortega-Cerdà, arXiv:2609.18426; Wan, arXiv:2609.16674) and the necessary condition for all convex bodies (Chen–Zheng, arXiv:2612.33279). Ours: a sufficient condition for centrally symmetric polytopes with centrally symmetric facets whose facet translation vectors generate a group of rank at most d+1; new only from dimension four up. An independent AI [referee](riesz-review/REPORT.md) rederived every step and found no gap; it rates the result a modest extension of Grepstad–Lev. Not yet reviewed by a human expert. |
| bangplank | Bang's affine plank conjecture | Nothing from us: the agent found it was proved by others in December 2026 (contribution of A. Balitskiy and D. Krachun, hexagonmath.org/2612.01526) and stopped. |
| [hutchmunch2](hutchmunch2/PROOF.md) | Hutchcroft–Münch conjecture (second attempt) | Partial; the statement for every vertex stays open. Proposed proofs that the diffusive bound holds for an average vertex of every finite graph with nonnegative Ollivier curvature (triangles allowed), and at every vertex of a transitive graph with explicit constants. Independent internal review in progress. |
| [congruentproj](congruentproj/PROOF.md) | Gardner's Problem 3.2, direct version: if all 2-dimensional projections of two convex bodies are directly congruent, are the bodies translates of each other up to reflection in the origin? | **Proved, but not new: an independent second proof.** The same theorem was posted four weeks earlier by Yiheng Fang (Zenodo, 27 November 2026; hexagonmath.org/2612.00158v1), which the author's search missed and the independent AI [referee](congruentproj-review/REPORT.md) found. The referee and the coordinating session each rederived every step and found no gap. Possibly still of interest: a more elementary method, and a version for C^{1,1} functions. |
| [thomas2](thomas2/PROOF.md) | Thomas's conjecture, linear route (finite length of permutation modules, after a question of Evans) | Partial; Thomas's conjecture is not solved. Proposed theorem: if a group contains an extremely amenable oligomorphic group whose point stabilisers have infinite primitive orbits, then every permutation module F[M^k] has finite length; it covers free amalgamation classes of any arity and the homogeneous partial orders, which earlier work left open. An independent AI [referee](thomas2-review/REPORT.md) rederived every step and found no error; it is a partial answer to Evans's question, not progress on Thomas's conjecture itself, and the novelty of the finite-cover theorem is uncertain. Not yet reviewed by a human expert. |
| [sylvester-uncond](sylvester-uncond/PROOF.md) | Sylvester–Blaschke conjecture in R³ for bodies with symmetry, without the October 2026 preprint | Partial for the conjecture (general bodies stay open). Proposed unconditional proof that S(K) < S(tetrahedron) for every convex body in R³ whose affine symmetry group does not embed in the tetrahedron's (all centrally symmetric bodies, all bodies with a rotation of order ≥ 4, including bodies of revolution), with explicit bounds for the isotropic constant in these classes. An independent AI [referee](sylvester-uncond-review/REPORT.md) rederived the new sections, recomputed the key polynomial independently and found no error; no step uses a 2026 preprint. A better symmetric bound was announced without details by Kipp and Milman (arXiv:2611.41211). Not yet reviewed by a human expert. |
| [driftpoints](driftpoints/PROOF.md) | Mörters–Peres open problem 1(d): which drifts make four-dimensional Brownian motion self-intersect | **Claimed solution of the modulus-of-continuity version, not yet refereed.** For moduli √h·L(h): drifts creating double points exist if ∫ L(h)⁻⁵ dh/h converges, and (for regular L) no drift of that modulus does if it diverges; for L = (log(e/h))^p the critical exponent is p = 1/5. The earlier note had p ≤ 1/8 harmless and p > 1/4 harmful. The lower bound has no numerical check. A characterisation of individual drifts is not claimed. Independent internal review in progress. |
| kalai3d | Kalai's 3^d conjecture on faces of centrally symmetric polytopes | Not solved; [working notes](kalai3d/STATUS.md) only, unchecked. The agent was stopped. Dimension 5 was settled by other people in December 2026 (see the notes for the reference). |
| [gardnerperim](gardnerperim/PROOF.md) | Gardner's Problem 7.6: do the perimeters of all central plane sections determine an origin-symmetric convex body in R³? | **Claimed disproof, not yet refereed; treat as unverified.** A non-constructive bifurcation argument for the existence of two different (and non-congruent) smooth origin-symmetric convex bodies with equal central section perimeters. No explicit pair is given, the analytic estimates are long, and the numerical checks are floating point only. Independent internal review in progress. |

## Credits: what is not ours

Every question here was posed by other people, and each file names its source. The
results below also rest directly on earlier work:

- **hurwitz**: the key formula and all genus-zero root results are due to Bowen Zuo and Xiaojuan Luo
  ([arXiv:2612.31266](https://arxiv.org/abs/2612.31266)), building on Bonzom, Chapuy, Charbonnier and
  Garcia-Failde ([arXiv:2206.14768](https://arxiv.org/abs/2206.14768)).
- **pureo**: the proof for simple matroids and for equal class sizes comes from the public repository
  [alandaitch/stanley-corank3](https://github.com/alandaitch/stanley-corank3).
- **meyer**: the upper bound uses theorems of Klartag–Lehec, Zhang and Blaschke–Santaló and was already in an
  earlier note in this repository. It also follows from a theorem of J. Hosle
  ([arXiv:2607.10881](https://arxiv.org/abs/2607.10881)). Using random polytopes to make every projection
  large goes back to K. Ball, *Shadows of convex bodies* (1991).
- **ellipse6**: the five-element result is due to Adaricheva et al.
  ([arXiv:2206.05636](https://arxiv.org/abs/2206.05636)). The seven-element example comes from an earlier
  note in this repository, `research/major-open-problems-2026-12-16/geometry/adaricheva-ellipse-obstruction-seven-elements.md`.
- **universalbp**: the conjecture and the earlier bound n^(2−o(1)) are due to Alecu, Lozin and Malyshev. The bound
  n²/log n comes from an earlier note in this repository.
- **races**: both halves come from earlier drafts in this repository, starting from the constructions of
  Fox, Kravitz and Zhang ([arXiv:2506.05691](https://arxiv.org/abs/2506.05691)).
- **sylvester**: the main results rest on the theorem that simplices maximise the isotropic constant, from the OpenAI
  preprint "A sharp entropy bound and the simplex inequality for isotropic constants" (5 October 2026), which we
  have not refereed. The planar case is classical (Blaschke; Campi, Colesanti and Gronchi), and the value for the
  tetrahedron is due to Buchta and Reitzner.
- **tsuchiya**: the conjecture, the reduction to condition (T) (Proposition 2.7), the cases d − r even and d − r = 3, and a
  computer verification for d ≤ 1000 are all due to A. Tsuchiya ([arXiv:1501.02138](https://arxiv.org/abs/1501.02138)),
  using Hibi's inequality and Higashitani's theorem.
- **riesz**: the proof follows the scheme of Grepstad and Lev ([arXiv:1602.00495](https://arxiv.org/abs/1602.00495)) and uses
  Avdonin's theorem; the converse in the corollary is entirely due to Chen and Zheng
  ([arXiv:2612.33279](https://arxiv.org/abs/2612.33279)).
- **slicing3d**: the simplex statement also follows from the October 2026 preprint cited under sylvester; necessary
  conditions for local maximisers are due to Kipp ([arXiv:2407.01353](https://arxiv.org/abs/2407.01353)).
- **hutchmunch2**: the conjecture is due to Hutchcroft and Münch ([arXiv:2512.03968](https://arxiv.org/abs/2512.03968)), who
  proved doubling for transitive graphs without explicit constants. Polynomial growth and the cases with few triangles
  are due to the authors of arXiv:2612.08697, arXiv:2612.15157 and arXiv:2612.20944; the Bakry–Émery version was settled in
  arXiv:2607.15522.
- **congruentproj**: **the theorem is Yiheng Fang's** (*Determining convex bodies from directly congruent planar shadows*, Zenodo record 24591325, 27 November 2026; [hexagonmath.org/2612.00158v1](https://hexagonmath.org/2612.00158v1)); ours is a later independent proof. The problem is R. J. Gardner's (Geometric Tomography, Problem 3.2, and his 2026 update). Earlier results
  it builds on or extends: Golubyatnikov; Myroshnychenko (2016, the case with no symmetric projections);
  Myroshnychenko–Ryabogin (polytopes); Ryabogin; Zhang (counterexamples when reflections are allowed);
  Myroshnychenko–Ryabogin–Saroglou ([arXiv:2609.27192](https://arxiv.org/abs/2609.27192)).
- **thomas2**: the method of the key lemma (exactness of coinvariants) is D. Evans's, and the tournament case is already in Yang–Bojańczyk–Klin; finite covers were studied by Evans–Rashwan, Ziegler, Ivanov and Pastori. The question is D. Evans's ([arXiv:2603.29606](https://arxiv.org/abs/2603.29606), Question 1.2); the case of
  binary free amalgamation classes with a generic order is due to Yang, Bojańczyk and Klin
  ([arXiv:2605.21681](https://arxiv.org/abs/2605.21681)); the Ramsey theorems used for the examples are cited, not reproved
  (Hubička–Nešetřil, [arXiv:1705.02379](https://arxiv.org/abs/1705.02379), and classical results).
- **sylvester-uncond**: classical inputs cited and not reproved: Buchta–Reitzner, Kingman, the planar theorem
  (Campi–Colesanti–Gronchi; Saroglou), K. Ball (1988), Meckes for the planar symmetric bound. If the October 2026
  preprint is correct, its theorem contains the homothetic-section bound proved here by a different argument.
- **driftpoints**: the problem is from Mörters and Peres, *Brownian Motion*. The main external input is a theorem of
  Khoshnevisan and Xiao ([arXiv:0706.4164](https://arxiv.org/abs/0706.4164)); the case of constant L is due to Peres and
  Sousi ([arXiv:1010.2987](https://arxiv.org/abs/1010.2987)).
- **gardnerperim**: the problem is R. J. Gardner's (*Geometric Tomography*, Problem 7.6). Known uniqueness results it must
  be consistent with: Yaskin (polytopes), Howard–Nazarov–Ryabogin–Zvavitch (bodies of revolution).
