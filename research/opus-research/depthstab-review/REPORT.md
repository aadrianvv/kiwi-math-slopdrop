# Referee report on `depthstab/PROOF.md`

*AI-generated review. This is not human peer review.*

Text reviewed: [../depthstab/PROOF.md](../depthstab/PROOF.md) with `verify.py`, `verify.out`. Nothing in `depthstab` or `nsw-depth` was edited.
Notation: η = Π(P) − 1/(d+1), 𝓜_d = {L : Π(L) = 1/(d+1)}, ‖·‖ = total variation (supremum over sets).

## Verdicts

| Claim | Verdict |
|---|---|
| Lemma 1, Lemma 3, Lipschitz property | correct |
| Theorem 2(a): η ≤ dist(P,𝓜_d) ≤ 2dη for η < 1/(d(d+1)); constant max(2d,d²) for all η | correct |
| Theorem 2(b): structure | correct. "Possibly degenerate" is unnecessary, and the word "simplex" is asserted without proof; proof in point 4 |
| Theorem 2(c): linear order optimal, constant ≥ d | correct but not sharp: **for every d ≥ 2 the best constant is exactly 2d** (new here, proof below) |
| d = 1: dist = η | correct |
| Proposition 4: median not stable | correct, elementary; the wording needs a qualification (point 7) |
| Proposition 5: qualitative statement for s-concave measures | correct, given Section 3 of nsw-depth, which I rederived |
| Survey misquotes Grünbaum's equality case | correct for the arXiv source; both texts quoted in point 4 |
| "Solves Problem 4" | fair for the reading "maximal depth of arbitrary probability measures, bound 1/(d+1)". The question has no single precise form; see point 7 for what stays open |

I found no error. Repairs are of wording only, plus one strengthening.

## Strengthening found during the review: the constant 2d is sharp for d ≥ 2

The text leaves open the best constant between d and 2d. It is 2d for d ≥ 2 (and 1 for d = 1, as the text shows).

**Proposition.** Let d ≥ 2 and 0 < η ≤ 1/(3(d+1)(2d+1)). Let P have the following atoms; the first five lie in the plane of the first two coordinates (x,y).

 - A = (−4,4) and E = (4,4), mass ½(1/(d+1)+η) each;
 - B = (−1,0) and C = (1,0), mass 1/(d+1) − dη each;
 - D = (0,−4), mass (d+1)η;
 - G_k = 4e_k for 3 ≤ k ≤ d, mass 1/(d+1)+η each.

Then Π(P) = 1/(d+1)+η and dist(P,𝓜_d) = 2dη.

*Proof.* The masses add up to 1. Write z_3,…,z_d for the other coordinates and put

 f_B = −x−2y+½−Σz_k, f_C = x−2y+½−Σz_k, f_0 = 4y−½−Σz_k, f_k = 3z_k (3 ≤ k ≤ d).

Their sum is ½, so the d+1 open halfspaces {f>0} cover ℝ^d. Among the atoms they contain exactly {B,D}, {C,D}, {A,E}, {G_k}. Each has mass 1/(d+1)+η, so Π(P) ≤ 1/(d+1)+η.

*Lower bound for the distance.* Suppose L ∈ 𝓜_d and ‖P−L‖ = 2dη−ρ with ρ > 0. Take ε > 0 with 2dε < ρ and ε < 1/(d(d+1)). Apply Theorem 2(b) to L (whose excess is 0) with η′ = ε. This gives covering halfspaces H_i and disjoint convex V_i with
H_j∩V_i = ∅ for j ≠ i and L(V_i) > 1/(d+1)−dε. So P(V_i) > 1/(d+1)−2dη for all i.

Call B, C and the G_k heavy; there are d of them. A V_i without a heavy atom must contain both A and E: otherwise P(V_i) ≤ ½(1/(d+1)+η)+(d+1)η, which is at most 1/(d+1)−2dη for the stated η. So at most one V_i has no heavy atom. Hence
exactly one, V_0 ∋ A,E, has none, and each other one contains exactly one heavy atom. Call them V_B, V_C, V_{G_k}, with halfspaces H_B, H_C, H_{G_k}.

B and C lie in the triangle ADE (at y=0 the triangle is −2 ≤ x ≤ 2). Therefore D lies in no V_i:

 - if D ∈ V_0, then B ∈ V_0 by convexity, but B ∈ V_B;
 - if D ∈ V_B, then H_C contains none of A, E, D, hence not C, a contradiction; D ∈ V_C is symmetric;
 - if D ∈ V_{G_k}, then H_B contains none of A, E, D, hence not B, a contradiction.

So V_B and V_C contain only B and only C among the atoms, and
‖P−L‖ ≥ L(V_B∪V_C) − P(V_B∪V_C) > 2(1/(d+1)−dε) − 2(1/(d+1)−dη) = 2dη−2dε > 2dη−ρ, a contradiction. So dist ≥ 2dη.

Theorem 2(a) gives 2dη ≤ dist ≤ 2d(Π(P)−1/(d+1)) ≤ 2dη, so both statements hold with equality. ∎

So example (c) can be replaced by this one for d ≥ 2, and the "not claimed" item on the best constant can be deleted (for small η). Exact computation confirms the example for d = 2 and 3. For d ≥ 4 it rests on the proof.

## The numbered points

**1. The case of exactly d regions with at least their share.** Correct. Let i₀ be the one index outside J. A point with N ≥ 2 lies in two of the H_i, so in some H_i with i ∈ J, and it is not in V_i. The sets V_i ∪ (H_i∩{N≥2}), i ∈ J, are the H_i, so Σ_J p_i ≥ Σ_J q_i + o. With (2) this gives
‖P−L‖ ≤ Σ_J(p_i−1/(d+1)) < dη′. I also rederived (2) from Σq_i = 1−o. The remaining case j ≤ d−1 is where 2d comes from, and the example above attains it with j = d−1, o = (d+1)η.

**2. L(H_i) = 1/(d+1) and L ∈ 𝓜_d.** Correct. L is carried by ⋃V_j and V_j∩H_i = ∅ for j ≠ i, so the overlaps have L-mass 0. Every x lies in some H_i, and the closed halfspace with the same inner normal and x on its boundary lies in H_i, whether H_i is open or closed. So D(x;L) ≤ 1/(d+1) for
**all** x, not only for special halfspaces. With the universal bound Π(L) ≥ 1/(d+1) we get equality.

**3. Proposition 5 and Section 3 of nsw-depth.** The reliance is sound. Section 3 is stated for a minimising sequence, but the compactness part uses only that the P_n are full-dimensional and s-concave with a fixed finite s < 0. I rechecked:
the lower bound for g_n, the John normalisation, the growth bound G_n(x) ≥ (|x|+d)/(2d), Blaschke selection with a.e. convergence off countably many boundaries, and the dominating function (integrable because α > 0). The passage to s′ < 0 covers s ≥ 0. The defining inequality for the
original s passes to the limit for each triple of sets with Q(A)Q(B) > 0. The pull-back by T_n is legitimate because Π, s-concavity and total variation are affine invariant. For s = −∞ the claim uses Theorem 3 and Lemma 6 of nsw-depth; I reread both proofs and found no error.
For s = 1/d, Groemer's cone lies inside K while the text gives closeness only; "Groemer's theorem without rate" should say so.

**4. Grünbaum's equality case.** I read the paper (msp.org, open access). P. 1260, Remark (i):

> "From the proofs given, it is also easy to deduce that if 𝒞(K, αₙ+ε)=φ for all ε>0 then K is a simplex, and that 𝒞(m, 1/(n+1)+ε)=φ for all ε>0 only if the support of m is contained in the "vertex-regions" of some (possibly degenerate) simplex, and all the "vertex-regions" have the same measure."

(The mathematical symbols are restored from a garbled text layer.) The survey (arXiv source) says:

> "\citet{Grunbaum1960} also determined the collection of measures P∈𝒫(ℝ^d) such that Π(P)=1/(d+1)=inf{…} by showing that this can happen if and only if P is a uniform distribution on the vertices of a non-degenerate simplex in ℝ^d. In statistics, this result was observed independently by \citet[Lemma 6.3]{Donoho_Gasko1992}"

So the survey's sentence is not Grünbaum's and is false. The three-discs example is right. Shrink the triangle slightly towards its centroid; its three outward vertex cones then contain the three small discs in their interiors, and the three corresponding half-planes cover the plane with mass 1/3 each.
An even simpler counterexample is Lebesgue measure on [0,1] for d = 1.

 - *Vertex region* means, in Grünbaum's proof, ⋂_{j≠i} of the closed halfspaces opposite to the covering ones, i.e. the closed cone at vertex i pointing away from the simplex.
 - *The simplex in 2(b) is never degenerate.* The complements F_i of the H_i have empty intersection, while any d of them meet (V_i ≠ ∅). By Farkas there are λ_i ≥ 0 with Σλ_iu_i = 0 and Σλ_ic_i < 0 (H_i = {u_i·y > c_i}). By minimality all λ_i > 0 and the relation is unique up to scale, so the u_i span ℝ^d.
 Then T = {u_i·y ≥ c_i for all i} is a simplex with interior, and V_i is its closed outward vertex cone at the vertex opposite to facet i. Degeneration occurs only in the limit η′ → 0.
 - *Direction.* Grünbaum states "only if". The converse fails for degenerate simplices with overlapping regions (a Dirac mass, with the one-point simplex). Conversely a minimiser need not have equal masses in **closed** regions: for d = 1, uniform mass ½ on (−1,0) plus atoms ¼ at 0 and at 1 has Π = ½,
 but no pair (−∞,a], [b,∞) with a ≤ b has equal masses and carries the measure. PROOF.md uses only 𝓜_d = {Π = 1/(d+1)}, so nothing depends on this, but it should not present the Remark as an "if and only if" description.

**5. Open or closed halfspaces, atoms, lower-dimensional measures.** The survey defines the depth with closed halfspaces, as here, and the maximum is attained. Lemma 3 uses closed halfspaces for the depth, open ones for the cover, and only continuity from below; no regularity of P is needed. A P carried by a k-dimensional
flat, k < d, has Π ≥ 1/(k+1) ≥ 1/d, so η ≥ 1/(d(d+1)) and only the unrestricted part of (a) applies. There the ball B may have mass on hyperplanes; this is harmless because B lies in the open region V_0. In (b) the strict inequalities hold because c < 1/d is strict. All steps survive atoms.

**6. Lower bound and optimality.** |Π(P)−Π(L)| ≤ ‖P−L‖ is correct, and it alone shows that no bound o(η) is possible. In (c), Π(P) = 1/(d+1)+η is right, and atoms of L ∈ 𝓜_d have mass ≤ 1/(d+1), so dist ≥ dη. In fact 2d is needed for d ≥ 2 (above).

**7. Does it answer Problem 4?** The problem reads: "Does a variant of a stability result such as Theorem \ref{theorem:stability} hold for probability measures and depth medians?" The preceding sentence speaks of "stability theorems … for probability measures and the halfspace depth", and the survey's definition of stability asks for a bound δ(K,L) ≤ cε to
some minimiser L in *some* metric.

 - Total variation is a fair choice. For uniform measures P_K, P_C with C ⊂ K one has ‖P_K−P_C‖ = |KΔC|/|K|, exactly the quantity in Groemer's theorem. It is affine invariant, as Π is.
 - The distance to 𝓜_d is the right analogue of "distance to a cone". It would be empty if 𝓜_d were known only by its definition; Grünbaum's description and 2(b) give it content.
 - *Medians.* The most natural reading is that Π(P) is the depth of the median, so that the positive theorem is the answer. If the location of the median is meant, Proposition 4 correctly shows that a median of P need not be near a prescribed median of a nearby minimiser, and that uniqueness is irrelevant. This is an elementary effect of the
 non-uniqueness of the median, which the survey itself mentions for uniform measures on simplex vertices. The one-sided statement does hold and should be added: if δ = ‖P−L‖, every median x of P satisfies D(x;L) ≥ Π(L)−2δ. So medians of P are near-medians of L; for L uniform on the vertices of S and δ < 1/(2(d+1)) they lie in S.
 - *Not answered:* a rate for the sharp bounds in restricted classes, in particular log-concave and s-concave measures (Proposition 5 is qualitative and does not identify the minimisers).

 Recommended wording: "answers Problem 4 for the class of all Borel probability measures, the bound 1/(d+1) and total variation". "SOLVED" without this scope would be too strong.

**8. Novelty.** The proof is short, and a specialist could produce it quickly. Grünbaum's own proof of his Theorem 1 already contains the mechanism: Helly, a simplex, then the count m(⋂_{j≠i}H_j) ≥ 1−d/(d+1). Theorem 2(b) is that count with an error term.

 - Not anticipated in anything found: the two-sided linear estimate, the construction of L, and the sharp constant.
 - Anticipated: the bound (Rado, Birch, Grünbaum), the "only if" description of minimisers (Grünbaum), Lemma 3 (textbook).
 - arXiv:2410.12072 improves Groemer's exponent from 1/(2n²) to 1/(2n) for convex bodies and centroid sections. It has nothing for general measures.
 - Median breakdown results concern contamination of a fixed measure, not near-minimality of Π.
 - Also looked at: arXiv:2106.00616 and 2209.11445 (ray basis theorem, flag halfspaces), 2610.26108 (depth by translates of a body; its stability is in the testing body), 2612.19446 (centre points; only mentions tightness), 2507.06759, and a Zenodo working paper (Nov 2026, record 24364146) on Problem 12 of the same survey. The last five were searched for relevant passages, not read in full.

 Searched: web (general, and restricted to zenodo.org and hexagonmath.org), arXiv API, Crossref, OpenAlex, zbMATH Open, with "centerpoint theorem", "Tukey/halfspace depth", "Rado", "Grünbaum", "Helly", "stability", "near-extremal". Correct wording: "not found; elementary; may be folklore".

**9. Computations** (exact integer or rational arithmetic).

 - `planar_exact.cpp` (d = 2). For finitely supported P it computes Π in two independent ways: the depth at all vertices of the line arrangement, and the best cover by three half-planes. It computes dist(P,𝓜_2) exactly, from the identity
 dist(P,𝓜_d) = inf over covers by d+1 essential open halfspaces of Σ_i(1/(d+1)−P(V_i))₊. (≤: put the missing mass in each V_i. ≥: apply 2(b) to L ∈ 𝓜_d with η′ → 0.) Raising the bounding lines enlarges the V_i, so it is enough to use three concurrent lines avoiding the atoms.
 1600 configurations with 6 weights each (general, clustered, tiny-lattice, nearly collinear): no violation of η ≤ dist ≤ 4η, of the agreement of the two values of Π, or of the inequalities of 2(b) checked for every cover. Hill climbing for dist/η reached exactly 4, which led to the proposition above.
 - `spatial_exact.py` (feasibility decided by z3 over the rationals). The sharp example for d = 2 (η = 1/45, 1/100, 1/1000) and d = 3 (η = 1/84, 1/100, 1/1000) has dist/η = 4 and 6 exactly. For 30 random measures in ℝ³, 25 with η < 1/12: the cover value and a direct depth computation of Π agree, and η ≤ dist ≤ 6η always.
 - The author's `verify.py` reruns with identical output. Its test (4) uses an upper bound for the distance only.

Commands: `g++ -O2 -o planar_exact planar_exact.cpp`, then the lines shown in `planar_exact.out`; `python3 spatial_exact.py 30` (needs numpy and z3; output in `spatial_exact.out`).

## Suggested changes to PROOF.md

1. Replace (c) by the sharp example for d ≥ 2 and state the best constant: 1 for d = 1, 2d for d ≥ 2 (small η).
2. In (b) drop "possibly degenerate" and add the Farkas argument of point 4.
3. State the scope of "SOLVED" as in point 7, and add the one-sided statement on medians.
4. Say that Grünbaum's Remark is an "only if", and credit his proof for the counting mechanism.

## Not checked

- Groemer (2000) was not read; it is quoted through the survey and arXiv:2410.12072.
- Donoho–Gasko (1992), Lemma 6.3: Project Euclid returned a bot-protection page to one automated request, so I stopped. Secondary sources cite the lemma for the bound 1/(d+1); I could not check what it says about equality.
- The published journal version of the survey was not compared with the arXiv source, so the misquotation is confirmed for arXiv only.
- Rado (1946), Birch (1959), Toth's book on measures of symmetry and Nagy's 2025 review were not read. One arXiv query timed out, two others returned nothing, and one zbMATH query failed.
- Sharpness of the constant for η not small, and of d² in the unrestricted range, was not studied. No computation was done for d ≥ 4.
