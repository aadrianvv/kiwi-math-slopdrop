# Referee report on `kleek22-affine/PROOF.md` (affine case of Klee's K22)

*AI-generated referee report. Neither the text under review nor this report has been peer reviewed by a human.*

**Verdict, main theorem** (exactly r+1 facets, 2 ≤ n ≤ r, polytopes and convex bodies): **the consolidated text is a complete and correct proof.** No gap found, no mathematical repair needed.

**Verdict, form (†)** (at most r+1 facets): **correct and complete as written.** The mixed gluing of charts of sizes N and N−1, which the author had not tested, was tested here in exact arithmetic and passes (Section 4.2).

All changes proposed in Section 5 concern wording. The one I would insist on: say in Lemma 10 that π is irrational. The weakest (least redundant) step is Lemma 7 together with its use through Proposition 8 and Corollary 9: the finite chart family is obtained by pure existence, so it cannot be cross-checked by a computation; I rederived it line by line and tested it over a non-archimedean field.

Text reviewed: PROOF.md, 52013 bytes, as of 23 Dec 01:29. Notation as there: N = r+1 = k(n+1)+s, d = N−k = kn+s.

## 1. The question (§0)

Opened: retyped edition, K22 on PDF p. 60 (printed 56), Grünbaum's comments on p. 61; and an extracted-text copy of Klee's Acta paper (introduction, Prop. 4.1, Thm 4.2 and the text around them).

* **Quotation, notation, bounds: correct.** A^f is for polyhedra, ξ^{a,f} for bodies; both ask for "having r+1 maximal faces" (exactly) and "proper section" = intersection with a flat meeting the relative interior. The "at most" wording occurs only in Davis's result (Acta 4.1). The author separates the two correctly.
* **The two slips: both attributions are right.** (a) The display "ξ^{a,f}(n,r) = A^f(n,r) ≤ r" conflicts with the sentence after it, which leaves A^f(2,5) = ξ^{a,f}(2,5) open; only "≤" is trivial. This is the author's own (correct) inference; Grünbaum does not mention it. (b) "equal to r or to 5" should be "to r or to 4": said by Grünbaum, and confirmed by the Acta paper ("I do not know whether ξ(2,5) is equal to 4 or to 5").
* **Boundedness.** K22 does not say that a "convex polyhedron" is bounded; the table in 0.2 inserts "(bounded)". For the *targets* this is forced by Davis's remark on the same page (sections of a simplex). For the *universal* P it does not matter: the proof of Prop. 1 uses neither compactness nor closedness of K, only convexity and interior points, so the lower bound also holds for unbounded polyhedra and the value is the same under either reading. Worth one sentence.
* **The theorem answers the affine part of K22 for facets** for all pairs in question, and settles both explicit doubts: A^f(2,5) = 4 = ξ^{a,f}(2,5). It does not touch S^f, nor A^v for n ≥ 3; the text says so.

## 2. Statement-by-statement record

"OK" = stated precisely, objects defined before use, and the proof proves exactly the statement; I rederived every displayed identity.

| Statement | Result | Where the hypotheses are used |
|---|---|---|
| **Prop. 1** (a) gauge locally Lipschitz | OK. The convex-combination identity and \|(t/s)(q−p)\| = ρ check; joint Lipschitz constant on B(p₀,ρ)×bounded sets | interior point p₀ |
| (b) section map | OK, also for non-injective A (gauge may vanish) | p ∈ int K |
| (c) coordinates | OK. Ω open because each u_i has positive distance to the hull of the others; the w_ij are independent since the facet hyperplane misses 0; L is block diagonal with invertible n×n blocks | exactly N facets, convex position |
| (d) conclusion | OK for bodies and polytopes alike. "Proper" gives φ(0) ∈ int K and aff(K∩E) = E; it is needed there. Measure-zero argument complete | proper; (n+1)d < nN |
| Remark (non-proper, polytopes) | OK: finitely many faces, a finite union of null sets does not contain O. For bodies there may be uncountably many faces, so the restriction in §12 is right (Klee treats only d = n+1, where non-proper sections of dimension n are countably many) | P has finitely many faces |
| ⌈nN/(n+1)⌉ = N−k = kn+s | OK | |
| **Lemma 2** | OK. John's theorem in the non-symmetric form B ⊂ Q ⊂ nB; polar gives (2.1). (iii): a repeated point changes neither the hull nor Q_U | |
| **Lemma 3** | OK | (2.1) only for "u_i span ℝⁿ"; λ_i > 0 for φ(w) ≥ 0 ⇔ w ∈ Q_U |
| Types I, II_m | OK. Type II: k−1 independent rows vanish on M₊, E has a strictly positive point, so dim E = N−k−(m−1) | the chart covers some U |
| §3 field, Łoś, transfer | OK. (2.1) and convex position are written as first-order formulas with n, N fixed | |
| **Lemma 4** | OK. max_i ū_i·v ≥ 1/n for every real unit v puts 0 in the interior of conv{ū_i}; det of standard parts = standard part of det | second part: convex position |
| **§4.1** relation rows, weights, extension, rank, criterion | OK. The order T_{k−1},…,T_1 and "pivot in a later block or B∪S" make both recursions well founded. The criterion produces z⁰ in K and transfers one sentence with rational coefficients, so "type I" is a property of the real chart, as needed | (4.1); chart rational |
| **Lemma 5** | OK. \|R\B\| ≥ n+1+s ≥ n+2 before each step; the pivot is outside B and stays in R. Repetitions harmless (indices are used) | s ≥ 1 for \|R\B\| ≥ n+2 and for the point v |
| **Lemma 6** case 1, 2 | OK. In case 2, λ_{y₀} = \|β_{y₀}\| is independent of the weights on B, so there is no circularity | |
| case 3 | OK. α_b > 0 infinitesimal is allowed: D is chosen from the finite number β_{y₀}κ_b only, so D is an ordinary positive rational; α′_b > 0 lies between ⅔α_b and 2α_b; (4.2) checks. h has entries in {0,±1,−D}; all weights finite and > 0 | y₁ with β < 0 exists: **convex position over K** (b ∉ T_j) |
| case 4 | OK. M₊ meets no T_j and no pivot; m = 1 would give b = 0 | m ≥ 2: Lemma 4, second part |
| exhaustion; m ≤ n | OK: not 1, not 2, not 3 is literally 4; a pivot x ∈ B in case 4 has α_x = 0 exactly | |
| **Lemma 7** | OK, see 3.1 | bar-basis: κ finite; maximality over finitely many partitions |
| **Prop. 8** | OK. Before each of the k−2 steps \|R\G\| ≥ 2n+2; earlier pivots lie in later blocks or in W = B ∪ C, also after B replaces G | (B): convex position; k ≥ 2 |
| **Cor. 9** | OK, see 3.2 | rationality ⇒ countability |
| **Lemma 10** | OK, see 3.3 | m ≤ n (top frequency n−1); π irrational |
| **Lemma 11** | OK. Cone inclusion, image formula, order μ then η all check. F ≠ ∅ is tacit | recession cone full-dimensional |
| **Prop. 12** | OK, see 3.4 | d ≥ 2n only for dim E₀ ≥ 2 |
| **§10** | OK, see 3.6 | |

## 3. The points singled out in the task

**3.1 Lemma 7.** In a shortest directed cycle, a chord y_j→x_i (i ≢ j+1) closes a cycle avoiding x_{j+1}, and a chord x_j→y_i (i ≠ j) one avoiding y_j; both are strictly shorter. This includes l = 1 (nothing to prove) and l = 2. So κ̄[I,J] and β*[J,I] are monomial real matrices, det κ[I,J] is a unit, det β[J,I] = ∏‖x_j‖·unit is infinite.
Then B′ = (B∖J)∪I is a bar-basis, C′ = W∖B′ and |det C′| exceeds |det C|: contradiction with the maximum over partitions **whose B is a bar-basis**. Every vertex has an out-arc because ‖x‖ is attained and the first coordinate of ŷ is 1. Hence some x ∈ B is a finite pivot, and case 4 gives α_x = 0, m ≤ n. Correct.
The general cycle length is not decoration: random tuples showed only l = 1, but `exchange_l2.py` exhibits an n = 3 configuration (y₁,y₁′ ≈ x₂; y₂,y₂′ ≈ x₁) with all pivots infinite and shortest cycle of length 2.

**3.2 Compactness.** For fixed (𝒞,c), Θ_{𝒞,c}(U) is one existential formula in the nN coordinates of U; 𝒞 is not quantified. Rational charts of an allowed type times integers c are countable. If no finite list suffices, the U_ν define U ∈ K^{nN}; Łoś puts U in 𝒰(K), Prop. 8 gives a chart with finitely many finite weights, hence an integer c,
hence Θ_{π_{ν₀}}(U), hence Θ_{π_{ν₀}}(U_ν) for an 𝓕-large, so infinite, set of ν: contradiction. "Finite and possibly infinitesimal" is what the formula 0 < λ_i ≤ c needs: no lower bound on λ_i is claimed or used (Prop. 12 uses only λ_i > 0 and λ_i ≤ c). Correct.

**3.3 Lemma 10.** Nodes of blocks m ≠ m′ coincide mod 2π only if m−m′ is a rational multiple of π. That this is impossible is the **irrationality of π; the text uses it without naming it** (repair W1). Foreign positivity then follows from the zero set of F_m. ∑_i f_{m,i} = 1 holds as an identity of affine functions (the coefficient sums vanish for 0 < j < m), not only on the curve.
Coefficient norm: (2/m)(∑_{j<m}(1−j/m)²)^{1/2} ≤ (2/m)√(m−1) ≤ 1. The margin is positive but not uniform in n (arb-certified least foreign value 5.6·10⁻⁴ for n = 3, 4·10⁻⁸ for n = 12); nothing in the proof needs uniformity.

**3.4 Proposition 12.** Order W,f → c_s → R → ε → L_s → g_s has no circularity: ε(i) uses the c_s, ε(ii) uses only W,f; L_s uses ε and R; g_s uses L_s, ε and F_s⁰ (that is, c′). (9.1): coordinates of f_m on the simplex W_{m′}(Δ_{m′}) are at least the minimum over its vertices, |ℓ_m(b)_i| ≤ |b| ≤ ε, coordinates sum to 1. Correct.
Same type: b_D ∈ ker ℓ_m because b ∈ N_m, so f̃_m(x) = δ exactly; equality in δ_i ≥ 0 is allowed and does occur (seen in the tests).
|y| ≤ 2√(n−1)+1+ε ≤ R, and y ∈ N_m by Step 1. Step 4: interiority of Φ(0) in P is proved, not assumed, so each section is proper and dim P = d. When only type I occurs, D = 0, N_1 = ℝ^d, and d ≥ 2 suffices for the c_s.

**3.5 The (†) lines.** *Lower bound*: a fortiori, since "at most" contains "exactly" (monotonicity is not even needed). *Upper bound*:
s ≥ 1: Cor. 9(A) is about all of 𝒰_N, repetitions included, so the same P serves. s = 0, k = 1: only simplices.
s = 0, k ≥ 2: N−1 = (k−1)(n+1)+n has remainder n ≥ 1 and quotient k−1 ≥ 1, so Cor. 9(A) applies to 𝒰_{N−1}; its charts have (N−1)−(k−1) = d; Prop. 12 is stated for charts of different sizes N_s, k_s and nowhere uses that they agree (the only shared data are d, n, c). Every n-polytope with at most N−1 facets is Q_U with U ∈ 𝒰_{N−1}. So one polytope of dimension d serves all. Correct.

**3.6 Coverage.** N ≥ n+1 gives k ≥ 1, 0 ≤ s ≤ n; the three rows of the table are exclusive and exhaustive, and d = kn+s = ⌈nN/(n+1)⌉ in each. s ≥ 1: d ≥ n+1 ≥ 3 ≥ 2. s = 0, k ≥ 2: d = kn ≥ 2n, so dim E₀ = (k−2)n+2 ≥ 2. For r < 2n+1 one has k = 1, d = r, as Klee says.

## 4. Tests

Own code, no code shared with the earlier scripts. Python with python-flint. Samples only; the proof does not rest on them.

### 4.1 Sections 3–6 over a true non-archimedean field: `nonarch_charts.py n k s count seed`
The ordered field ℚ(t), t a positive infinitesimal, replaces "a very small rational": finite, unit, infinitesimal and standard part are decided exactly. Checked for each tuple: bar-basis; Lemma 7 by enumerating all partitions, and for **every** partition with only infinite pivots the chord-free cycle, the unit det κ[I,J] and the infinite growth of |det C|; every finite pivot → chart of the predicted type;
(2.2), weights > 0 and finite, rank, z⁻; then the transfer: the same chart covers the *real* tuples U(10⁻³⁰), U(10⁻⁶⁰) with one bound c.

| arguments | N | tuples | charts found (one per finite pivot) | remarks |
|---|---|---|---|---|
| `2 2 0 1500 11` | 6 | 1500 | case 1: 1841; case 3: 1103 + 185 with α_b infinitesimal; II₂: 211 | 2988 exchanges; 446 tuples with a single finite pivot |
| `2 4 0 200 13` | 12 | 200 | case 1: 293; case 3: 118 + 35 infinitesimal; II₂: 8 | 450 exchanges |
| `3 2 0 400 12` | 8 | 400 | case 1: 687; case 2: 8; case 3: 141 + 37 infinitesimal; II₂: 40 | 1718 exchanges; 26 times Lemma 7(a); 104 single pivots |
| `3 3 0 80 14` | 12 | 80 | case 1: 153; case 2: 1; case 3: 23 + 2 infinitesimal; II₂: 13 | 409 exchanges |
| `4 2 0 2 15` | 10 | 2 | case 1: 4; case 3: 2 + 1 infinitesimal | 32 exchanges; a run with 15 tuples was stopped unfinished after 8 minutes |
| `2 3 1 300 16`, `3 3 2 60 17` | 10, 14 | 300, 60 | Lemma 5, type I | with repeated points in about 70% of the tuples |

No failure. Type II_m with m ≥ 3 did not turn up here; II₃ is covered in 4.2, larger m only by the older `full_glue.py`.

`exchange_l2.py`: the l = 2 example of 3.1.

### 4.2 Mixed gluing (†): `mixed_glue.py n k per seed [etafactor]`
Exact over ℚ, with rational data near the Fejér data. It uses the **full** blocks Ψ_s(P_s⁰) (all vertices enumerated), types I and every II_m of size N, and type I of size N−1 for targets with n+1,…,N−1 facets, filled up by repetition.
It checks every vertex of every block against every inequality of every chart, that each Ψ_s is an isomorphism, the pulled-back inequalities, exact facet numbers, interiority of φ(0), and dim P = d.

| arguments | N, d | targets by number of facets | charts (size, type) | exact inequalities | result |
|---|---|---|---|---|---|
| `2 2 8 2` | 6, 4 | 16 hexagons, 8 pentagons, 8 quadrilaterals, 8 triangles | (6,I) 8, (6,II₂) 7, (5,I) 21 | 142740 | pass |
| `2 3 3 3` | 9, 6 | 9-gons 6; 8-,7-,…,3-gons 3 each | (9,I) 3, (9,II₂) 3, (8,I) 18 | 412236 | pass |
| `2 4 2 5` | 12, 8 | 12-gons 4; 11-,…,3-gons 2 each | (12,I) 2, (12,II₂) 2, (11,I) 18 | 1782270 | pass |
| `3 2 4 4` | 8, 6 | 8 facets: 12; 7, 6, 5, 4 facets: 4 each | (8,I) 4, (8,II₂) 4, (8,II₃) 4, (7,I) 16 | 416832 | pass |
| `3 3 1 6` | 12, 9 | 12 facets: 3; 11,…,4 facets: 1 each | (12,I), (12,II₂), (12,II₃), (11,I) 8 | 829064 | pass |
| `2 2 2 1 1000`, `3 2 1 1 1000` | | negative control: g_s(F_s⁰) 1000 times too large | | 3979 resp. 26 violated | FAIL, as it should |

Tight inequalities between different charts occurred only for charts of equal type, as 3.4 predicts.

### 4.3 Lemma 10 with θ_m = m: `lemma10_arb.py 12`
Ball arithmetic, 200 bits, n = 2,…,12: foreign values certified > 0; f_mW_m = id, ∑f_{m,i} = 1 and coefficient norm ≤ 1 to 10⁻⁵⁰.

### 4.4 Reruns from copies
`check_repeat.py` (all five argument lists), `full_glue.py` (`2 2 3 3 5`, `3 2 3 3 5`, `4 2 2 2 1`, negative control `4 2 2 2 1 3`), `check_pivot.py 3 2 300 1`: outputs agree with the table in §13.

## 5. Wording (no mathematical repair among these)

**W1 (Lemma 10, should be done).** Replace "otherwise the nonzero integer m−m′ would be a rational multiple of π" by: "*otherwise m−m′ = 2π(i′/m′ − i/m + q) for some q ∈ ℤ; as m−m′ is a nonzero integer, π would be rational.*"

**W2 (0.2 / Prop. 1).** Add: "*K22 does not say that P is bounded. The proof of Proposition 1 does not use that K is bounded, so allowing unbounded P would not change the value.*"

**W3 (Lemma 11).** Say "*F ⊂ X a nonempty polyhedron*". The use in Prop. 12 is fine: E ∋ 0, and P_𝒞 ∋ λ since the chart covers a tuple.

**W4 (2.2, 4.1).** Say that for k = 1 there are no relation rows and no blocks (this happens for N < 2(n+1) and for the size-(N−1) charts with k = 2), and that in 2.2 "k" is the number of rows of the chart, which for the added charts in (†) is k−1.

**W5 (Case (†), Section 10).** After "all n-polytopes with at most N−1 facets" add "*(N−1 ≥ n+1 since k ≥ 2)*".

**W6 (Lemma 6, case 3).** Say why D is an ordinary rational: "*β_{y₀}κ_b is finite, so such a rational D exists; it does not depend on α_b, which may be infinitesimal.*" This is the point a reader will stop at.

**W7 (0.1).** The first slip is the author's inference, the second is Grünbaum's; the sentence "as Grünbaum's comment there says" could be read as covering both.

**W8 (letters with several meanings).** K (convex body; the field), E (flat; cone of a type II chart; E₀), D (rational in case 3; dimension in Lemma 10), B (ball B(p,ρ); bar-basis), R (index set; radius), W (index set; maps W_m), L (linear map; sets L_s), s (remainder; chart number), c (weight bound; unit vector; element of B; c_s), 𝓕/F (ultrafilter; Fejér kernel; polyhedron), N_m (subspace) beside N, N_s.
None causes an ambiguity that I could not resolve from context, but s, c and N in Prop. 12 slow the reader; e.g. chart numbers σ,τ, bound Λ, subspaces V_m.

**W9 (§13).** The line "Not tested by computer: … a gluing with charts of the two sizes N and N−1 together" can be replaced by a pointer to `mixed_glue.py`.

No false statement and no misprint affecting the meaning was found in the formulas of Sections 1–10.

## 6. Not checked

* No complete chart family for any (n,N) is known or was tested; Cor. 9 was checked by proof only.
* John's theorem, Łoś's theorem, irrationality of π: used as standard facts.
* Literature and priority: no search was made. Lindenstrauss 1966, Davis 1953, Melzak 1959, Shephard 1964 not read. The Acta paper was read only in the parts named in Section 1, in an extracted-text copy.
* §11 (relation to earlier texts) and §14 (credits) were read, not verified against the older files; the sibling drafts on similarity were not examined.
* In §13 only the runs listed in 4.4 were repeated.
