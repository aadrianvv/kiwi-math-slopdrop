# Referee report on `thomas-order/PROOF.md` (Thomas's conjecture for structures interpretable in (ℚ;<))

*AI-generated referee report (23 December 2026). Not a human peer review, not a formal verification. The text under review was not edited.*

## 1. Verdict

**CORRECT, conditional on the cited theorems.** I rederived every step of §§1–10 looking for an error and found none. No repair is needed for validity.
Section 5 lists small clarifications, and gives a proof that replaces the one citation quoted from memory, (DM), by the classical bound of Bochert.

* The theorem rests on published inputs that I compared with their text but did not re-prove: Simon's rank-1 classification (arXiv:1807.07102, §§3, 4, 6.1–6.3),
  which itself uses Theorem 6.14 of Simon's "Linear orders in NIP structures", and the Zilber / Cherlin–Harrington–Lachlan classification of strictly minimal sets.
* **Weakest point:** Lemma 5.1, unstable case. It is the only place where an error in a cited source would matter, and one short proof in this text carries it.
  If it failed, §§1–4 (supports, Theorem B, Lemma 3.1, exchange, matching) would survive, and so would §§7–10 for any H and K_i whose towers have pure or finite fibres.
* The three steps the author distrusts most (8.1; 4.3 and 6.2 Step 3; 5.1) are all right as written.
* Only AI agents have checked this proof. A human model theorist should read §§4–8 before any public claim.

## 2. Statement and reductions (§§1–2)

| Item | Verdict and reason |
|---|---|
| Two forms of T | Right. Open subgroups of G are the G_(A), so each G-orbit is [ℚ]^k. A structure interpreted with parameters e carries an action of G_(e) ≅ G^(r+1), and the diagonal G still has finitely many orbits on every power. Conversely ⊔[ℚ]^(k_i) with all invariant relations is interpretable. Reducts correspond to closed supergroups by ω-categoricity |
| 1.1 | (a) rederived, including the case p = −∞. (b), (c) follow |
| Class 𝔈 | It is defined by "closed, with a continuous G → H having finitely many orbits". So it is closed under closed supergroups (reducts), under H ↦ H_z (use the diagonal of G_(supp z)), and under finite-index open subgroups. Imaginaries are built in as sorts. No homogeneity of a reduct is assumed anywhere |
| 1.2, (1), (2) | Right. Finite H_b-orbits are fixed pointwise by G_(supp b) by 1.1(c). (2) counts positions of at most d support points relative to ℓ points |
| 1.4 rank and NIP | Proved in the text, not only cited, and for every H in 𝔈, hence for all reducts and all K_i. I redid the induction: the new point of supp(d) outside S′ lies in supp(c) and is disjoint from the n points outside S′ ∪ supp(d). NIP: polynomially many types over m parameters exclude 2^m |
| 2.1 and finiteness | Right. Each E_n takes finitely many values, so orbit systems form a compact space. A limit system has the extension property, so it is the orbit system of a closed group in X. An infinite X gives distinct K_i → H, and passing to the closed join L_i reduces to (Above) and (Below). Hence X is compact with every point isolated, so finite, not merely discrete. It applies verbatim here: nothing in it uses stability |
| 2.2 Theorem B | Rederived (canonisation, Step 1, Step 2 with its order of treatment). At most 2N extra points, uniformly in y. Right |

## 3. Lemma by lemma (§§3–10)

| Item | Statement in my words; where the hypotheses enter | Verdict |
|---|---|---|
| 3.1 | An invariant dense order contains an interval that is one G_(A)-orbit {x_q : q ∈ I}. Take (A,u,v) with least r = max of supp(z) outside A. If r ≥ 2, an invariant order on a box of ℚ^r has a leading coordinate; freezing it puts that point into the support of everything between, so r drops. If r = 1, the elements near y_q form a finite convex set; density makes it a single point | right |
| 3.2 | Pair-transitivity plus 3.1 gives transitivity on increasing m-tuples. Needs G_(supp s) ≤ L | right |
| 4.1 linear | The exceptional set Δ(J′) is monotone in J′ and has at most d elements, so it stabilises. Uses transitivity on pairs, 3.1 and a bounded support size | right |
| 4.1 circular | Minimal exceptional sets are pairwise disjoint, so there is exactly one, or P is everything | right |
| 4.1 Sym | Polynomial index in Sym(U), then (DM). The sets Δ_U increase with U and have at most d elements | right; see 5.1 below for (DM) |
| 4.2 exchange | Finitely many pieces plus finiteness of acl(bf₁) ∩ F′ | right |
| 4.3 linear and circular | Rederived in full. β′ = hβ_b h⁻¹ sends x_q to y_φ(q) with φ(q) ∈ A″ ∪ {q}. Here q ∈ supp(y_q) needs injectivity, and φ is injective, so φ(q) = q near p with finitely many exceptions. Both maps are monotone bijections between open intervals, hence continuous, and the two limits conflict | right |
| 4.3 Sym | Third-conjugate argument. In (ii), b‴ ⊥_Z b′b″x gives x ⊥_(b′) b‴ | right |
| 5.1 stable | An affine or projective geometry gives at least 2^(n(n−1)) orbits on 2n-tuples, against exp(O(n log n)) | right |
| 5.1 unstable | (U) and (D) are applied over the class code e. L_e has finite index, so it contains the image of G_(A₀). (D) moves any increasing n-type into J, where all increasing n-tuples are conjugate, so L_e is dense in Aut(V, order). Then acl(v) ∩ V = {v}, so π is injective on V. No finite-index open subgroups, so L_e is normal in L | right, given (U), (D) |
| 6.1 | Quotient by interalgebraicity, then the finest finite invariant relation. Uses Lemma 2.6 of Simon | right |
| 6.2 Step 1 | w exists with a ⊥ w and a pure t ∈ acl(aw). The map π : D₁ → D need not be onto; this is harmless because D is one orbit | right |
| 6.2 Step 2 | n+1 independent conjugates over a have total rank at most n over w̄, so two of them are matched | right |
| 6.2 Step 3 | Reflexivity: u′ ⊥ fu and u′ ⊥_(fu) B give u′ ⊥ fuB. The Claim: both transfers use f′ ∉ acl(u′u°u*) and f° ∉ acl(u°uu*), which follow from independence. Transitivity then follows with f* itself as witness | right |
| 6.2 Step 4 | e ∈ acl(aw) ∩ acl(aw′) = acl(a), and rk(e) = 1 | right |
| 6.3–6.5 | Rank drops by one each time. 6.4 applies 4.3 with the two sets exchanged. In 6.5, separation relations are not 4-transitive | right |
| 7, 7.1 | Tower. H → H restricted to S′ is open once the image is closed | right |
| 7.2 | The matching ≈ and the finite set of classes in T_* describe Y completely. In the induction the pieces agree because g and y both preserve ≈, the order and T_* | right |
| 7.3 | Everything in 7.2 is read off orbits on pairs | right |
| 8.1, V^a open in V (finite type) | See section 4 | right |
| 8.1, back-and-forth | Goodness passes to (ae, a*e*) because L_(D) ≤ P_ae. Uses only that P is open for tuples of M | right |
| 9.1 | Infinite layers have no finite continuous quotient. In finite layers every closed Y′ between ker θ and Y_m is normalised by G_(c), so Theorem B bounds them. The hypothesis that O contains the image of G_(s̄) is really used | right |
| 10.1–10.2 | For K_i ≤ H purity is recovered from orbits on (t, f₁,…,f₄) by 3.2 and 6.5; then V_i = V by 7.3 | right |
| 10.3, K_i ≥ H | K̂_i = ĤU is constant with the limit orbits, so it equals Ĥ | right |
| 10.3, K_i ≤ H | N* and s̄′ depend on R and s̄, not on i. So one k ∈ K̂_i agreeing with v on s̄ ∪ s̄′ ∪ F_s̄ gives v ∈ U on F_s̄ | right |

**Lemma 3.1 on examples (by hand).** Lexicographic ℚ×ℚ and either lexicographic order on [ℚ]²: fix the leading coordinate, and the intervals are copies of gaps. Two copies of ℚ placed one after the other: immediate.
Interleaving the two copies in ℚ×{0,1} gives (q,0),(q,1) adjacent, so the order is not dense; this is exactly what the finite convex set Z_q rules out. Circular orders: remove a point. Orders on imaginaries: only supports are used, so nothing changes.

## 4. Proposition 8.1, finite type, in detail

1. If [V:V^a] = ∞, Theorem B gives consecutive closed G_(c)-invariant groups E < E′ of infinite index between V^a and V.
2. If every coset Ey were G_(c)-invariant, every open O with E ≤ O ≤ E′ would be invariant, so O ∈ {E,E′}. E is the intersection of such O, so E would be open: contradiction.
3. The stabiliser of a coset is a proper closed subgroup of G_(c). So some g supported in a compact interval N inside one gap moves a coset. Then z = y·g y⁻¹ g⁻¹ lies in E′ but not in E ⊇ V^a, and it is trivial on F_t when supp(t) misses N.
4. Conjugates z_j by g_j ∈ G_(c) ≤ H_a have disjoint supports, and z_i is trivial on U_j because supp(π(U_j)) ∩ Γ ⊂ K_j.
5. If q ∈ H_(Q) carried k_ε a to k_ε′ a with ε_j = 1, ε′_j = 0, then k_ε′⁻¹ q k_ε ∈ H_a is the identity on W_j and equals z_j on U_j. This contradicts (6). The case ε_j = 0, ε′_j = 1 is symmetric.
6. So H_(Q) has at least 2^r orbits on Ha, but (2) allows at most c₀(2r|X|+1)^d. The constants do not depend on r. Correct.

## 5. Cited theorems against their sources; repairs and clarifications

| Item | Comparison |
|---|---|
| (R) | Matches Prop. 2.4, Lemmas 2.5, 2.6, 2.8 and Def. 2.7. Hypotheses: ω-categorical and finite rank (Section 2 assumes ω-categorical throughout). Rank is Def. 2.1, the one used in 1.4. Points (1)–(5) are quoted there from Cherlin–Hrushovski |
| (S) | Matches Prop. 2.11 and Fact 2.10: rank 1, primitive, stable, ω-categorical. No finite homogeneity |
| (U) | Matches. The standing assumption (⋆) of §6.3 is "ω-categorical, rank 1, primitive, unstable NIP". Claim 3: finitely many E-classes. Claim 4: 0-definable π with finite fibres mapping each class onto M. Theorem 6.5: each class carries an e-definable linear or circular order, minimal over e. The text uses no more than this, and does not need independence of the classes or the local structure of §6.5 |
| (D) | Matches Prop. 3.12 and 4.5 word for word. "Minimal" for circular orders includes the absence of self-intertwinings (Def. 4.3); Theorem 6.5 supplies it |
| (DM) | The book was not opened. The same theorem is stated in L. Babai, arXiv:1512.03547, Theorem 8.4.2 (Jordan–Liebeck, "[DiM, Thm. 5.2A,B]"): if n ≥ 9, 1 ≤ r < n/2, H ≤ S_n and \|S_n:H\| < binom(n,r), there is T with \|T\| < r and A_(T) ≤ H ≤ S_T (setwise). So the form used is right. The exceptions in the book are n = 2m with index ½binom(n,m), and small n |

**5.1. Repair (optional): a direct proof of what is used from (DM).** *For c, d there is m₀ such that if m ≥ m₀, P ≤ Sym(U), |U| = m, [Sym(U):P] ≤ cm^d, then Alt(U∖Δ) ≤ P for some |Δ| ≤ d.*
Let O be a largest P-orbit and k = m − |O|. If |O| < m/2, some union of orbits has size in [m/4, 3m/4], and the index is at least binom(m,⌈m/4⌉), too large. So k ≤ m/2, the index is at least binom(m,k), and this forces k ≤ d.
Let P′ be the group induced on O and m′ = |O|. Its index in Sym(O) is at most cm^d. If P′ preserved a system of a blocks of size b (a,b ≥ 2), the index would be at least m′!/((b!)^a a!) = ∏_(i=1..a−1) binom((i+1)b−1, b−1) ≥ 2^((a−1)(b−1)) ≥ 2^(m′/2−1), too large.
So P′ is primitive. By Bochert (1889) a primitive group not containing Alt(O) has index at least ⌊(m′+1)/2⌋!, too large. So Alt(O) ≤ P′. The pointwise stabiliser of Δ = U∖O in P is normal in P of index at most d!, so its image on O is normal in P′ of index at most d!, and contains the simple group Alt(O). ∎

**5.2. Clarifications suggested (none affects validity).**
1. Citations: (U) is not "the only deep input". It depends on Fact 2.18 of Simon's paper (Theorem 6.14 of "Linear orders in NIP structures"), and (S) on Zilber / Cherlin–Harrington–Lachlan. Say so.
2. 4.1, type Sym: (2) is stated for the orbit Ha but used for H_s b over U ∪ {s}. The same count works; one line would help.
3. 6.2, Step 1: say that π need not be onto, and that the conjugation moves w as well. Step 2: rk(t_i/w̄) = rk(t_i/w_i) uses a ⊥_(w_i) w̄.
4. 10.1: 8.1 is applied to K_i when only an initial part of its tower is known. That is enough, because the induction in 8.1 uses only S_0,…,S_(m+1), Lemma 6.3 and M. Say so.
5. Known special cases: Junker–Ziegler also settle all expansions of (ℚ;<) by finitely many convex predicates (their Theorem 5.1), hence any finite number of constants, not only (ℚ;<,a). They also settle two dense predicates (n = 2), which is outside this class.

## 6. Tests

**(ℚ;<,a): the number 116 reproduced.** `count_116.cpp` generates groups ⟨G,g⟩ for all piecewise monotone permutations g with at most 3 cuts, computes their orbit equivalences on n-tuples exactly, and closes under joins.

| Arity n | 3 | 4 | 5 | 6 |
|---|---|---|---|---|
| (ℚ;<), up to 3 cuts (arity 3: up to 2) | 4 | 5 | 5 | not run |
| (ℚ;<,a), up to 3 cuts | 64 (sampled) | 103 | 107 | **116** |

At arity 6 the count is exactly the Junker–Ziegler number. These are lower bounds by construction, so the agreement with the published total means the generated groups are all of them. This checks the setting (orbit systems, joins, finiteness for this M), not the proof.
Arity 6 is needed because orientations of two circular orders can be coupled. The author's upper bound 68 at arity 3 is consistent with 64. In the proof the structure has two infinite layers, and the many groups come from the types of the layers, their matching and finite covers; no conflict.

**ℚ×{0,1}, diagonal action.** `generated_groups.cpp` finds 13 groups visible at arity 2, and at arity 3 at least 37 (one cut, 3000 random generators) and 35 (up to two cuts, 1500 random generators per level). Not converged; no evidence of growth without bound. This tests little.

**Infinite chains (by hand).**
* *Families of relations on ℚ².* Every G-invariant relation is a union of order types, so "x₁ < y₁ + something" has no meaning here. A chain must differ at higher and higher arities, and the proof stops it layer by layer.
* *Infinite layers.* Aut(ℚ) wr Aut(ℚ), the product action and the diagonal differ only in the matching ≈ and in the order type, which are visible on pairs and 4-tuples (7.3, 10.1).
* *"Independent action on finitely many columns".* This is not G-invariant: the set of matched columns is a union of G-orbits of pairs.
* *Finite layers.* An infinite chain of kernels is excluded by Theorem B. A descending chain with fixed kernel U < V and the same image R would need continuous finite quotients of R_(s̄) of unbounded conductor killing G_(s̄); 9.1 excludes exactly this. Without the condition on G_(s̄), 9.1 would be false.
* *M = ℚ ⊔ ℚ, [ℚ]², ℚ².* I found no infinite family. I did not enumerate the reducts of these.

The author's `check_sign_lemma.py` reruns (2, 8, 48, ok). It checks one display of 3.1, which also has a complete proof in the text.

## 7. Does the argument prove too much?

* **(ℚ;<) with a dense co-dense predicate** is not interpretable in (ℚ;<), as claimed: by 3.1 an interval of any definable dense order is a single G_(A)-orbit, so an invariant subset cannot be dense and co-dense in it.
* **Generic pair of orders (ℚ;<₁,<₂)**: not interpretable. On an interval {x_q} of <₁, the order <₂ is G_(A)-invariant, so it is <₁ or its reverse there, contradicting genericity. It is NIP of finite rank, so a proof using only that would have to go through; here the first step to fail is the existence of G → H with finitely many orbits (1.3), and then 3.1. Its reducts are known to be finite in number (Linman–Pinsker, arXiv:1405.4297).
* **Random graph**: it has IP, while everything in 𝔈 is NIP by 1.4. The step that fails is again 1.3, and then all type counts.
* **Known structures with infinitely many reducts** (𝔽₂-space with a named vector, atomless Boolean algebra; arXiv:1609.07694): at least exp(cn²) orbits on n-tuples, against exp(O(n log n)) in 𝔈. They fail at 1.3 and at the stable case of 5.1. So the argument does not prove too much.

## 8. Priority (short search)

I found no source that proves T, and none that poses it in this form.
* arXiv:1810.05657 §10 asks the question for structures interpretable in (ℕ;=) only. arXiv:2507.16985 (J. Symbolic Logic 2026) proves the conjecture for a class 𝒮 whose members are interpretable in (ℚ;<). arXiv:2011.08793 covers hereditarily cellular structures. arXiv:1807.07102 covers primitive NIP structures of rank 1.
* Onshuus–Simon (arXiv:2107.02727; journal version 2026) assume finite homogeneity and count such structures up to interdefinability; they do not treat reducts. P. Cameron (arXiv:2602.22181, Question 8.1) lists the general conjecture as open.
* Searched: arXiv API, OpenAlex, zbMATH Open, general web search including Zenodo and hexagonmath.org by name. "Self-embedding monoids and the existential Thomas conjecture" (2026) was seen by title only.

## 9. Not checked

* The proofs inside Simon's papers (I read the statements, and the proofs of 3.12, 4.5 and §6.3, but not §5 or the gluing theorem 6.5 in full), Cherlin–Harrington–Lachlan, Cherlin–Hrushovski. Dixon–Mortimer and Bochert were not opened; Bochert's bound is quoted from memory.
* arXiv author queries for Braunfeld, Kompatscher and Bodor returned empty lists and the one for Agarwal only unrelated papers, so their recent work was not checked separately. Lachlan's papers and survey and Bodor's thesis were not read.
* No computation tests §§4–10 directly, and nothing has been formalised.

## 10. Files

`count_116.cpp` (`g++ -O2`; `./c116 6 1`, 15 minutes, under 10 MB), `generated_groups.cpp` (`g++ -O2`; `./gg s named n k samples`), `outputs.txt`.
