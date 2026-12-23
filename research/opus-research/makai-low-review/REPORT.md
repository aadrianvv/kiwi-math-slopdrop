# Referee report on research/opus-research/makai-low/PROOF.md

AI-generated review, not a human peer review. 23 December 2026. Nothing in the `makai-low` folder was edited.

**Numbering.** The request for this review and the text number the results differently. This report uses the numbers of the text and gives the request's numbers in brackets.

| Result in PROOF.md | Verdict |
|---|---|
| **Theorem 1** [1]: W ≤ 1 for mixed families in Rⁿ, n ≤ 3 | **Correct**, given three quoted classifications. These say what is used; their proofs were not refereed. |
| **Theorem 2** (word families) and **Theorem 3** [3]: N_s(k,t) > 2^t for k ≥ 21, t ≥ 36; ratio unbounded | **Correct.** The count 69 141 616 640 > 2³⁶ is confirmed from the definition. |
| **Theorem 4** [4]: 8 strictly antipodal segments in R⁴; N_s(k,3) ≥ 8; N_s(r,3r) ≥ 2^{3r} | **Correct.** Exactly verified, also with witnesses found independently. |
| **Theorem 5** [2]: N(k,t) ≤ R(t) | **Correct** |
| **Theorem 6** [5]: L ∈ [2,∞], L ≥ 2.04747… | **Correct.** For strict families only a liminf bound is claimed and proved, not the existence of a limit. |

**No mathematical gap was found.** Two repairs to wording and citation are needed (Section 7, R1 and R2). Two optional simplifications are offered; one of them removes the case that the author flagged as most delicate.

**What Theorem 3 disproves.** It disproves the Makai–Martini bound 2^{d−k} *restricted to strictly k-antipodal families* of k-simplices. No separate conjecture for strict families was found in print, so the title "the strict conjecture fails too" says slightly too much.

## 1. Definitions and consistency

*Source.* arXiv:2103.13182, pp. 8–9, defines strictly k-antipodal by s_i = P∩H′, s_j = P∩H″, with P the hull of the whole union and aff(∪s_i) = R^d. PROOF.md quotes this correctly. The bound 2^{d−k} is stated there for "a k-antipodal set of k-simplices" only.

*The condition used in the proofs.* PROOF.md uses "all other members lie in the open slab". This is equivalent to the printed condition:
* If the others are in the open slab, then P∩H′ = s_i, by the convex-combination argument in (2.1).
* Conversely, suppose P∩H′ = s_i and another member s_l meets H′. Then s_l meets s_i, which is impossible because the pair (i,l) has its own two distinct parallel hyperplanes.

*A strict question is in print.* Barvinok–Lee–Novik (arXiv:1203.6867, p. 7) say that Makai and Martini "asked about the maximum number of pairwise strictly antipodal (k−1)-simplices in R^d". Their Theorem 4.2 gives about (d/2k)·2^{cd/k} of them. PROOF.md does not mention this. It does not anticipate Theorem 3, since the paper has no comparison with 2^{d−k}.

*Dimensions.*
* Every frame has dim V = a(I)+(k−a(I)) = k.
* The simplices conv{p, p+ρv} have k+1 affinely independent vertices. In my instances the rank is k for every member.
* The ambient dimension is 4r+(k−m)+1, plus u for the extra cube coordinates. So the codimension is exactly 4r−m+1+u.
* The affine span condition is handled correctly by a small perturbation. In all my instances the family spans without one.

*No conflict with k = 0.* Choosing one point per simplex gives a strictly antipodal point set in R^d with d = 57. Its size, 6.9·10¹⁰, is far below 2⁵⁷. For N_s(r,3r) ≥ 2^{3r} the bound for points is 2^{4r}. Theorem 3 needs k ≥ 21 and says nothing about points; for k = 0 the word families consist of one member.

*No conflict with t = 2.* See Section 5.

## 2. Theorem 3 step by step

**(2.1) Frames to simplices.** Correct. Only finitely many strict inequalities are involved.

**Lemma 1.** I redid all estimates, with b_l = θκ^l and the *later* member j at f = 0.

* *Middle values.* If 0 < f(p_l) < 1, strictness holds for small θ, because F(q_l) → f(p_l).
* *Lower ties, l < j.* All three terms are ≥ 0 and the middle one is > 0.
* *Lower ties, l > j.* The difference is ≥ b_i²(γ/2 − κ² − Cκ). This uses b_j ≤ κb_i, and θ² ≤ γ/4G for the bracket.
* *Upper ties, l > i.* The difference is ≥ b_i²(C(1−κ)² − 1 − 3G) ≥ b_i²·1 for κ ≤ ½, since C = 8+12G.
* *Upper ties, l < i.* The difference is ≥ b_l²[(1−φ)(1−κ²) − 3Gκ² − Cκ].
* *Order of constants.* φ, γ, G and C depend only on the given frames, κ on them, and θ on them and κ. There is no circularity. `build.py` computes κ and θ from exactly these inequalities rather than searching for them, and the resulting families pass.
* *Relation to Gerencsér–Harangi.* Their paper shifts each vertex of a cube towards the centre and lifts it into one extra dimension, with rapidly decreasing scales, to make angles acute. Lemma 1 is not a quotation of their statement. It is a new statement about slabs with a complete proof of its own, so nothing about angles has to be transferred. The new ingredient is the term b_i²g.

**Base data and Lemma 2.** Conditions (a)–(c), the strictness of all 21 pairs and the dimensions of V_i+V_j were confirmed exactly.

* The identity p_i(ρ)−p_i(τ) = (ρ−τ)(v_i+τw_i)+((ρ−τ)²/2)w_i is right.
* The continuity argument is right. For {0,1} the sum always contains e₄, so its dimension stays 3.
* Uniformity in τ, σ, ρ is only needed near (0,0,0), for finitely many index triples.

**Theorem 2, Case 1** (flagged by the author). Correct.

* The functional vanishes on both direction spaces.
* A tie at the later member (J,y) forces k_s = j_s on D, and also ρ = σ unless all these symbols are 6.
* If all j_s = 6 on D, the functional g must vanish on both direction spaces. It uses only blocks s ∉ D, where i_s = j_s and g_{j_s} vanishes on V_{j_s}(τ) for *every* τ. It also uses only cube coordinates e ≤ a(J)−m. These are fixed for (I,x) as well, because a(I) ≥ a(J); this is where the order is used.
* Equality g(K,z) = g(J,y) then gives K = J and z = y.

**Theorem 2, Case 2, and part (i).** Correct. In (i), all j_s = 6 on D would give a(I) > a(J), contradicting equal dimensions.

**Simplification S1 (optional).** Order the members by *nondecreasing* a(I) instead. If D ≠ ∅ and all j_s = 6 on D for the later member J, then a(I)−a(J) = Σ_{s∈D} a_{i_s} > 0, while the order gives a(I) ≤ a(J).
So in Case 1 there is never a tie at the later member, and g is needed only in Case 2, where no comparison of dimensions occurs. The delicate sub-case disappears. I checked this variant exactly for 17 triangles in R⁷ and for 52 tetrahedra in R¹⁰ (`controls.py`); in both runs no pair with different dimensions has a lower tie.

**Theorem 3.** Both monotonicity remarks are correct. In (1), each (k+1)-simplex can be chosen to span aff(A_i)×R, so the span condition survives. For the second statement, m = 0 and k = 2r give 17^r members in codimension 4r+1, hence ½(17/16)^r·2^t.

**The count.** `count.py` enumerates all 7⁶ half-words literally and combines the two halves. It does not use the generating function of the text.

| a | words with a(I) = a | × 2^{a−13} |
|---|---|---|
| 13 | 2 343 168 000 | 2 343 168 000 |
| 14 | 2 464 619 520 | 4 929 239 040 |
| 15 | 2 122 182 656 | 8 488 730 624 |
| 16 | 1 489 137 408 | 11 913 099 264 |
| 17 | 845 475 840 | 13 527 613 440 |
| 18 | 384 260 096 | 12 296 323 072 |
| 19 | 137 601 024 | 8 806 465 536 |
| 20 | 37 914 624 | 4 853 071 872 |
| 21 | 7 749 632 | 1 983 905 792 |
| total | | **69 141 616 640** |

The excess over 2³⁶ = 68 719 476 736 is 422 139 904 (ratio 1.006143). The codimension is 48−13+1 = 36, and d = 57.
For r ≤ 60 this method gives nothing for k ≤ 20 or for t ≤ 35, and d = 57 is the smallest dimension it reaches.

## 3. Explicit instances

`build.py` was coded from the text, with the tables parsed from the two PROOF.md files. Arithmetic is exact rational. Each pair is checked against the definition at every vertex of every simplex, and rank and span are checked too.

| r | m | k | u | family | pairs | lower / upper ties before Lemma 1 | tested by the author? |
|---|---|---|---|---|---|---|---|
| 1 | 0 | 2 | 0 | 17 triangles in R⁷ | 136 | 96 / 96 | yes |
| 1 | 0 | 2 | 1 | 34 triangles in R⁸ | 561 | 1264 / 1200 | no (extra cube coordinate) |
| 2 | 2 | 3 | 0 | 52 3-simplices in R¹⁰ | 1326 | 272 / 240 | no |
| 2 | 2 | 4 | 0 | 68 4-simplices in R¹¹ | 2278 | 856 / 792 | no |
| 2 | 1 | 3 | 0 | 112 3-simplices in R¹¹ | 6216 | 7068 / 5276 | no |
| 3 | 5 | 6 | 0 | 64 6-simplices in R¹⁴ | 2016 | 56 / 56 | no (three blocks) |
| 3 | 0 | 1 | 0 | 25 segments in R¹⁴ | 300 | 516 / 132 | no |
| 2 | 2 | 2 | 0 | 20 triangles in R⁸, no extra dimension | 190 | 0 / 0 | no (Theorem 2(i)) |
| 2 | – | 2 | – | 64 triangles in R⁸ from the 8 segments of Theorem 4 | 2016 | 0 / 0 | no |

All pass. All these sizes are at most 2^t, so they test the lemmas and not the final inequality, which rests on the proof and the count.

Negative controls (`controls.py`): the construction fails, as it should, without bending, with one table entry changed by 1, and with g lacking its cube part.

The author's `check2.py` and `verify_strict.py` also run and print their OK lines.

## 4. Theorem 4

`segments.py` confirms the 28 printed functionals. It then ignores them: functionals vanishing on v_i and v_j form a plane, so the strict witnesses form an open sector, which is computed exactly.
**All 28 pairs have a witness found this way.** With these witnesses every segment length ρ < 5.4·10⁻⁴ (in units of v_i) is admissible. The check at all 16 endpoints passes, the segments span R⁴, and the directions are pairwise independent.

*The claim N_s(r,3r) ≥ 2^{3r}.* The separation argument for g_i and w_i is correct.
**Simplification S2 (optional):** no g_i is needed here, because without a point member there are no ties. Then w_i = Σ_l(p_l−p_i) works at once, since every f_ij is positive on it. The 64 triangles in R⁸ were built this way. The same w_i serves for Theorem 2(i).

## 5. Codimension two: an independent proof for every k

The text says that for t = 2 strict families cannot reach 2², and supports this by Theorem 4.1 of arXiv:2103.13182, which covers k = 1 only. The statement holds for every k.

**Claim.** N_s(k,2) ≤ 3 for all k.

*Proof.* Suppose A_0,…,A_3 are strictly antipodal of codimension 2.
1. Choose p_l ∈ A_l and normalise f_ij(p_i) = 0, f_ij(p_j) = 1, f_ji = 1−f_ij.
2. For fixed i the 3×3 matrix M_i = (f_ij(p_l))_{j,l≠i} has rank ≤ 2, so det M_i = 0.
3. The 12 numbers f_ij(p_l) with i < j and l ≠ i,j lie in (0,1), and D = Σ_i det M_i is multilinear in them.
4. So D is an average of its values at the 2¹² vertices of the cube, with all weights positive. These values are all ≥ 0 and some are positive (maximum 8), as checked exactly in `strict_dim2.py`.
5. Hence D > 0, a contradiction. ∎

For k = 1 this gives the maximum 3 without the quoted theorem. The three lateral edges of a triangular prism attain it.

## 6. Theorems 1, 5 and 6

**Quoted results in Theorem 1**, compared with the sources:
* (S6) is Theorem 5 of math/0506240: two parallel planes with |S∩Π_i| = 3. As used.
* (S7) is Theorem 6 there: a cube with two adjacent vertices replaced by any point of the edge joining them. As used, including the case where that point is an endpoint.
* (T) is Theorem 4.1 of arXiv:2103.13182, including the equality cases for the non-strict notion. As used. Its proof relies on Proposition 2 of the 1993 paper, which I could not read.
* (DG), with equality only for parallelepipeds, is quoted in the same form in math/0506240.

**Case analysis.**
* *Members of dimension n−1; n = 1, 2.* Correct. The others lie in one hyperplane, and their functionals stay non-constant on it.
* *(1,7).* Correct.
* *(2,5).* The six identities x = u+v−w are right and use only T∖{x}. At least one of a, b lies in T. The count 2·433·216 = 433·432 < 433² is right.
* *(3,3).* The ten closed sets cover a box, so one has interior. Up to renumbering there are only the two splittings treated. In both, too much weight lies in one plane (3/2 and 5/4).
* *(4,1).* Both inequalities, their combination and the reflection were recomputed. The case z_q = 1 is moved to z_q = 0 by the stated symmetry. Correct.
* *Reduction to p = 9−2s.* Correct, because s ≤ 4.

The remark that Theorem 1 does not settle N(k,3) is also right.

**Theorem 5.** The rank bound (∗) is right. In both cases the three colour entries are the ones needed, with i = min H and i = max H respectively. Diagonal dominance needs (t+1)/q < ½, which holds for q = 2t+3. H∖{i} has 2t+2 elements, enough for t+1 pairs.

**Theorem 6.** Products give N*(t+t′) ≥ N*(t)N*(t′), and N*(t) is finite by Theorem 5. So Fekete's lemma applies. The equation λ⁴ = 2λ²+4λ+1 has the root 2.04747742. Words of a fixed type all have the same a(I), so part (i) of Theorem 2 applies and the type-class estimate gives rate λ. The passage to all t is correct, because the family sizes exceed d+2 and the gaps are bounded.

## 7. Repairs

**R1 (wording, required).** Replace "the strict conjecture fails too" in the title, and "Strict version: SOLVED (disproved)", by: "the bound 2^{d−k} fails even for strictly k-antipodal families (k ≥ 21, d−k ≥ 36)". The body of the text already explains this correctly.

**R2 (citation, required).** Cite Barvinok–Lee–Novik, arXiv:1203.6867, p. 7 and Theorem 4.2, for the printed question on strictly antipodal simplices and an earlier lower bound. They also mention earlier bounds of Talata and of Makai–Martini.

**R3 (small).** In Section 4, "strict families cannot reach [2^t] for t = 2" is supported only for k = 1. Add the proof in Section 5 above, or restrict the sentence.

**R4 (optional).** Simplifications S1 and S2.

## 8. Priority search

Searched on 23 December 2026:
* the arXiv API (two queries);
* OpenAlex: text search, and all listed citations of the 1993 paper (9) and of arXiv:2103.13182 (5), by title;
* Zenodo search;
* three web searches, one of them restricted to arxiv.org, zenodo.org and hexagonmath.org.

**No earlier strict family larger than 2^{d−k} and no earlier set of 8 strictly antipodal segments in R⁴ was found.** The nearest works are Barvinok–Lee–Novik (above), Gerencsér–Harangi (2^{t−1}+1 strict members) and Csikós–Kiss–Swanepoel–de Wet (arcs in R³).

Not reached: the 1993 paper; zbMATH Open (server error 502). MathSciNet and Google Scholar were not tried. "Large antipodal families" and the 2005 survey of Martini–Soltan were seen as titles only.

## 9. Not checked

* The proofs of the quoted classifications (S6), (S7), (T) and of Danzer–Grünbaum.
* The text of the 1993 paper. The absence of a separate strict conjecture is inferred from the 2021 restatement (read here), and from the 2013 restatement and the 1993 quotation as reported in ../makai and ../makai-review.
* The numerical evidence and the exploratory programs described in STATUS.md, including the unproved W = 17/16 family in R⁵.
* The family of Theorem 3 itself was not built (6.9·10¹⁰ members).

## 10. Scripts

Run in this folder. `build.py` uses gmpy2 if present and Fractions otherwise.

    python3 count.py              # the table of Section 2 and the reach of the method
    python3 segments.py           # Theorem 4
    python3 strict_dim2.py        # Section 5
    python3 build.py base         # base data, (a)-(c)
    python3 build.py 2 2 3 0      # an instance: r m k u; up to about 25 minutes for 2 1 3 0
    python3 build.py seg 2        # 64 triangles in R^8 from Theorem 4
    python3 controls.py           # variant S1 and negative controls
