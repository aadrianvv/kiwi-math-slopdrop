# Second referee report on `thomas/PROOF.md` (stable case of Thomas's conjecture)

*AI-generated referee report (23 December 2026). Not a peer review and not a formal verification.*

Object: `research/opus-research/thomas/PROOF.md`, Sections 0-6. The verdicts in parts 1-7 were written before the first referee's report
and before the author's section "Remarks added after the review" were opened; part 8 was added afterwards.

## 1. Verdict

| Statement | Verdict |
|---|---|
| Theorem B (finitely many closed `G_(c)`-invariant subgroups of a product of finite groups) | **correct**; complete elementary proof, rederived, and tested by computer |
| Theorem A′ (omega-categorical, omega-stable, interpretable in (Q;<)) | **correct**, modulo textbook facts: classification of strictly minimal sets, finite rank and one-basedness [CHL85]. The appeal to Lachlan's theorem can be removed (part 3, item C1) |
| Theorem A (stable, homogeneous in a finite relational language) | **correct**, conditional on Lachlan's theorem that such structures are interpretable in (Q;<). I confirmed the statement in secondary sources only |

I looked for an error in every step and found none. The points in part 5 are omissions of one line each; none changes the argument.

## 2. Section by section

| Item | Status | Reason |
|---|---|---|
| §0 source questions | checked verbatim | arXiv:1810.05657 §10 asks "Do omega-stable homogeneous structures with finite relational signature in general satisfy Thomas' conjecture, i.e., do they have finitely many reducts up to interdefinability?" and "Do the structures in K_= satisfy Thomas' conjecture?" Theorems A and A′ answer both, as posed, positively |
| §1, 1.1 (compactness) | rederived | The space of orbit systems is compact, each E_n has finitely many values, and the limit system has the extension property, hence comes from a closed group containing Aut(M) |
| §1, reduction to (Above), (Below) | rederived | Infinitely many groups give a non-trivial convergent sequence. This single compactness step rules out infinite chains and infinite antichains together, so no chain condition is missing. The join L_i has orbit relations E_n(K_i) v E_n(H), so L_i -> H |
| 2.1-2.3 | rederived, except one quoted fact | Uses that open subgroups of G are the G_(A), the product Ramsey theorem, and closedness of E. In 2.1 I first accepted the identity <G_(A),G_(B)> = G_(A∩B) as the standard fact the text says it is; I then checked the proof in the first referee's report, which is right |
| 2.4, Steps 1, 2 | rederived and tested | See part 4. Non-commutativity is harmless: only one factor is non-trivial at each relevant place |
| 3.1 | rederived | Needs Morley rank (omega-stable) and omega-categoricity. The set S may be infinite; this is what makes 4.1 work |
| 3.2 | rederived | A closed group containing Sym(F)_(F0) and transitive on the cofinite orbit O contains Sym(O) |
| 3.3 | rederived | The two cases (x outside acl(b′b″), then x outside each separately via an independent third conjugate) are both needed and both right |
| 3.4 | rederived | |
| 3.5 (a), (b), (c) | rederived | (a) uses one-basedness; (b) finite rank and purity of strictly minimal sets; (c) is applied to K_i, not only to H, which is legitimate because K_i is again a reduct of M |
| 4.1 | rederived | Closedness of Y: see part 5, item 1 |
| 4.2 | rederived | |
| 4.3 | rederived | The key new step. The quotients considered must kill the image of G_(s); without that condition the lemma is false, and in 5.2 the condition does hold |
| 5, set-up; 5.1 | rederived | Uses only orbits on pairs, and for K_i <= H 2-transitivity plus 3.5(c) |
| 5.2, K_i >= H | rederived | |
| 5.2, K_i <= H | rederived | N* depends only on H, s and R, not on i; so the witness set s′ is uniform in i, which is what the limit argument needs |
| 6, remarks | agree | The "Consequence" also follows directly: a closed group H is the intersection of the decreasing groups fixing E_n(H), so finitely many reducts force H to be one of these |

**Uses of closedness, omega-categoricity, transitivity.** Closed: E in 2.2-2.4; Y, Y_m, V, V_i, W and the restrictions to S_j (all by 3.1(b),
plus pointwise stabilisers of invariant sets); U and V as compact groups at the end of 5.2. Omega-categorical: orbits = types over finite sets; finite orbit = algebraic;
finitely many G-orbits on each sort (this holds for the G-action itself, not only for H, and Theorem B needs it). Transitive: T_m and B_m are H-orbits
and, for large i, K_i-orbits; N_(b) on F minus acl(b), by 3.2. Primitive: only for the strictly minimal sets in 3.5. Open maps: surjections of Polish groups in 4.3 and 5.2.
All are justified. **The proof never assumes that a reduct is finitely homogeneous**; it uses only that the class D is closed under reducts.

## 3. Cited facts

* **C1.** arXiv:2512.21278, Theorem 5.2, read in full with its proof. It says that for any structure the following are equivalent: (1) membership in D; (2) omega-stable and interpretable in (Q;<);
  (3) stable and interpretable in (Q;<); (4) NSOP and interpretable in (Q;<); (5), (6) omega-stable and a reduct of a finitely homogeneous (respectively finitely bounded homogeneous Ramsey) structure. Hypotheses and use match.
  Its proof relies on Lachlan 1987, Theorem 4.6, and Macpherson 1991, Theorems 1.1 and 3.3. The same facts are quoted in arXiv:2107.02727 (from Lachlan 1984).
  * *Stable and finitely homogeneous implies omega-stable* has a two-line proof: with quantifier elimination in a finite relational language, a type over a countable set is
    determined by finitely many phi-types, and by stability each phi-type is definable, so there are countably many.
  * *For Theorem A′ Lachlan's theorem is not needed.* Let F be a strictly minimal set definable with finitely many parameters in a structure interpretable in (Q;<).
    By Cherlin-Mills-Zilber its geometry is trivial, or affine or projective over a finite field. An n-tuple of F is the image of a tuple of length dn of rationals, so F^n has at most
    exp(O(n log n)) orbits. For an affine or projective geometry the matroid on {1,..,n} is an orbit invariant and takes exp(cn^2) values. So the geometry is trivial, and then the
    stabiliser induces Sym(F). The hypotheses pass to reducts trivially.
* **C2.** Finite Morley rank and one-basedness of omega-categorical omega-stable structures: standard (CHL85; textbook accounts in Pillay, *Geometric Stability Theory*). I did not have these texts open.
* Reducts of trivial stable structures can be non-trivial (Evans, J. London Math. Soc. 2005), so triviality of the reducts needs an argument. Here it comes from interpretability in (Q;<), not from triviality of M.

## 4. Attempts at a counterexample, and computer tests

**Known structures with infinitely many reducts.** An infinite-dimensional F_2-space with a named non-zero vector (arXiv:1609.07694) is omega-categorical and omega-stable, but its strictly minimal set is projective;
it is not interpretable in (Q;<) by the count above, and not a reduct of a stable finitely homogeneous structure (Macpherson). The proof breaks for it exactly at purity (3.2-3.4) and at Theorem B.
The atomless Boolean algebra is unstable and has the same growth obstruction.

**Theorem B, factorisation.** `check_factorisation.py`: elements are functions on finite sets of actual rationals, e_I and r_S are explicit order embeddings, fibre groups S_2, S_3, S_4 vary with |A|, and c is
empty or not. Six configurations pass (13 to 63 factors), each factor canonical over c and at most 2N points. This code is independent of the author's script.

**Theorem B, lattice counts.** The number of closed invariant subgroups must be finite and must stop growing with the number s of support points of the generators.

| Case | Number found | Script |
|---|---|---|
| Aut(Q,<), S_3^Q | 12, equal to a hand count; s = 3, 4 give nothing new | `count_nonabelian.py` |
| Aut(Q,<), F_2 on 2-subsets | 8, stable for s = 3, 4, 5 and windows 4 to 7 | `count_f2_pairs.cpp` |
| Aut(Q,<), S_3 on 2-subsets | 48 (trace on 4 points), reached at s = 2, stable to s = 6 | `count_s3_pairs.cpp` |
| Sym(N), F_2 on 2-subsets | 5 (0, even cycles, cycles, even, all), equal to a hand count, stable for s = 4, 5 | `count_submodules.py` |
| Sym(N), F_3 on 2-subsets | 4 for s <= 4, equal to a hand count | `count_submodules.py` |

For s >= 2 or 3 the generators in the C++ and S_3 runs are random samples, not exhaustive. A first dual computation for F_2 on pairs in a finite window appeared to grow without
bound (9, 130, 2440, ...). This was a boundary artefact of the window; with spare points the numbers dropped to 8, and the exact version gives 8.

**Reducts of small structures.** `count_reducts.py` enumerates by SAT all systems of orbit equivalence relations up to arity 3 or 4 with the extension property. This gives upper bounds for the number of
reducts as seen on low arity; the bound for arity j uses consistency up to arity L > j.

| Aut(M) | Upper bound (arity j, consistent to L) | Known or hand value |
|---|---|---|
| Sym(N) x Z2 on N x {0,1} | 4 (j=3, L=4) | 4 |
| Sym(N) diagonal on N x {0,1} | 6 (j=3, L=4) | 6 |
| Sym wr Sym on N^2 | 2 (j=4, L=5) | 2 |
| Rook graph on N^2 | 3 (j=3, L=4) | at least 2 |
| Sym(N) x Sym(N) on N^2 | 6 (j=3, L=4) | at least 5 |
| Johnson graph on 2-subsets | 3 (j=3, L=4) | 2 (Thomas 1996, as quoted in arXiv:2501.03789) |

These are consistent with the theorem. They are weak evidence: the theorem gives no bound to compare with, and the top-arity counts are not converged.
No example inside the hypotheses with infinitely many reducts was found.

## 5. Small gaps in the write-up, with repairs

1. **4.1 and 4.3, closedness of Y.** 3.1(b) is stated for a finite set C, but Y is induced by the stabiliser of the infinite set S′. Repair: apply 3.1(b) to the invariant set S′ ∪ T and C = s; the pointwise stabiliser of S′
   in the resulting closed group is closed, and it acts trivially on S′, so its restriction to T is closed.
2. **§4, third bullet.** A single map from a subset of S onto M needs different H-orbits of M to use different T_m. This holds because the last chain element is b = (z,a); say so. If an orbit occurs in two chains, keep the map pi of its first occurrence.
3. **3.5(b).** "Equality of types over acl(z) splits P into finitely many sets": each such type is non-algebraic, hence has a non-forking global extension, and there are finitely many of those.
4. **§1, parameters.** Add why (Q;<,e) is interpretable without parameters: its automorphism group is G^(r+1), which contains the diagonal copy of G, and that copy still has finitely many orbits on every power.
5. **C1.** Add the counting argument of part 3, which makes Theorem A′ independent of Lachlan 1987, and the two-line proof of omega-stability for Theorem A.
6. **2.1.** Include a proof of <G_(A),G_(B)> = G_(A∩B) (see part 8).
7. **3.3.** Say that b‴ is chosen in N itself, by saturation for types over finite sets.

## 6. Priority

No published or posted proof of the stable case was found.

* arXiv:2011.08793 (J. Symbolic Logic) covers the monadically stable case. arXiv:2507.16985 (J. Symbolic Logic 2026) covers the class S, whose stable members are the hereditarily cellular structures. arXiv:1807.07102 covers primitive NIP structures of rank 1.
* Cameron, arXiv:2602.22181 (February 2026), Question 8.1, and Evans in Oberwolfach Report 58/2025 still treat the conjecture as open. Evans also notes that failure of finite length of F[M^k] over a finite field would refute it; this fits the role of Theorem B.
* Finite length of these modules for (N;=) and (Q;<) is earlier work by others, as arXiv:2605.21681 states. For abelian fibres Theorem B is therefore close to known results and should cite them. I found no source for the non-abelian form.
* Searched: web search (general, and for hexagonmath.org and Zenodo), arXiv API, Crossref, OpenAlex including papers citing the four Bodirsky-Bodor-type papers, zbMATH Open. One 2026 hexagonmath item (Pongracz, existential Thomas conjecture) was seen as an abstract only and concerns a different question.
* **Not read:** Lachlan's survey (1997), Lachlan 1984 and 1987, CHL85, Cherlin-Lachlan 1986 (the AMS page showed a bot check and I stopped), Macpherson 1991, Hrushovski 1989, Cherlin-Hrushovski's book, Bodor's thesis (download refused). Of Lachlan's survey only the publisher's abstract was read; it does not mention reducts. A remark in one of these that settles the stable case cannot be excluded.

## 7. Not checked

The primary proofs of the cited theorems; the published version of arXiv:1810.05657; a formal verification. The author's own script reruns with the output its description promises. The unstable case is not claimed and was not considered.

## 8. Comparison with the first referee (added after parts 1-7)

I then read `thomas-review/REPORT.md` and the section "Remarks added after the review" in `PROOF.md`. We agree on the verdict, on every step, and on the
decisive points (N* independent of i; no use of homogeneity of a reduct). Part 2 of this report was not changed as a result, except the entry for 2.1.

* **Found by the first referee, not by me:** 2.1 needs a proof of <G_(A),G_(B)> = G_(A∩B). I had passed over it as standard. Their short proof is correct.
* **Found by both independently:** the orbit-counting reason for purity; the closedness of Y in 4.1; the parameter remark in §1; the count 12 for S_3^Q and 8 for F_2 on pairs, with different code.
* **New here:** Theorem A′ does not need Lachlan's theorem at all; a two-line proof that stable and finitely homogeneous implies omega-stable; repairs 2 and 3 of part 5; the non-abelian test on 2-subsets (48 groups);
  the Sym(N) module counts and the reduct counts of part 4.
* **Slight disagreements.** (a) The author's added remark says that Theorem 5.2 of arXiv:2512.21278 assumes omega-stability. Items (3) and (4) do not: they say "stable" and "NSOP" with interpretability in (Q;<), and imply (1). So Lachlan's interpretability
  theorem plus (3) => (1) already gives omega-stability, and the elementary argument above gives it with no citation. (b) The first report says that finite length "agrees with Theorem B for abelian fibres". I would go further: the write-up should cite those results as
  prior work for that case. (c) The first report calls Lachlan's survey the likeliest place for an earlier remark; I agree, and neither of us has read it.

## 9. Files

`check_factorisation.py` (15 s), `count_nonabelian.py` (1 min), `count_submodules.py` (3 s), `count_reducts.py L [case]` (needs python-sat), `count_f2_pairs.cpp` (`g++ -O2`; arguments W S R, e.g. `5 5 6000`),
`count_s3_pairs.cpp` (`g++ -O2`; arguments `6 900`). Scripts that sample use fixed seeds.
