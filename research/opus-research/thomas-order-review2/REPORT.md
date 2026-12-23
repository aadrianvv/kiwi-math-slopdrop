# Second referee report on `thomas-order/PROOF.md` (Theorem T for structures interpretable in (ℚ;<))

*AI-generated referee report (23 December 2026). Not a peer review and not a formal verification.*

## 1. Verdict

**No gap found in §2 and §§7–10.** Every step was rederived. Given Lemmas 3.1–6.5 and Theorem B, the reduction to (Above)/(Below), Lemma 7.2, Proposition 8.1, Lemma 9.1 and §10 are correct as written.
**No counterexample to Theorem T was found.** For seven explicit sets M I counted the closed supergroups by hand (part 5): 5, 8, 53, 72, 116, 108, 143. For all seven a computation at arity 4 gives exactly the number left after the mergers that arity 4 forces. For the last two this number was predicted before the run.
The hand counts use Lemma 5.1 and the tower method, so they illustrate the theorem and are not an independent proof of it. The value 116 for (ℚ;<,a) is the number the assignment quotes from Junker and Ziegler 2008.

So Theorem T stands or falls with §§3–6 and the cited theorems. I read §§1–6 once, as a user of them, and found no error there; that part belongs to the other referee and is **not** certified here.
The weakest point is Lemma 5.1, unstable case, which takes the rank-1 classification (U), (D) from arXiv:1807.07102. I did not open that paper.

Within my part the most delicate step is 8.1, finite type (the 2^r inequivalent conjugates). It is right.

The points in part 4 are remarks and one-line repairs. None changes the argument.

## 2. Step-by-step record

| Step | Status | What was checked |
|---|---|---|
| 1.2 (2), growth bound | proved again, part 3.1 | Polynomial in ℓ for every sort, including imaginaries and after naming constants |
| 2.1 compactness; antichains | correct | X embeds in ∏ₙ{equivalence relations on the finite set of Aut(M)-orbits of Mⁿ}. Any infinite subset, chain or antichain, contains distinct K_i → H, and H ∈ X. No separate argument on antichains is needed |
| (Above)+(Below) ⇒ finite | correct | Orbit relations of L_i = ⟨K_i,H⟩ are the joins E_n(K_i) ∨ E_n(H), and taking the closure does not change them. So L_i → H, (Above) gives K_i ≤ H, then (Below) applies |
| §7, existence of towers | correct | 6.3 for representatives of the orbits on M. The last member (z,a) determines the orbit of a, so the map onto M is well defined; repeated orbits keep the first π |
| 7.1 | correct | Uses openness of H → H\|S′ (both Polish; this is where closedness of H\|S′ enters), then that Q\|S′ is open, hence closed |
| 7.2 (i)/(ii) dichotomy, ≈ | correct | 6.4 with s = π(f); 4.3 with b = (t,t′), (t,t′,t″); T is one orbit, so all fibres have one type |
| 7.2, T_* has finitely many classes | correct | One class at most for each member of each chain of s̄. Exchange is used with b = (t,ζ_{i−1}); minimality of i gives ζ_i ∉ acl(t,ζ_{i−1}) |
| 7.2, description of Y | correct | gf_j and f′_j lie in the same piece for all three types (circular: Φ empty, one point, several points checked separately); 4.1 for finite C, then 7.1 for the infinite set S′ |
| 7.3 | correct | Only pairs are needed, because π is equivariant |
| 8.1, (5) and "it suffices that P_a∩V is open in V" | correct | P_aV is the full preimage of P_a\|S′, which contains the open group H_a\|S′; then [P_aV:P_a] is countable and Baire applies |
| 8.1, infinite type | correct | Y_{a} is the stabiliser in Y_∅ of finitely many points |
| 8.1, finite type | correct; rederived in part 3.2 | |
| 8.1, back-and-forth | correct | Uses only that P_{ae} is open in L; the forth step for l⁻¹ is the back step for l |
| 9.1 | correct | θ has dense image; infinite type: no proper open finite-index subgroup of the product; finite type: every closed group between ker θ and Y_m is G_(c)-invariant because G_(c) dies in P. N* depends on H, s̄ only |
| 10, set-up, 10.1 | correct | For each level finitely many arities are used, and there are finitely many levels, so "for large i" is legitimate. 3.2 and 6.5 are applied to K_i, which is in 𝔈 by 1.3. 8.1 is applied to K_i, whose tower is known only up to level j+1; its proof uses no more |
| 10.2 | correct | Same alternative, same ≈, same orders ⇒ the same explicit group Y_∅ |
| 10.3, K_i ≥ H | correct | V_i = U constant along a subsequence, K̂_i = ĤU constant, same orbits, both closed |
| 10.3, K_i ≤ H | correct | D_i → W is onto with kernel U and open, so ψ̄_i is continuous; the witness s̄′ comes from N* and is uniform in i. This uniformity is the crux, and it holds |

**Lemmas used in a stronger form than stated?** I found none. 4.1 is stated for one element b and used for finite tuples (elements by convention). 6.4 is used for f ∈ acl(S′) with S′ infinite, i.e. for a finite part of S′. 7.2 needs H|S′ closed, which the induction in 8.1 supplies.
The Dixon–Mortimer theorem is used in 4.1 (type Sym) only, not in §§7–10.

## 3. Rederivations

### 3.1 Growth
Let D be a finite union of G-orbits in any sort, c the number of orbits, d the largest support size, Q a finite set of elements with ℓ support points altogether. H_(Q) contains the image of G_(A), A the union of the supports. An element of D is given by its G-orbit and an increasing tuple of at most d rationals; its G_(A)-orbit is fixed by the G-orbit and, for each
of these rationals, one of 2ℓ+1 positions (a point or a gap of A). So H_(Q) has at most c(2ℓ+1)^d orbits on D. Naming constants adds a fixed number to ℓ; an imaginary sort is again a finite union of G-orbits [ℚ]^k by 1.1(b). The exponent does not depend on Q, which is what 8.1 needs.

### 3.2 Proposition 8.1, finite type
* A chain of closed G_(c)-invariant groups from V^a to V is finite (Theorem B), so one step E < E′ has infinite index and nothing in between.
* If G_(c) fixed all cosets Ey, all open O with E ≤ O ≤ E′ would be invariant, so equal to E or E′, and E, their intersection, would be open.
* So z = y·gy⁻¹g⁻¹ ∉ E for some y ∈ E′ and some g supported in a closed bounded interval N of a gap Γ. z is trivial on F_t unless supp(t) meets N. V^a ≤ E, so z ∉ P_a.
* Failure of z ∈ P_a is seen on finite sets W ⊂ S′ and U (a union of fibres). Conjugates by g_j ∈ G_(c) ≤ H_a move (N, W, U) into disjoint intervals; the part of the supports outside Γ is not moved, and does no harm since z_i is trivial on U_j for i ≠ j.
* For ε ≠ ε′, say ε_j = 1, ε′_j = 0, a q ∈ H_(Q) with qk_εa = k_ε′a would give h = k_ε′⁻¹qk_ε ∈ H_a which is the identity on W_j (as W_j ⊂ S′) and equals z_j on U_j. For this one needs z_jU_j = U_j ⊂ Q, true because U_j is a union of fibres, and k_ε′ = 1 on U_j.
* Hence 2^r orbits of H_(Q) on Ha with ℓ ≤ r|X| support points, against 3.1. The points k_εa may have arbitrary supports; the bound does not care.

### 3.3 Replacement for the theorem quoted from memory (DM)
Needed in 4.1: *if P ≤ S_m has index at most c·m^d and m is large, there is Δ with |Δ| ≤ d and Alt(m∖Δ) ≤ P.* Proof. If all orbits of P have at most m/2 points, some union of orbits has between m/4 and 3m/4 points, and the index is at least C(m,⌈m/4⌉): impossible. So there is an orbit O with |O| = m−k, k < m/2, and C(m,k) ≤ c·m^d gives k ≤ d.
P|_O is transitive of index at most c·m^d in Sym(O). It is primitive, since an imprimitive group has index at least ½C(|O|,|O|/2) or larger. By Bochert's theorem a primitive group not containing Alt(O) has index at least ⌊(|O|+1)/2⌋!, so P|_O ≥ Alt(O). The subgroup of P fixing the complement of O pointwise has index at most d! in P, so it induces on O a normal subgroup
of index at most d! in P|_O, which contains Alt(O). ∎ The author's formulation of (DM) agrees with the theorem as I remember it (the exceptions are the imprimitive group with two blocks, removed by the second bound, and small degrees), but I did not have the book either; with this proof only Bochert's bound is quoted.

### 3.4 Lemma 9.1 on examples
* **K = C₂^ℚ ⋊ Aut(ℚ;<) on ℚ×{0,1}.** The closed G-invariant subgroups of C₂^ℚ are {0}, constants, everything. An open finite-index O contains the image of G and meets C₂^ℚ in an open group, so O = K and N* = K. The commutators [G, C₂^ℚ] are dense in C₂^ℚ; this is the situation the proof handles through ker θ.
* **Closed invariant subgroups of Φ^ℚ, Φ any finite group:** exactly E(K,L) = {x ∈ L^ℚ : xK constant}, K ⊴ L ≤ Φ. *Proof.* Let L be the set of values and K = {k : the function equal to k at one point and 1 elsewhere is in E}. K is normalised by L. Let x ∈ E be constant on the gaps of a finite set. Pulling back by two embeddings that differ in where one point goes gives d⁻¹d′ ∈ K for the value at a point and on the gap next to it; two embeddings moving a
  whole boundary give the function d on an interval, 1 elsewhere, and a further pull-back sending all but one point outside the interval gives d ∈ K. So all values of x lie in one coset of K. ∎ This gives 3 for C_p (every prime p) and 12 for S₃, as found by machine in `../thomas-review2/`.
* **The condition "containing the image of G_(s̄)" in 9.1 is automatic**: by 1.1(c) G_(c) has no non-trivial continuous homomorphism to a finite group. So 9.1 says that W has only finitely many open normal finite-index subgroups.

### 3.5 Invariant subgroups of C_p^{[ℚ]^k}
The write-up handles this in 2.2 (Theorem B). Independent proof for prime p and all k, by duality for the submodules of F_p[[ℚ]^k]:
let K_k be the set of f all of whose sums over the i-th coordinate vanish (i = 1..k), and call ([a₁]−[a₁′])·…·([a_k]−[a_k′]), a₁,a₁′ < a₂,a₂′ < …, a cube.
(1) *Every non-zero submodule contains all cubes*: if {a₁<…<a_k} is in the support of v, apply (1−g₁)…(1−g_k), g_i moving a_i a little and fixing all other points in sight; only the set {a₁,…,a_k} survives. (2) *K_k is spanned by cubes*: let f ∈ K_k, m the largest top coordinate, m₂ the next, f_m the part with top m without its top point. The vanishing of sums over the last coordinate shows that f_m lives on points below m₂, and f_m ∈ K_{k−1}; by induction f_m is a combination of cubes
below m₂, and f − f_m·([m]−[m₂]) ∈ K_k has fewer top coordinates. (3) So K_k is simple and contained in every non-zero submodule, and the quotient by it embeds in k copies of F_p[[ℚ]^{k−1}]. By induction the length is finite. The endomorphism ring of each composition factor is finite (a generator is fixed by some G_(A), whose fixed vectors form a finite set), so there are finitely many submodules. ∎

`submodules.cpp` (exact, all generators on n points):

| p, k | n | submodules | hand count |
|---|---|---|---|
| 2, 1 | 3, 4 | 3 | 3 |
| 3, 1; 5, 1 | 3 | 3 | 3 |
| 2, 2 | 4 | 8 (dimensions on 4 points 0,1,2,3,3,3,5,6) | p+6 = 8 |
| 3, 2 | 4 | 9 (0,1,2,2,3,3,3,5,6) | p+6 = 9 |
| 2, 1, one named point | 3 | 28 | 2+5+5+16 = 28 |

For k = 2 the hand count is: 0, K₂, and the submodules of {(a,b) ∈ F_p[ℚ]² : equal sums} other than 0, namely p+1 copies of the augmentation ideal I, I², the diagonal F_p[ℚ], everything. The number **does not grow** with n.
Warning for anyone repeating this: with too few spare points in the window one gets larger, wrong numbers (10 instead of 8, 11 instead of 9), and traces on a window are not additive (12 instead of 8 when sums of traces are used). Three random runs with generators on 5 points gave 39, 11, 6 with 1, 2, 3 spare points: not converged, not evidence.

## 4. Small points in the write-up

1. 9.1: say that O contains the image of G_(s̄) automatically (3.4).
2. (DM): replace by 3.3, or check the statement in the book.
3. 1.2 (2) is stated for orbits Ha; in 4.1 it is used for H_s-orbits. Same proof.
4. 10.1: 8.1 is stated for a tower but applied to K_i when only the first j+1 levels are known. One sentence: the proof of 8.1 for level m uses the levels up to m only.
5. 7.2: fix one H-invariant choice of the orders on all fibres (possible as T is one orbit and H_t preserves the order of F_t); 10.1 then needs large i for tuples (t,f₁,f₂,f₃).
6. 11: "at least 3000", "133" for the author's SAT counts are, as said there, no evidence.

## 5. Adversarial examples (Part B)

### 5.1 Counts
A, B, C, D, S are Cameron's five groups on ℚ: Aut(<), betweenness, circular, separation, Sym.

| M, G | hand count | seen at arity 4 | arity-4 systems expected from the hand list |
|---|---|---|---|
| ℚ | 5 (Cameron 1976) | 5 | 5 |
| ℚ ⊔ {pt} | 8 = 5 + 3 | 8 | 8 |
| ℚ ⊔ ℚ, Aut(ℚ)² | 53 = 29 + 11 + 13 | 48 | 26 + 9 + 13 |
| ℚ×{0,1}, diagonal | 72 = 34 + 18 + 7 + 13 | 67 | 31 + 16 + 7 + 13 |
| (ℚ;<,a) | 116 = 53 + 34 + 12 + 17 | 103 | 48 + 30 + 8 + 17 |
| [ℚ]² | 108 = 2 + 3 + 43 + 43 + 17 | 90 | 2 + 3 + 34 + 34 + 17 (predicted) |
| ℚ×ℚ, Aut(ℚ)² | 143 = 40 + 43 + 43 + 17 | 125 | 40 + 34 + 34 + 17 (predicted) |

How the hand counts arise:
* **ℚ ⊔ ℚ.** Both copies fixed: 25 products, and 4 more subdirect products from the index-2 pairs (B,A), (D,C): 29. Copies exchanged: 11. Neither: M is primitive of rank 1, and 5.1 leaves 4 linear orders up to reversal (A and B: 8), 2 circular orders (C and D: 4), S: 13.
* **ℚ×{0,1}.** The same 53, and 19 groups that preserve the matching (q,0)~(q,1): 5 fixing both copies, 7 exchanging them, 7 mixing them. The last seven are C₂ wr X for the five X, and the *double cover of the circle* with and without reversal (ℚ×{0} followed by ℚ×{1} as a circular order, with its half-turn). The computation finds 19 as well.
* **(ℚ;<,a).** a fixed: 53. a joined to one copy: 2·17. {ℚ₁∪a, ℚ₂} exchanged, and its mirror image: 2·6. All of M primitive: 4 linear and 4 circular orders up to reversal, and S: 17.
* **ℚ×ℚ.** Groups preserving the grid: 40 (= 29 + 11, as for ℚ ⊔ ℚ). Groups preserving only "same first coordinate": the fibres are unmatched and the group is determined by the group induced on the oriented fibres, one of the 19 above, for linear and for circular fibres, and by X for pure sets: 2·19 + 5 = 43; the same for the second coordinate. No invariant equivalence relation: 17, from the lexicographic orders.
* **[ℚ]².** G and the reversal: 2. C, D, S on 2-subsets: 3. Then 43 + 43 + 17 as before. "Same left end point" and "same right end point" are the only non-trivial invariant equivalence relations, and only G preserves both of them.

### 5.2 What the computation is
`small_reducts.py CASE ARITY` takes G and a pool of explicit piecewise monotone permutations, finds the orbit partition of each ⟨G,s⟩ on types of tuples, and closes under joins. It gives a **lower** bound for the number of closed supergroups, limited by the pool and by the arity.
* Arity 4 cannot separate all groups; for instance the subdirect product of two copies of D over C needs 3+3 points. The last column of the table takes these mergers into account; for these five sets I worked it out after seeing the first outputs, not before.
* The pool was extended until nothing on the hand list was missing: moves of the cut (ℚ ⊔ ℚ went from 40 to 48), exchanges of ℚ₁∪a with ℚ₂ ((ℚ,a) went from 95 to 101 to 103). In each case the missing groups were identified first. So agreement shows that the listed groups exist and are distinct. It does not show that the list is complete.
* Two earlier versions sampled too few configurations and gave numbers that were too large (54 for ℚ ⊔ ℚ, 395 for ℚ×{0,1}): lost identifications look like extra groups. The present version enumerates configurations for ℚ, ℚ ⊔ pt, ℚ ⊔ ℚ, (ℚ,a); for ℚ×{0,1} the cut-moving maps still use a fixed grid of 32 points.

The count does **not** stabilise at low arity: 4, 5 for ℚ; 33, 48 for ℚ ⊔ ℚ; 68, 103 for (ℚ,a); 49, 67 for ℚ×{0,1} at arities 3, 4. By the hand lists it must stop at 5, 53, 116, 72; I did not run arity 5 or more.

### 5.3 Sets of pairs
`pair_reducts.py CASE ARITY` does the same for [ℚ]² (J2) and ℚ×ℚ (grid). Maps induced by the coordinates are run over all configurations; for maps acting row by row the group of all increasing permutations of the rows is put in by its invariants, and configurations of rows are sampled.

| | arity 2 | arity 3 | arity 4 | by preserved relations at arity 4 (R: same first coordinate, C: same second) |
|---|---|---|---|---|
| [ℚ]² | 18 | 52 | 90 | R and C: 1; the pair {R,C}: 1; R only: 34; C only: 34; neither: 20 |
| ℚ×ℚ | 22 | 76 | 125 | R and C: 29; {R,C}: 11; R only: 34; C only: 34; neither: 17 |

34 = 18 + 11 + 5: of the 19 groups on oriented fibres, 18 (linear fibres) and 11 (circular fibres) are separated by 4-tuples, as `mergers.py` finds from the ℚ×{0,1} computation; 5 is for pure sets. Every class agrees with the hand list, and the arity-4 values were written down before the run. At arity 3 I had predicted 77 for ℚ×ℚ and got 76; the difference was my mistake (the two exchange groups of D-type are not separated at arity 3).
An earlier version of this script lost identifications and gave wrong, larger numbers (53 at arity 3; 175 and more than 4000 at arity 4). Anyone repeating such counts should expect this.
As in 5.2 this does not prove the lists complete.

### 5.4 Attempts at an infinite family
* **Iterated definable operations on [ℚ]².** A binary relation is a union of the 12 orbits of G on pairs of distinct elements. So compositions, however iterated, give at most 2¹² binary relations. An infinite family needs unbounded arity.
* **Depth or integer parameters.** For fibres ℤ/n over the circular order, the lifts with winding number k ∈ ℤ/n are different groups, but there are n of them on one M, and n is fixed by the finite fibre. The universal cover would give an infinite family of quotients, but G fixes each sheet, so it has infinitely many orbits on ℚ×ℤ, which is excluded.
* **Descending chains of kernels.** Excluded by Theorem B for finite fibres (3.5 is a second proof for C_p) and by the explicit form of Y in 7.2 for infinite fibres.
* **Three coordinates, ℚ³.** Not computed. By the same analysis the number grows with nested choices of base and orientation covers, all of them finite.

## 6. Not checked

* §§1–6 as a referee. I read them and followed the arguments, including 3.1, 4.1, 4.3 and 6.2, without finding an error, but this is not a certificate.
* Every cited source: arXiv:1807.07102 (facts (R), (S), (U), (D)), Dixon–Mortimer, Bochert's theorem (3.3), Cameron 1976, Junker–Ziegler 2008. None was opened. The numbers 5 and 116 are taken as quoted in the assignment.
* Theorem B: I followed the proof in 2.2 and rely on its two earlier referee reports for the non-abelian case.
* `thomas-order-review/` was not opened. No literature search was made.

## 7. Running the scripts
`g++ -O2 -o submodules submodules.cpp; ./submodules 2 2 4 4 4 0` (8 submodules); `./submodules 3 2 4 4 4 0` (9); `./submodules 2 1 3 5 4 1` (28).
`python small_reducts.py "Q+Q" 4` (48); cases `Q`, `Q+pt`, `Q+Q`, `(Q,a)`, `Qx2`. `python pair_reducts.py grid 4` (125), `python pair_reducts.py J2 4` (90; several minutes; needs numpy, scipy). `python mergers.py` (arity 3: 9, 8; arity 4: 18, 11).
