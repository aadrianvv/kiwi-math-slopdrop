# Finite length of permutation modules over primitive Ramsey structures, with a consequence for Thomas's conjecture

> **Priority note added on 22 December 2026 (after the review).** The free-amalgamation case, Corollary 2(a), is **not
> new**: A. Pongrácz, *Finite-length permutation modules for free-amalgamation structures of arbitrary arity*
> ([hexagonmath.org/2611.00356v1](https://hexagonmath.org/2611.00356v1), 12 November 2026), proves finite composition length
> over every field for free-amalgamation classes in any finite relational language with a generic linear order, also
> with finitely many points named. The author's and the referee's searches missed it; our novelty audit found it. The
> audit reports that the homogeneous partial orders, the metric spaces and the finite-cover theorem are not in that paper.

AI-generated research draft. Not peer reviewed. 22 December 2026.

**Source question.** S. Thomas, *Reducts of the random graph*, J. Symbolic Logic 56 (1991) 176-181: does every countable
structure homogeneous in a finite relational language have only finitely many reducts up to first-order interdefinability?

**Verdict on that question: PARTIAL.** The full conjecture is neither proved nor disproved here. What is proved:

* **Theorem 1** (general finite-length theorem). It answers, for a large class of structures, Question 1.2 of
  D. Evans, *Permutation modules for Ramsey structures* ([arXiv:2603.29606](https://arxiv.org/abs/2603.29606)):
  has F[M^k] finite length when M is finitely homogeneous? Evans notes that a negative answer over a finite field would refute
  Thomas's conjecture. The best result I found is Theorem 7.3 of Yang-Bojanczyk-Klin
  ([arXiv:2605.21681](https://arxiv.org/abs/2605.21681)): free amalgamation classes in **binary** finite languages with a
  generic order. They state as not known to them the removal of the arity bound (Remark 7.4), the passage to finitely many
  named constants in general, and the universal partial order (Conclusion). Corollary 2 covers free amalgamation classes of
  any arity and the universal partial order, with constants.
* **Theorem 3** (a finiteness theorem of Thomas type). Over the same structures, every finite cover of any sort has only
  finitely many reducts that keep the covering map and the structure induced on the base.

**Not claimed.** No finiteness for reducts of M itself; none for reducts of a cover that lose the fibration or
enlarge the group on the base; nothing for finitely homogeneous structures outside the hypotheses of Theorem 1 (for example
tree-like structures, see STATUS.md). Theorem 1 cannot give Thomas's conclusion alone: the generic structure with one random n-ary hypergraph
for each n satisfies its hypotheses (with a generic order) and has infinitely many reducts, so any proof must use the finite language again. Novelty was checked only by a short literature search.

---

## 0. Setting and statements

All groups H below are topological groups with a neighbourhood base of the identity made of open subgroups. An **H-sort** is an
H-set with finitely many orbits and open point stabilisers. A module V over F[H] (F a field) is **smooth** if every vector
has open stabiliser. H is **extremely amenable** if every continuous action on a nonempty compact Hausdorff space has a fixed
point. For a finite set A in an H-set, H_A is its *pointwise* stabiliser.

**Coordinate systems.** Let X be a countable H-set with an H-invariant partial order <= such that every principal down-set
↓x is finite. "Down-set" means a subset of X closed downwards; ↑x = {y : y >= x}. Call (H,X,<=) a **primitive coordinate system** if

* (C1) the groups H_A, A ⊂ X finite, form a neighbourhood base of 1 in H, and H has finitely many orbits on X^n for all n;
* (C2) for each finite down-set C and each c ∈ X∖C with ↓c∖{c} ⊂ C, the H_C-orbit of c is infinite and H_C acts
  primitively on it (no invariant equivalence relations except equality and the universal one).

The main case is X = M with the trivial order (x <= y iff x = y): then every finite set is a down-set and (C2) says that *for
every finite C, every orbit of H_C on M∖C is infinite and primitive*.

**Theorem 1.** Let H be extremely amenable with a primitive coordinate system. Then for every field F and every H-sort Ω the module
F[Ω] has finite length. Consequently the same holds for every group G containing H (with G-submodules), for any G-set
that is an H-sort on restriction to H.

**Corollary 2.** Let M be one of the following and G = Aut(M), or the pointwise stabiliser in Aut(M) of a finite set. Then F[M^k]
has finite length over G for every k and every field F.
 (a) the (infinite) Fraisse limit of a free amalgamation class in a relational language, of any arities, finite or with finitely many
 members of each finite size up to isomorphism;
 (b) every countable homogeneous partial order, in particular the universal (generic) one;
 (c) every countable homogeneous tournament;
 (d) the homogeneous metric space with distances {1,...,n} (the "integral Urysohn space" of diameter n).
The hypotheses of Theorem 1 are also closed under finite products and under wreath products (lexicographic products), Section 5.

**Theorem 3.** Let H be as in Theorem 1, Ω an H-sort, and G a closed subgroup of Sym(Ω) containing the image of H.
Let π : C → Ω be a surjection with finite fibres, C countable, and let Γ_0 ≤ Sym(C) be a closed group that preserves the partition into
fibres and induces exactly G on Ω. Then there are only finitely many closed groups Γ with Γ_0 ≤ Γ ≤ Sym(C) that preserve the partition into
fibres and induce exactly G on Ω.

So if M is as in Corollary 2, any structure that is a finite cover of a sort M^k (or of a definable part of it, or an imaginary sort)
has finitely many reducts that keep the fibration and induce the same structure on the base.

**Remark (why this is about Thomas's conjecture).** If M is finitely homogeneous and Ω = M^k, the two-sorted structure formed by M
and Ω × F_p, with p named copies of Ω and the coordinate maps, is again finitely homogeneous. If F_p[Ω] had infinitely many
G-submodules S, their annihilators S^⊥ ⊂ (F_p)^Ω would give infinitely many closed groups S^⊥ ⋊ G and Thomas's conjecture would fail. This is Evans's
Remark 1.3. Theorem 1 excludes such counterexamples over the structures it covers. For comparison, the known failure over
F_2-vector spaces (infinitely many Reed-Muller type submodules) violates (C2): there algebraic closure is not trivial.

---

## 1. Extreme amenability makes coinvariants exact

For a smooth module V let Aug_H(V) be the span of all (1−h)v, and V_H = V/Aug_H(V).

**Lemma 1.** Let H be extremely amenable and V a smooth F[H]-module.
 (i) If S ≤ V is a submodule then S ∩ Aug_H(V) = Aug_H(S).
 (ii) V ↦ V_H is exact on smooth modules.
 (iii) V^H → V_H is injective.
 (iv) Every open subgroup of H is extremely amenable; so (i)-(iii) hold for it as well.

*Proof.* (i) Let s = Σ_{j≤n} (1−h_j)v_j ∈ S (scalars are absorbed in the v_j). Consider the abelian group V^n, discrete, with diagonal H-action, and the
element w = ((1−h_1)v_1, ..., (1−h_n)v_n). Let Z = ℤ[H]w and Z' = Aug(ℤ[H])w, where Aug(ℤ[H]) is the augmentation ideal. We
claim Z = Z'. The group Z/Z' is generated by the image of w and H acts trivially on it. If it is nonzero there is an H-invariant
homomorphism λ : Z → 𝕋 = ℝ/ℤ with λ(w) ≠ 0. Let 𝒳 be the set of homomorphisms f : V^n → 𝕋 extending λ. It is nonempty (𝕋 is
divisible), compact in the topology of pointwise convergence, and H-invariant under (hf)(v) = f(h^{-1}v). The action
H × 𝒳 → 𝒳 is continuous because stabilisers of elements of V^n are open. A fixed point f = (f_1,...,f_n) satisfies
λ(w) = Σ_j (f_j(v_j) − f_j(h_jv_j)) = 0, a contradiction. Hence w = αw with α ∈ Aug(ℤ[H]), that is,
(1−α)(1−h_j)v_j = 0 for all j. Summing, s = αs ∈ Aug_H(S).

(ii) Right exactness is general; injectivity of S_H → V_H is (i). (iii) Apply (i) to S = V^H, where Aug_H(S) = 0.
(iv) Let U ≤ H be open and 𝒴 a compact U-space. Let 𝒵 be the set of functions f : H → 𝒴 with f(hu) = u^{-1}f(h); via coset representatives it is
homeomorphic to 𝒴^{H/U}, and H acts continuously by (hf)(h') = f(h^{-1}h'). A fixed point is a constant function, whose value y satisfies
y = u^{-1}y for all u ∈ U. ∎

---

## 2. Every subquotient has a vector of bounded support

Fix a primitive coordinate system (H,X,<=). (Extreme amenability is not used in this section.)

Let Ω be an H-sort with an H-equivariant map T from Ω to finite down-sets of X with H_{T(t)} ≤ H_t for all t; let
D = max|T(t)| (finite since T is equivariant and Ω has finitely many orbits). Every H-sort is an equivariant image of such a sort: if V ≤ H is open, choose a
finite down-set A with H_A ≤ V (possible by (C1), enlarging A to its down-closure) and use H/H_A → H/V with T(hH_A) = hA.

**Proposition 3.** Let S < S' be submodules of F[Ω] with S ≠ S'. Then there is a finite down-set R ⊂ X with |R| ≤ D·2^D such that
S'/S contains a nonzero vector fixed by H_R.

*Proof.* A **datum** (u, A, b, g) consists of a finite down-set A; an element u ∈ S' with T(t) ⊂ A for all t in its support; a sequence b = (b_1,...,b_e) of
distinct elements of A (e >= 0); and g_1,...,g_e ∈ H such that, with A_0 = A,

    g_i fixes A_{i−1}∖↑b_i pointwise,   g_i b_i ∉ A_{i−1},   A_i := A_{i−1} ∪ g_iA_{i−1}      (1 <= i <= e).

All A_i are finite down-sets. For S = {s_1 < ... < s_m} ⊂ [e] put g_S = g_{s_m}···g_{s_1}. Put

    ∂u = (1−g_e)···(1−g_1)u = Σ_{S⊂[e]} (−1)^{|S|} g_S u ;     then A_e = ∪_S g_SA.

The support tuples t' of ∂u satisfy T(t') ⊂ A_e.

**(F1)** *If y ∈ A_{i−1}, then g_iy = y when y ≱ b_i, and g_iy ∉ A_{i−1} when y >= b_i.* In the second case g_ib_i <= g_iy, and A_{i−1} is a down-set not containing g_ib_i.

**(F2)** *Let y ∈ A and S ⊂ [e]. If y ≱ b_s for all s ∈ S then g_Sy = y. Otherwise g_Sy ∉ A.* Take the first s ∈ S with y >= b_s. Before it y is fixed, and then g_sy ∉ A_{s−1} ⊃ A.
If z ∈ A_{s'−1}∖A then g_{s'}z is z or is outside A_{s'−1} ⊃ A, so the image never returns to A.
Hence for T(t) ⊂ A and a ∈ A: a ∈ T(g_St) if and only if a ∈ T(t) and a ≱ b_s for all s ∈ S. (If a = g_Sy with y ∈ T(t), then y = a by the dichotomy.)

**(F3)** *If T(t) ⊂ A and b_j ∉ T(t) for some j then ∂t = 0.* For S ⊂ [j−1] we have b_j ∉ T(g_St) by (F2). As T(g_St) is a down-set in A_{j−1}, it has no element >= b_j, so g_j fixes it pointwise and fixes g_St. So
(1−g_j)(1−g_{j−1})···(1−g_1)t = 0.

**(F4)** *Let c ∈ A, c not an entry of b, and let g ∈ H fix A_e∖↑c pointwise with gc ∉ A_e. Let b' be the sequence of the b_i with b_i ≰ c, followed by c, and let g' be the corresponding g_i, followed by g. Then
(u,A,b',g') is a datum and (1−g)∂u = ∂'u, where ∂' is its difference operator.* It is a datum: the sets A'_i built along the subsequence are contained in the corresponding sets for the full
sequence, so all the conditions are inherited. For the equality let t be in the support of u. If c ∉ T(t), then by (F2) c ∉ T(g_St) ⊂ A_e for every S, so g fixes every g_St and both sides vanish at t. Let c ∈ T(t). If S contains some i with
b_i <= c then c ∉ T(g_St) by (F2), so (1−g)g_St = 0. Only the S consisting of i with b_i ≰ c remain, which is the assertion.

*Choice.* Consider data with ∂u ∉ S. They exist: e = 0 and u ∈ S'∖S. For such data some t in the support of u has ∂t ≠ 0, so by (F3) all b_i lie in T(t). Hence the down-set ↓b generated by b lies in T(t), and
|↓b| <= D. Fix a datum with ∂u ∉ S for which |↓b| is maximal and, among those, e is minimal. Call such data *optimal*. Then e <= |↓b| <= D.

**(F5)** *For an optimal datum, b_l ≱ b_j whenever j < l.* Suppose b_l > b_j with j < l. Dropping b_j, g_j gives a datum with the same ↓b. We show that ∂u is unchanged, contradicting the minimality of e. Let t be in the support of u. If b_l ∉ T(t), both
operators kill t by (F3). If b_l ∈ T(t), let S ⊂ [l−1] contain j. Then b_l ∉ T(g_St) by (F2), so g_l fixes g_St as in (F3). Hence the terms g_{S∪S''}t and g_{S∪{l}∪S''}t, S'' ⊂ {l+1,...,e}, cancel, and the total contribution of the
index sets containing j is 0.

**(F6) Flips.** *Let (u,A,b,g) be optimal and j ∈ [e]. Put u♭ = g_ju, A♭ = g_jA, b♭ = g_jb, g♭_i = g_jg_ig_j^{-1} for i < j, g♭_j = g_j^{-1}, g♭_i = g_i for i > j. This is an optimal datum with A♭_e = A_e and ∂♭u♭ = −∂u.*
By (F5) and (F1), g_jb_l = b_l for l > j. The first j−1 steps are the g_j-translate of the original ones, so A♭_{j−1} = g_jA_{j−1}. Step j: g_j^{-1} must fix
g_jA_{j−1}∖↑g_jb_j = g_j(A_{j−1}∖↑b_j) = A_{j−1}∖↑b_j pointwise, which it does. Also g_j^{-1}(g_jb_j) = b_j ∉ g_jA_{j−1}: if b_j = g_jy with y ∈ A_{j−1}, then (F1) gives y ≱ b_j and
b_j = g_jy = y, absurd. So A♭_j = g_jA_{j−1} ∪ A_{j−1} = A_j, and the later steps are unchanged; their entries b_l = g_jb_l lie in A♭. Since (1−g_j^{-1})g_j = −(1−g_j), we get ∂♭u♭ = −∂u. Finally ↓b♭ = g_j↓b, so optimality is kept.

**(F7)** *Let (u,A,b,g) be optimal, let x ≠ 0 be the image of ∂u in S'/S, and let R = ∪_{S⊂[e]} g_S(↓b). If y ∈ A_e∖R and g ∈ H fixes A_e∖↑y pointwise with gy ∉ A_e, then gx = x.*
Write y = g_Sa with a ∈ A; then a ∉ ↓b as y ∉ R. If S = ∅, (F4) with c = a gives (1−g)∂u = ∂'u, and the down-set generated by b' contains every b_i and also a ∉ ↓b. By maximality ∂'u ∈ S, so (1−g)x = 0. For general S = {s_1<...<s_m} perform flips at s_m, then s_{m−1}, ..., then s_1.
After the first flip the element number s_{m−1} is g_{s_m}g_{s_{m−1}}g_{s_m}^{-1}, so the second flip gives the base set g_{s_m}g_{s_{m−1}}A, and so on. We end with an optimal datum with base set g_SA, sequence g_Sb, the same A_e, and
difference ±∂u. Now y ∈ g_SA∖g_S(↓b), and the case S = ∅ applies.

*End of the proof.* R is a down-set, R ⊂ A_e, |R| <= 2^e·|↓b| <= D·2^D. Let K = {h ∈ H : hx = x}. We show H_C ≤ K for down-sets C with R ⊂ C ⊂ A_e, by descending induction on |C|. For C = A_e this holds because T(t') ⊂ A_e for the tuples t' in ∂u. Let H_C ≤ K and C ≠ R.
Since R is a down-set, there is a maximal element y of C with y ∉ R. Put C_0 = C∖{y}, a down-set. The set A_e∖↑y is a finite down-set containing ↓y∖{y}, so by (C2) there is g ∈ H fixing A_e∖↑y pointwise with gy ∉ A_e.
By (F7) g ∈ K. As C ∩ ↑y = {y}, gC = C_0 ∪ {gy}. So K contains H_{C_0∪{y}} and gH_Cg^{-1} = H_{C_0∪{gy}}; also gy lies in the H_{C_0}-orbit of y. The subgroup L generated by
these two groups lies in H_{C_0} and contains the point stabiliser H_{C_0∪{y}} of a primitive action, so L is H_{C_0∪{y}} or H_{C_0}. In the first case H_{C_0∪{gy}} would fix y; but C_0∪{gy} is a
finite down-set, y is not in it, ↓y∖{y} ⊂ C_0, and so by (C2) the orbit of y under H_{C_0∪{gy}} is infinite. Hence H_{C_0} = L ≤ K. At C = R we get H_R ≤ K. ∎

The identities (F2)-(F6) are checked on random examples by `check_differences.py` (exact integer arithmetic; last line of the output `ALL CHECKS PASSED`). The proof does not depend on the script.

---

## 3. Proof of Theorem 1

A quotient of a module of finite length has finite length, so by the remark before Proposition 3 we may assume that Ω carries a map T as in Section 2. Up to the action of H there are finitely many down-sets R ⊂ X
with |R| <= D·2^D, by (C1); let R_1,...,R_q represent them. For each i the space F[Ω]_{H_{R_i}} has dimension n_i = number of H_{R_i}-orbits on Ω, which is finite by (C1).

Let 0 = V_0 < V_1 < ... < V_m = F[Ω] be a chain of submodules, all inclusions strict. By Proposition 3 each Q_j = V_j/V_{j−1} contains a nonzero vector fixed by some H_R, and after translating it by an element of H, by some H_{R_i}. By Lemma 1(iii),(iv) this vector has nonzero image
in (Q_j)_{H_{R_i}}. By Lemma 1(ii),(iv), Σ_j dim (Q_j)_{H_{R_i}} = n_i for each i. So at most n_i indices j are assigned to i, and m <= n_1 + ... + n_q. ∎

The statement on groups G ≥ H is immediate, since G-submodules are H-submodules.

---

## 4. Proof of Theorem 3

Let 𝔉 be the class of groups D (with a base of open subgroups at 1) such that
 (a) D is extremely amenable; (b) U\D/V is finite for all open subgroups U, V; (c) F_p[J] has finite length for each D-sort J and prime p.

A group H as in Theorem 1 is in 𝔉: for (b), H/V is a quotient of some H/H_A, an orbit on a power of X, on which open subgroups H_B have finitely many orbits by (C1).

**4.1. Open subgroups.** If D ∈ 𝔉 and U ≤ D is open, then U ∈ 𝔉. (a) is Lemma 1(iv), (b) is clear. (c) For a U-sort J let Ĵ = D×_U J, a D-sort. Then F_p[Ĵ] = ⊕_{dU ∈ D/U} d·F_p[J], and S ↦ ⊕ d·S is a strictly increasing map from U-submodules of F_p[J] to
D-submodules of F_p[Ĵ]. By (b), a D-sort is also a U-sort.

**4.2.** *Let D ∈ 𝔉 and let V be a smooth D-module with a finite filtration whose factors are subquotients of modules F_p[J], J a D-sort. Then V^D is finite, V has finite length, and V has only finitely many submodules if it is itself such a subquotient.*
For a subquotient W of F_p[J], W^D embeds in W_D, whose dimension is at most the number of D-orbits on J (Lemma 1). Taking invariants is left exact, so V^D is finite. For the last claim use induction on the length of V. Every nonzero submodule contains a simple one, and, given a simple submodule L, there are finitely many submodules containing L by induction applied to V/L. A simple submodule is the image of some map L_i → V with L_i one of the finitely many composition factors of V. L_i is a quotient of F_p[D/U] for some open U,
so Hom_D(L_i,V) embeds in V^U, which is finite by 4.1 and the first claim (J is a U-sort). So there are finitely many simple submodules. ∎

**4.3. Notation.** Let J be a D-sort and T a function from J to finite groups, constant on D-orbits: T_{dj} = T_j. D acts on the compact group 𝒯 = Π_{j∈J} T_j by (dx)_{dj} = x_j, continuously. Let pr_j, pr_E denote projections (E ⊂ J finite). Put |𝒯| = Σ |T_j|, the sum over representatives of the D-orbits. For a closed D-invariant K ≤ 𝒯 the group pr_j(K) is constant on
orbits. For an open subgroup U we may view J as a U-sort, and then T is constant on U-orbits.

Suppose pr_j(K) = T_j for all j and not all T_j are trivial. Choose an orbit J_1 with T_j =: T_1 ≠ 1 on it, and a minimal normal subgroup A of T_1. Put A_j = A for j ∈ J_1, A_j = 1 otherwise, 𝒜 = ΠA_j, and K_0 = K ∩ 𝒜, a closed normal D-invariant subgroup of K. Then K/K_0 is (topologically) a closed D-invariant subgroup of Π T_j/A_j, for which the quantity |·| is smaller. A is either
elementary abelian or a product L_1×...×L_m of nonabelian simple groups. In the second case pr_j(K_0), j ∈ J_1, is contained in A and normalised by pr_j(K) = T_1, so it is 1 or A by minimality; hence either K_0 = 1, or K_0 projects onto each of the simple factors, which are indexed by the D-sort J_1 × [m]. We use the standard fact
(Goursat, Ribet): *a subgroup B of a finite product Π_{i∈E} L_i of nonabelian simple groups with all pr_i(B) = L_i is a product of "diagonal" subgroups over the blocks of a partition of E, two indices i ≠ i' being in one block iff pr_{ii'}(B) is the graph of an isomorphism L_i → L_{i'}.* In particular B is perfect.

**4.4.** *Let K ≤ 𝒯 be closed and D-invariant and p a prime. Then the smooth module Hom(K,F_p) of continuous homomorphisms has a filtration as in 4.2. In particular, Hom(K,Z)^D is finite for every finite abelian group Z (with trivial action).*
Induction on |𝒯|; replace T_j by pr_j(K) first. If all T_j are trivial there is nothing to prove. Otherwise use 4.3: 0 → Hom(K/K_0,F_p) → Hom(K,F_p) → Hom(K_0,F_p) is exact. The first term is fine by induction. If A is an elementary abelian q-group, q ≠ p, the last term is 0. If A = F_p^m, the last term is a quotient of the group of continuous characters of 𝒜, which is F_p[J_1×[m]] (characters extend from closed subgroups of compact abelian groups of exponent p). If A is nonabelian, a continuous homomorphism K_0 → F_p factors through some pr_E(K_0), E finite, which is trivial or perfect, so it is 0.
Smoothness: a continuous homomorphism to a finite group factors through pr_E with E finite. The last statement follows by left exactness of Hom(K,−) and of invariants. ∎

**4.5.** *Let K ≤ 𝒯 be closed and D-invariant and R a finite group. There are finitely many D-invariant continuous homomorphisms ψ : K → R.*
(D-invariant: ψ(dk) = ψ(k).) Induction on |𝒯|, with T_j = pr_j(K). The case of trivial T_j is clear. Take K_0 as in 4.3. First, θ = ψ|K_0 takes finitely many values. If A is an elementary abelian q-group, θ lies in Hom(K_0,B)^D for some elementary abelian q-subgroup B ≤ R, finite by 4.4 applied to K_0. If A is nonabelian and K_0 ≠ 1, the relation "same block" (defined by pr_{ii'}(K_0)) is a D-invariant equivalence relation on
J_1×[m]; let 𝔅 be the D-sort of its classes. Every finite set of blocks occurs in the finite projections, which are products of nonabelian simple groups over blocks. The open normal subgroup ker θ contains the kernel of a finite projection; normal subgroups of a finite product of nonabelian simple groups are subproducts. So ker θ is the set of elements of K_0 that are trivial on a finite set 𝔅_θ ⊂ 𝔅 of blocks. As ker θ is D-invariant, 𝔅_θ is a finite D-invariant
subset, a union of D-orbits, so there are finitely many possibilities for ker θ, and then for θ.

Fix θ, with image R_0. Then ψ(K) ≤ N_R(R_0), and ψ induces a D-invariant homomorphism K/K_0 → N_R(R_0)/R_0; by induction there are finitely many of these. Fix one, and let ψ, ψ* be two solutions for the same data. Put δ(k) = ψ(k)ψ*(k)^{-1} ∈ R_0. For x ∈ K_0, ψ(k)θ(x)ψ(k)^{-1} = θ(kxk^{-1}) = ψ*(k)θ(x)ψ*(k)^{-1}, so δ(k) centralises
ψ*(k)R_0ψ*(k)^{-1} = R_0. So δ : K → Z(R_0). Let K* = ker ψ*, an open D-invariant subgroup of finite index. For k ∈ K*, k' ∈ K: δ(kk') = ψ(k)ψ(k')ψ*(k')^{-1} = δ(k)δ(k'). So δ|K* ∈ Hom(K*,Z(R_0))^D, a finite set by 4.4 (K* is closed in 𝒯), and δ is determined by δ|K* and its values on finitely many coset representatives. With ψ* fixed, there are finitely many ψ. ∎

**Proposition 4.** *Let D ∈ 𝔉 and 𝒯 be as in 4.3. Then 𝒯 has only finitely many closed D-invariant subgroups.*

*Proof.* Induction on |𝒯|. Subgroups K with some pr_j(K) ≠ T_j lie in one of finitely many smaller products. So consider K with pr_j(K) = T_j for all j, choose J_1 and A as in 4.3 (they depend only on 𝒯), and let K_1 ≤ 𝒯/𝒜 be the image of K. By induction there are finitely many K_1; fix one, and let E ≤ 𝒯 be its preimage. Let K_0 = K ∩ 𝒜.

*Case 1: A = F_p^m.* Closed D-invariant subgroups K_0 of 𝒜 correspond by annihilators (Pontryagin duality) to submodules of F_p[J_1×[m]], so there are finitely many by 4.2. Fix K_0 and one solution K*. Both K* and any other solution K lie in N_E(K_0) and map onto K_1 with kernel K_0. For k ∈ K* there is a ∈ 𝒜, unique modulo K_0, with ak ∈ K; put δ(k) = aK_0 ∈ Ā := 𝒜/K_0. The map δ is continuous
(it is k ↦ σ(k)k^{-1}, σ the composite K* → K_1 ≅ K/K_0, all groups being compact), D-equivariant, determines K, and satisfies δ(kk') = δ(k)·kδ(k')k^{-1}. Let S = Hom(Ā,F_p), a submodule of F_p[J_1×[m]]. By (c) it is generated over D by finitely many s_1,...,s_r. For s ∈ S let φ_s(k) = s(δ(k)); φ_{ds}(dk) = φ_s(k), so φ_{s_1},...,φ_{s_r} determine δ.
Let s be one of the s_i. It involves only coordinates in a finite set E' ⊂ J_1. Let U = D_{E'}, an open subgroup fixing s, and K*' = {k ∈ K* : k_j = 1 for j ∈ E'}, an open U-invariant subgroup of finite index in K*. For k ∈ K*', conjugation by k does not change coordinates in E', so φ_s(kk') = φ_s(k) + φ_s(k') for all k' ∈ K*. So φ_s|K*' ∈ Hom(K*',F_p)^U, which is finite by 4.4 for U ∈ 𝔉,
and φ_s is determined by this restriction and its values at finitely many coset representatives. So there are finitely many K.

*Case 2: A nonabelian, K_0 ≠ 1.* By 4.3, K_0 has full projections to the simple factors indexed by J' = J_1×[m]. Being closed, it is determined by its projections to pairs of indices (Goursat fact in each finite projection), and pr_{di,di'}(K_0) = pr_{ii'}(K_0) as subsets of a fixed finite set; J'×J' has finitely many orbits by (b). So there are finitely many K_0; fix one. We claim N_𝒜(K_0) = K_0. It suffices to check finite projections, i.e. that a product of diagonal subgroups over
blocks is self-normalising in a finite product of nonabelian simple groups; this reduces to one block. If (x_i) normalises {(α_i(l))_i : l ∈ L}, then for every l there is l' with α_i(l') = x_iα_i(l)x_i^{-1} for all i, so conjugation by α_i^{-1}(x_i) is independent of i; as Z(L) = 1, α_i^{-1}(x_i) is independent of i, and (x_i) is in the diagonal group. So N = N_E(K_0) meets 𝒜 in K_0. Since K ≤ N and K maps onto K_1, we get K = N. So K is determined by K_0 and K_1.

*Case 3: A nonabelian, K_0 = 1.* Then K → K_1 is an isomorphism of compact groups. Fix j ∈ J_1 and let U = D_j. The composite ψ of K_1 ≅ K and pr_j : K → T_1 is a continuous U-invariant homomorphism, and by D-invariance of K it determines all pr_{dj}, hence K. By 4.5, applied to U ∈ 𝔉, to K_1 ≤ Π T_j/A_j and R = T_1, there are finitely many ψ. ∎

**4.6. Proof of Theorem 3.** Let D be the closure in Sym(Ω) of the image of H. D is extremely amenable, being the closure of a continuous image of H. By definition of the topology, an open subgroup of D has open preimage in H. So D-sorts are H-sorts, and smooth D-modules have the same submodules over D and over H; hence D ∈ 𝔉. Also D ≤ G. All closed permutation groups of countable sets are Polish.

Let n_ω = |π^{-1}(ω)| and let P = Π_ω Sym(π^{-1}(ω)) be the group of all permutations of C that preserve each fibre. Let D̂ ≤ Γ_0 be the preimage of D under Γ_0 → G, a closed group, and P_0 = P ∩ Γ_0, a compact group. The continuous surjection D̂ → D of Polish groups is open, so D̂/P_0 ≅ D. A *framing* is a family z = (z_ω) of bijections z_ω : π^{-1}(ω) → {1,...,n_ω}. The space
𝒵 of framings is compact and D̂ acts on it continuously by (γz)_{γω} = z_ω∘γ^{-1}. So D acts continuously on the compact Hausdorff space 𝒵/P_0, and by extreme amenability it fixes some orbit P_0z. Let D' = {γ ∈ D̂ : γz = z}. Then D̂ = D'P_0. An element of P that fixes z is trivial, so D' ∩ P_0 = 1. So D' → D is a continuous bijective homomorphism of Polish groups, hence an isomorphism. In the
coordinates c ↦ (π(c), z_{π(c)}(c)) the group D' ≅ D acts by d(ω,i) = (dω,i).

Let Γ be a group as in the theorem and K = Γ ∩ P. If γ ∈ Γ, there is γ_0 ∈ Γ_0 inducing the same permutation of Ω, and γγ_0^{-1} ∈ K. So Γ = KΓ_0 is determined by K. K is a closed subgroup of P ≅ Π_ω Sym(n_ω), normalised by D', and conjugation by d ∈ D' is the action of 4.3 in the above coordinates. (n_ω is constant on orbits.) By Proposition 4 there are finitely many K. ∎

---

## 5. Examples: proof of Corollary 2

If X = M has the trivial order, (C2) says that for every finite C ⊂ M and c ∈ M∖C the orbit O = H_C c is infinite and primitive. In (a), (b), (d) below H = Aut(M⁺), with M⁺ the ordered expansion named there. It is a homogeneous structure whose age has strong amalgamation, so the orbits are infinite, and it has finitely many isomorphism types in each finite size, so (C1) holds.
M is a reduct of M⁺ (the age of M⁺ restricted to the language of M is the age of M, and the reduct is homogeneous, by the usual one-point extension argument: an order can always be chosen on a one-point extension). Extreme amenability of H is the Ramsey property of the age of M⁺ (Kechris-Pestov-Todorcevic). The claims
for pointwise stabilisers of finite sets follow from 4.1(c), which works for any field F: if U = H_A, the U-module F[M^k] has finite length, and G_A ≥ H_A.

**(a) Free amalgamation classes.** M⁺ is the limit of the class of all linear orderings of members of the class. It is Ramsey (Nešetřil-Rödl; stated for arbitrary relational languages as Theorem 1.2 of [arXiv:1705.02379](https://arxiv.org/abs/1705.02379)).
*Primitivity.* Let E be an H_C-invariant equivalence relation on O and (c,c') ∈ E, c ≠ c'. Amalgamate C∪{c,c'} with a copy C∪{c_2,c'} of itself (c_2 in the role of c) freely over C∪{c'}, ordering c, c_2 in either way; both are allowed since c, c_2 lie in the same cut of C∪{c'}. By homogeneity we may take c_2 ∈ M. Then c E c' E c_2, and there is no relational tuple containing both c and c_2.
So E contains (up to H_C) both types of pairs (e_1,e_2) ∈ O², e_1 ≠ e_2, that are free over C: e_1 before e_2, and after. Now let c, c'' ∈ O be arbitrary. Amalgamate C∪{c,c''} freely over C with a copy C∪{e} of C∪{c}, with e after c and c'' in the same cut of C. Then c E e and e E c''. So E is universal.

**(b) Partial orders.** *Generic one.* M⁺ is the limit of finite partial orders with a linear extension ≺, which is a Ramsey class (Paoli-Trotter-Walker; Nešetřil-Rödl). *Primitivity.* Let (c,c') ∈ E, c ≠ c' in O, and c'' ∈ O, c'' ≠ c. Add to C∪{c,c''} a new point d that is related to every z ∈ C as c is, and is related to both c and c'' as c' is to c.
This is a partial order: if x < y < w is a chain containing d, then the needed relation x < w follows from the fact that c, c'', d have the same relations to C, except in the cases c_i < z < d or d < z < c_i with z ∈ C, c_i ∈ {c,c''}. These would give c_i < z < c_i, so they do not occur; and if c' is above (below) c, then d is above (below) both c and c'', and the chains c_i < d < z, z < c_i < d and similar ones are consistent for the same reason. For ≺: c, c'', d lie in the same cut
of C; put d just after both or just before both, as c' is after or before c. Since ≺ extends < on C∪{c,c'}, this order extends the partial order. So there is d ∈ O with (c,d) and (c'',d) both of the H_C-type of (c,c'). So c E d E c'', and E is universal.
*The others.* By Schmerl's theorem the remaining countable homogeneous partial orders are, for 1 <= n <= ω, an antichain of size n, n disjoint copies of ℚ, and ℚ[A_n] (each point of ℚ replaced by an antichain of size n). (ℚ,<) is an example for (a) (empty language); so Aut(ℚ) satisfies the hypotheses with X = ℚ. For finite n the set M is a finite set, or a sort for Aut(ℚ)^n, or for Aut(ℚ) acting on ℚ×n. For n = ω, replace the
countable antichain by (ℚ,<); M is a reduct of ℚ, or a sort for a wreath product Aut(ℚ) ≀ Aut(ℚ). Products and wreath products are treated below.

**(c) Tournaments.** By Lachlan's theorem the infinite ones are (ℚ,<), the generic one, and the dense local order S(2). The generic tournament is a reduct of the ordered random graph M⁺ (x → y iff [x ≺ y ⇔ xy is an edge]), which is covered by (a). S(2) is a reduct of (ℚ,<,P), P a dense codense subset with dense complement (reverse the order between P and its complement). The group Aut(ℚ,<,P) is extremely amenable (Kechris-Pestov-Todorcevic, Nguyen Van Thé); its orbits over a finite set C are the points of one colour in an interval of C, on which the group induced by the
stabiliser is transitive on increasing pairs, so an invariant equivalence relation containing one pair c ≠ c' contains all pairs. So (C2) holds.

**(d) Distances {1,...,n}.** M⁺ is the limit of finite metric spaces with distances in {1,...,n} and an arbitrary linear order; this class is Ramsey (Nešetřil, *Metric spaces are Ramsey*). *Primitivity.* Let (c,c') ∈ E with d(c,c') = s >= 1; let r_z = d(c,z) = d(c',z) for z ∈ C, so s <= 2r_z. Let c_1,c_2 ∈ O with d(c_1,c_2) <= 2s. Add a point e with d(e,c_1) = d(e,c_2) = s, d(e,z) = r_z, in the same cut of C as c, placed after both c_i. The triangle inequalities
hold. Then (c_1,e), (c_2,e) have the type of (c,c') or of (c',c), so c_1 E c_2. So E contains all pairs in O at distance <= 2s, and by repeating this, all pairs in O.

**Products and wreath products.** Let (H_1,X_1), (H_2,X_2) satisfy the hypotheses of Theorem 1. (i) H_1×H_2 with X_1 ⊔ X_2 (no order relations between the parts) does. (ii) Let N ⊂ X_1 be H_1-invariant. Then W = (H_2)^N ⋊ H_1 with X = X_1 ⊔ (N×X_2) does, where the order on X_1 is the given one, (n,x') <= (n,x) iff x' <= x, and y <= (n,x) for y ∈ X_1 iff y <= n.
Extreme amenability: it passes to extensions, so to finite products, and to (H_2)^N since the increasing union of finite subproducts is dense in it. (C1) is clear. (C2): let C be a finite down-set of X, C_1 = C ∩ X_1, C_n = {x : (n,x) ∈ C}; C_n ≠ ∅ implies n ∈ C_1. If c ∈ X_1, the group induced by W_C on X_1 is (H_1)_{C_1}, since each h ∈ (H_1)_{C_1} lifts with trivial H_2-components. If c = (n,x), then n ∈ C_1 and the orbit of c under W_C is {n} × the orbit of x under (H_2)_{C_n}, with the
group induced by (H_2)_{C_n}. So (C2) follows from (C2) for H_1 and H_2. Case (i) is similar. ∎

---

## 6. Where to look for errors first

1. (F4)-(F7): the maximality argument when the order on X is not trivial. For X = M with trivial order it is short: ↓b is just the set of entries of b, only the entries b_i are moved, so A_e∖R = A∖b, and (F5) and (F6) are not needed.
2. Lemma 1(i), which uses extreme amenability through characters to ℝ/ℤ, for modules over an arbitrary field.
3. In Proposition 4, the count of K for given K_0, K_1 in the three cases, and in 4.6 the use of extreme amenability to split D̂.

## Remarks added after the review: attributions and scope

An independent AI referee rederived every step of Theorems 1 and 3, tested the combinatorial identities on non-forest posets
and the example classes with its own scripts, and found no error ([report](../thomas2-review/REPORT.md)). It asked for the
following corrections of attribution, which are part of this document:

- **Lemma 1 is Evans's method.** Exactness of coinvariants by extending characters to R/Z and taking a fixed point is in
  D. Evans, arXiv:2603.29606 (Proposition 2.5, Theorem 2.8, Lemma 3.7). It is not new here.
- **Tournaments are already covered** by Yang, Bojańczyk and Klin, arXiv:2605.21681, Corollary 7.8(ii); they also already
  allow named constants for their binary classes. What appears to be new in Corollary 2 is free amalgamation in arity ≥ 3
  (they state in Remark 7.4 that they cannot drop the arity bound), the homogeneous partial orders (the universal partial
  order is listed as unknown in their Conclusion), and the metric spaces with distances {1,…,n}.
- The Ramsey property used for the metric spaces is Theorem 13 of arXiv:0804.1593.
- **Theorem 3 has close relatives in the theory of finite covers**, which must be compared before any claim of novelty:
  Evans and Rashwan, *Bounds in the theory of finite covers*, J. Algebra 250 (2002); Ziegler (1992); Ivanov (1999); Pastori;
  and the survey of Evans, Ivanov and Macpherson. Theorems of this type were known over a pure set. The referee read only
  abstracts of some of these, so the novelty of Theorem 3 is the least certain point.
- `check_differences.py` tests forests only; the referee's `check_nonforest.py` covers posets whose elements have
  incomparable predecessors.
- This is a partial result toward Evans's Question 1.2. It is not progress on Thomas's conjecture itself.
