# The positive commutator problem (Problem 17 of arXiv:2410.00416): a counterexample

**Verdict: full solution of Problem 17 as stated; the answer is NO.** There is a reflexive atomic Banach lattice E and a positive compact quasinilpotent operator C on E that is not AB − BA for any positive operators A, B with one of them compact (Theorem 1). For the classical lattices ℓ^p and L^p the question stays open; a positive partial result, for all weighted shifts with null weights, is Theorem 2.

*AI-generated research draft. It has not been peer reviewed.*

## 0. Question, results, scope

**Source.** [arXiv:2410.00416](https://arxiv.org/abs/2410.00416), Problem 17 (communicated by M. Kandić), verbatim:

> Let E be a Banach lattice and let C: E → E be a positive quasinilpotent compact operator. Do there exist positive operators, A, B: E → E such that C = AB − BA with one of A and B compact?

It generalizes Question 4.4 of R. Drnovšek, M. Kandić, *Positive operators as commutators of positive operators*, Studia Math. 245 (2019), [arXiv:1707.00882](https://arxiv.org/abs/1707.00882).

> **Theorem 1.** There are finite-dimensional Banach lattices E_1, E_2, … such that the reflexive atomic Banach lattice E = (⊕_n E_n)_{ℓ²} carries a positive compact quasinilpotent operator C with the following property: there are no positive operators A, B on E, with A or B compact, such that C = AB − BA.

> **Theorem 2.** Let w_1, w_2, … ≥ 0 be any sequence with w_i → 0 (any order, zeros allowed), and let C be the matrix with C_{i,i+1} = w_i and other entries 0. There are entrywise nonnegative upper triangular matrices A, B, independent of p, that define bounded operators on ℓ^p (1 ≤ p ≤ ∞) and c_0, with A compact and C = AB − BA.

**Not claimed.**
- Theorem 1 says nothing about ℓ^p, c_0, L^p or C(K). The lattice E is built for the purpose. Whether every positive compact quasinilpotent operator on ℓ^p is such a commutator is open here. Remark 5.1 gives a necessary finite-dimensional condition.
- It is not claimed that C in Theorem 1 fails to be a commutator of two positive *non-compact* operators.
- Bilateral shifts are not treated.

**Idea of Theorem 1.** On an edge (x,y) of a directed graph, the diagonal entries of A, B contribute b_{xy}(a_{xx} − a_{yy}) + a_{xy}(b_{yy} − b_{xx}) to the (x,y) entry of AB − BA. If the graph has large chromatic number and a, b are bounded, some edge has nearly equal diagonal entries at its two ends, so this contribution is small there. The rest of the entry is at most Σ_{z≠x,y} a_{xz}b_{zy}. A random choice of norm makes this sum small on many copies of the graph, although the adjacency operator has norm at most 1. So writing the adjacency operator as a commutator is expensive, and the cost is unbounded. Compactness of A or B enters through a lemma that forces A and B to be triangular, so that they can be compressed to the finite blocks.

**Conventions.** Lattices are real. For a finite or countable set Ω, e_x is the unit vector at x. An operator T has entries T(x,y) (row x, column y), so Te_y = Σ_x T(x,y)e_x. In all lattices below, except ℓ^∞ in Section 5, the span of the e_x is dense, the coordinates are unconditional, and T ≥ 0 means that all entries are ≥ 0. Then (AB)(x,y) = Σ_z A(x,z)B(z,y), because Be_y = Σ_z B(z,y)e_z converges in norm. 1_S is the indicator of S.

## 1. The finite lattices

**The graph.** Fix R ≥ 2. By Erdős's theorem (*Graph theory and probability*, 1959) there is a finite graph with chromatic number at least R and girth greater than 2R. Deleting vertices one at a time lowers the chromatic number by at most 1 each time, so some induced subgraph Γ_0 has chromatic number exactly R; its girth is still greater than 2R. Fix a proper colouring of Γ_0 with colours 1, …, R and direct each edge from the smaller to the larger colour. Let V be the vertex set and q = |V| ≥ 2. Write x → y for a directed edge. Directed paths have at most R − 1 edges.

(U) *For x, y ∈ V there is at most one directed path from x to y.* Two different ones would give a cycle of length at most 2(R−1).

Let D[x] be the set consisting of x and all z reachable from x by a directed path. By (U):

(1.1) if x → y is an edge, z ≠ x, y and z ∈ D[x], then y ∉ D[z]

(otherwise x → … → z → … → y would be a second path from x to y).

**The index set.** For integers s, m ≥ 1 let Ω = {1..s} × {1..m} × V. The set {j}×{i}×V is *copy* (j,i), and Ω_j = {j}×{1..m}×V is *group* j. So N := |Ω| = smq. Each copy carries the directed graph Γ_0; there are no edges between copies. Let C_0 be the operator on R^Ω with C_0(x,y) = 1 if x → y and 0 otherwise. Then C_0^k(x,y) is the number of directed paths with k edges from x to y. It is 0 or 1, and C_0^R = 0. The sets D[x] are defined in Ω as well; D[x] lies in the copy of x and |D[x]| ≤ q.

**The norm.** A *transversal* is a set S ⊂ Ω with exactly one point in each group. Let F be a finite family of transversals and let F⁺ consist of the members of F and all one-point sets. Put

‖u‖ = max { Σ_{x∈S} (C_0^k|u|)(x) : 0 ≤ k ≤ R−1, S ∈ F⁺ }.

This is a lattice norm on R^Ω. Write E(F) for the resulting Banach lattice. For S ∈ F⁺ and 0 ≤ k ≤ R−1 let g_{S,k} = (C_0^T)^k 1_S ≥ 0, so that ‖u‖ = max ⟨g_{S,k}, |u|⟩.

**Lemma 1.** In E(F):
(a) ‖C_0‖ ≤ 1;
(b) |u(x)| ≤ ‖u‖ for all x, and ‖e_y‖ = 1 for all y;
(c) ‖1_{Ω_j}‖ ≤ q;
(d) if A ≥ 0 and ‖A‖ ≤ M, then all entries of A are at most M; if moreover S ∈ F⁺, 0 ≤ k ≤ R−1, u ≥ 0, then ⟨g_{S,k}, Au⟩ ≤ M‖u‖.

*Proof.* (a) |C_0u| ≤ C_0|u|, so ‖C_0u‖ ≤ max_{k,S} Σ_S C_0^{k+1}|u| ≤ ‖u‖, since C_0^R = 0. (b) The first part is the case k = 0, |S| = 1. For the second, Σ_{x∈S} C_0^k(x,y) has at most one nonzero term, since x must lie in the group of y, and that term is at most 1. (c) S has at most one point x in Ω_j, and (C_0^k 1_{Ω_j})(x) is the number of paths with k edges starting at x, which is at most |D[x]| ≤ q by (U). (d) A(x,y) ≤ ‖Ae_y‖ ≤ M by (b). The second claim is the definition of the norm. ∎

## 2. Off-diagonal products are small on some copy

**Lemma 2.** Let M ≥ 1 be real and let Γ_0, R, q be as above. There are s, m and a family F such that for all A, B ≥ 0 on E(F) with ‖A‖, ‖B‖ ≤ M there is a copy in which every edge x → y satisfies

(2.1) Σ_{z∈Ω, z≠x,y} A(x,z)B(z,y) ≤ 1/2.

*Proof.* Put s = ⌈700M²q²⌉ and L = N³ = (smq)³. The number m will be chosen large, depending on M, q, R (s does not depend on m). Let F = {S_1, …, S_L}, where S_l = {ω_1^l, …, ω_s^l} and the ω_j^l ∈ Ω_j are independent and uniformly distributed. We show that F works with positive probability for large m.

**Step 1: discretization.** Put δ_0 = 1/(16MN). Round the entries of A and B down to multiples of δ_0. The new matrices Ã ≤ A, B̃ ≤ B are nonnegative and still have norm at most M. Since all entries are at most M (Lemma 1(d)), each product A(x,z)B(z,y) changes by at most 2Mδ_0, and the sum in (2.1) by at most 2MNδ_0 = 1/8. So it suffices to prove (2.1) with 3/8 in place of 1/2 for matrices in the set 𝒢 of nonnegative matrices with entries in δ_0ℤ ∩ [0,M]. There are at most (16M²N + 1)^{2N²} pairs (A,B) ∈ 𝒢².

Fix (A,B) ∈ 𝒢², independently of F. Call F *bad for (A,B)* if ‖A‖, ‖B‖ ≤ M in E(F) and every copy contains an edge x → y with Σ_{z≠x,y} A(x,z)B(z,y) > 3/8. Note that the second condition does not depend on F. We may assume that it holds, and we bound the probability that F is bad.

**Step 2: two types.** Consider a copy and an edge x → y in it with sum > 3/8. Split the sum into the parts z ∉ D[x] and z ∈ D[x]∖{x,y}. One of the following holds.

- *Type I:* Σ_{z∉D[x]} A(x,z)B(z,y) > 3/16. Put σ = x, π = y.
- *Type II:* Σ_{z∈D[x]∖{x,y}} A(x,z)B(z,y) > 3/16. As there are at most q such z and A(x,z) ≤ M, some z ∈ D[x]∖{x,y} has B(z,y) > δ := 3/(16Mq). By (1.1), y ∉ D[z]. Put σ = z, π = y.

Choose one type for each copy (j,i), and the points σ(j,i), π(j,i), *both in the copy (j,i)*. In each group one of the two types occurs in at least m/2 copies. So there is one type τ ∈ {I, II} and a set J of at least s/2 groups such that for j ∈ J the set I_j of indices i for which copy (j,i) has type τ satisfies |I_j| ≥ m/2. All these choices depend only on (A,B).

For a transversal S = {ω_1, …, ω_s} let W = W(S) be the set of j ∈ J with ω_j ∈ {σ(j,i) : i ∈ I_j}. For j ∈ W let π_j = π(j,i) be the partner of ω_j = σ(j,i). For random S the events {j ∈ W}, j ∈ J, are independent, each of probability |I_j|/(mq) ≥ 1/(2q). So 𝔼|W| ≥ s/(4q), and by Chernoff's bound

(2.2) P(|W| < s/(8q)) ≤ exp(−s/(32q)) ≤ e^{−21}.

(Here s/(32q) ≥ 700M²q/32 > 21.)

**Step 3: a consequence of badness.** Let F be bad for (A,B), S = S_l ∈ F, and suppose |W(S)| ≥ s/(8q). For j ∈ W put

- if τ = I: ψ_j = (Be_{π_j})·1_{Ω∖D[ω_j]}, and t = 3s/(128qM);
- if τ = II: ψ_j = e_{π_j}, and t = 3s/(128M²q²).

Let u = Σ_{j∈W} ψ_j ≥ 0. We claim ‖u‖ > t.

*Type I.* By Lemma 1(d) with k = 0, M‖u‖ ≥ ⟨1_S, Au⟩ ≥ Σ_{j∈W} Σ_{z∉D[ω_j]} A(ω_j,z)B(z,π_j) > (3/16)|W| ≥ 3s/(128q).

*Type II.* M‖u‖ ≥ ⟨1_S, Bu⟩ ≥ Σ_{j∈W} B(ω_j,π_j) > δ|W| ≥ 3s/(128Mq²).

This proves the claim. So there are k ∈ {0..R−1} and S′ ∈ F⁺ with

(2.3) Σ_{j∈W} ⟨g_{S′,k}, ψ_j⟩ > t.

**Step 4: the probability of (2.3) for S′ independent of S.** Call a set S′ having at most one point in each group *good* if ⟨g_{S′,k}, Be_y⟩ ≤ M and ⟨g_{S′,k}, B1_{Ω_j}⟩ ≤ Mq for all k, y, j. This depends only on B and S′. If ‖B‖ ≤ M in E(F), then every S′ ∈ F⁺, and every subset of such a set, is good, by Lemma 1(b),(c),(d) and because g_{S′,k} is monotone in S′.

Let S′ be a fixed good set, and let the ω_j (j in some subset J′ of J) be independent and uniform in Ω_j. Consider X_j = 1_{j∈W}⟨g_{S′,k}, ψ_j⟩, j ∈ J′. These are independent.

*Type I.* 0 ≤ X_j ≤ ⟨g_{S′,k}, Be_{π_j}⟩ ≤ M. The points π(j,i), i ∈ I_j, lie in different copies, so they are distinct, and

𝔼X_j ≤ (1/(mq)) Σ_{i∈I_j} ⟨g_{S′,k}, Be_{π(j,i)}⟩ ≤ (1/(mq)) ⟨g_{S′,k}, B1_{Ω_j}⟩ ≤ M/m.

*Type II.* X_j ∈ [0,1] as in Lemma 1(b), and 𝔼X_j ≤ (1/(mq)) ⟨g_{S′,k}, 1_{Ω_j}⟩ ≤ 1/m as in Lemma 1(c).

For independent Y_j ∈ [0,1] with Σ𝔼Y_j ≤ μ, Chernoff's bound gives P(ΣY_j ≥ ρ) ≤ (eμ/ρ)^ρ for ρ > 0 (trivially if ρ ≤ μ). Apply it with μ = s/m to Y_j = X_j/M in type I and Y_j = X_j in type II. Put

ρ_I = t/M = 3s/(128qM²) ≥ 16, ρ_II = t = 3s/(128M²q²) ≥ 16.

Since e·128/3 < 116, we get for each fixed k

(2.4) P(Σ_j X_j ≥ t) ≤ (116M²q²/m)^{ρ_τ},

and, in type I, P(Σ_j X_j ≥ t/4) ≤ (464M²q²/m)^{ρ_I/4}, where ρ_I/4 ≥ 4.

**Step 5: the case S′ = S.** The functional g_{S,k} is the sum of g_{ω_i,k} := (C_0^T)^k e_{ω_i} over i = 1..s, and g_{ω_i,k} is supported in D[ω_i], hence in Ω_i.

*Type II.* Here ⟨g_{ω_i,k}, e_{π_j}⟩ = 0 for i ≠ j (different groups), and for i = j because π_j ∉ D[ω_j]. So (2.3) cannot hold with S′ = S.

*Type I.* Here ⟨g_{ω_j,k}, ψ_j⟩ = 0, since ψ_j vanishes on D[ω_j]. So the left side of (2.3) is Σ_{j∈W} Σ_{i≠j} ⟨g_{ω_i,k}, ψ_j⟩, a sum of nonnegative terms over ordered pairs i ≠ j. If I ⊂ {1..s} is uniformly random, a given pair satisfies i ∈ I, j ∉ I with probability 1/4. So some I satisfies Σ_{j∈W∖I} ⟨g_{S_I,k}, ψ_j⟩ > t/4, where S_I = {ω_i : i ∈ I} is good. For fixed I and k, condition on the ω_i with i ∈ I and apply Step 4 to S′ = S_I and J′ = J∖I. The union over I and k has probability at most R·2^s·(464M²q²/m)^{ρ_I/4}.

**Step 6: conclusion.** Let F be bad for (A,B). By Steps 2–5, each l ∈ {1..L} satisfies at least one of the following.

- (α) An event depending on S_l only: |W(S_l)| < s/(8q), or (2.3) holds with S = S_l and a good one-point set S′, or the event of Step 5 holds (for a good S_I).
- (β) (2.3) holds with S = S_l, |W(S_l)| ≥ s/(8q) and S′ = S_{l′} good, for some l′ < l.
- (γ) The same for some l′ > l.

Let p_1 be the probability of (α), and p_2 the maximal probability of (2.3) for a random S and a fixed good S′ (union over k included). Then p_2 ≤ R(116M²q²/m)^{16} and

p_1 ≤ e^{−21} + N·R(116M²q²/m)^{16} + R·2^s(464M²q²/m)^{4}

as soon as 464M²q² ≤ m. With s, q, R, M fixed and m → ∞, N = sqm and L = (sqm)³ are polynomials in m of degree 1 and 3. So for large m, p_1 ≤ e^{−9} and Lp_2 ≤ e^{−9}.

One of (α), (β), (γ) holds for at least L/3 indices l. For (α), independence gives probability at most 2^L p_1^{L/3}. For (β), expose S_1, S_2, … in order: given S_1, …, S_{l−1}, the event for l has conditional probability at most Lp_2, so the probability of at least L/3 occurrences is at most 2^L(Lp_2)^{L/3}. For (γ) use the reverse order. In total

P(F is bad for (A,B)) ≤ 3·2^L e^{−3L} ≤ 3e^{−2.3L}.

By Step 1, the probability that F is bad for some pair in 𝒢² is at most 3·exp(2N² log(16M²N+1) − 2.3N³), which is less than 1 for large m. Any F that is bad for no pair has the required property. ∎

## 3. The cost of a commutator is unbounded

**Proposition 3.** For every real M ≥ 1 there are a finite set Ω, a lattice norm on R^Ω with ‖e_x‖ = 1 for all x, and a nilpotent entrywise nonnegative operator C_0 with ‖C_0‖ ≤ 1, such that no A, B ≥ 0 with ‖A‖, ‖B‖ ≤ M satisfy AB − BA ≥ C_0 entrywise. Moreover C_0 is the adjacency matrix of an acyclic directed graph.

*Proof.* Let R be an integer with R > (8M² + 1)², and take Γ_0, and F from Lemma 2, for this R and M. Suppose A, B ≥ 0 have norms at most M and AB − BA ≥ C_0. Take a copy as in Lemma 2. By Lemma 1(d) the diagonal entries lie in [0,M]. Cover [0,M] by at most 8M² + 1 half-open intervals of length 1/(8M), and colour a vertex x of the copy by the pair of intervals containing A(x,x) and B(x,x). Fewer than R colours are used, and the copy has chromatic number R. So some edge x → y has |A(x,x) − A(y,y)| < 1/(8M) and |B(x,x) − B(y,y)| < 1/(8M). Hence

1 = C_0(x,y) ≤ (AB − BA)(x,y)
 ≤ B(x,y)(A(x,x) − A(y,y)) + A(x,y)(B(y,y) − B(x,x)) + Σ_{z≠x,y} A(x,z)B(z,y)
 ≤ M/(8M) + M/(8M) + 1/2 = 3/4,

a contradiction. (The terms z = x and z = y of AB − BA are A(x,x)B(x,y) + A(x,y)B(y,y) − B(x,x)A(x,y) − B(x,y)A(y,y). The remaining terms of −BA are ≤ 0.) ∎

## 4. Triangularity, and the proof of Theorem 1

**Lemma 4.** Let E be a Banach lattice of sequences on ℕ in which (e_i) is an unconditional basis with E's order the coordinatewise one. Let A, B ≥ 0 be operators on E, one of them compact, with C := AB − BA ≥ 0 and C(i,i+1) > 0 for all i. Then A and B are upper triangular.

*(The source paper states this for its Example 4.3, using results of Gao and an ideal-triangularization lemma. Here is a direct proof.)*

*Proof.* Let D = A + B. Write i ⇝ j if D^k(i,j) > 0 for some k ≥ 1. As 0 ≤ C ≤ AB ≤ D², we have i ⇝ i+1 for all i. Suppose D(i,j) > 0 for some i > j. Then i ⇝ j ⇝ j+1 ⇝ ⋯ ⇝ i. So j, j+1, …, i lie in one strongly connected class T of the relation ⇝. For x, y ∈ T, A(x,z)B(z,y) ≠ 0 implies x ⇝ z ⇝ y ⇝ x, so z ∈ T; the same holds with A, B exchanged. So the compressions A_T, B_T to the band E_T spanned by T satisfy [A_T, B_T] = C_T, where C_T ≥ 0, and C_T ≠ 0 because C(j,j+1) > 0. Also D_T = A_T + B_T, and for all x, y ∈ T some power D_T^k has a positive (x,y) entry, because the paths from x to y stay in T.

Let K be A_T or B_T, whichever is compact. K ≠ 0, since C_T ≠ 0. Fix λ > ‖D_T‖ and put G = (λ − D_T)^{-1} = Σ_{k≥0} D_T^k/λ^{k+1}. All entries of G are strictly positive. Hence all entries of the compact operator J = GKG are strictly positive. As J^n(x,x) ≥ J(x,x)^n and |J^n(x,x)| ≤ const·‖J^n‖, its spectral radius ρ is positive. By the Krein–Rutman theorem there are nonzero u ≥ 0 in E_T and φ ≥ 0 in E_T* with Ju = ρu and φJ = ρφ. Since J has strictly positive entries, u has strictly positive coordinates and φ(e_x) > 0 for all x.

*Case K = A_T.* Then [K, D_T] = [A_T, B_T] = C_T ≥ 0. By induction KD_T^k ≥ D_T^kK for all k, so Z := KG − GK ≥ 0. Let w = KGu ≥ 0. Then KG²w = KG(GKG)u = ρw, so

φ(ZGw) = φ(KG²w) − φ(GKGw) = ρφ(w) − ρφ(w) = 0.

As ZGw ≥ 0 and φ is strictly positive, ZGw = 0. But Gw = GKGu = ρu. So Zu = 0, and since u has strictly positive coordinates and Z ≥ 0, Z = 0.

*Case K = B_T.* Then [D_T, K] = C_T ≥ 0 and Z := GK − KG ≥ 0. Let φ′ = φGK ≥ 0. Then φ′G²K = (φGKG)GK = ρφ′, so

φ′(GZu) = φ′(G²Ku) − φ′(GKGu) = ρφ′(u) − ρφ′(u) = 0.

Here φ′G = φGKG = ρφ is strictly positive and Zu ≥ 0. So Zu = 0 and again Z = 0.

In both cases K commutes with G, hence with D_T = λ − G^{-1}. So C_T = ±[K, D_T] = 0, a contradiction. Therefore D(i,j) = 0 for i > j, and the same holds for A and B. ∎

**Proof of Theorem 1.** For n = 1, 2, … let Ω_n, E_n = (R^{Ω_n}, ‖·‖) and C_n be given by Proposition 3 with M = n. Let E = (⊕ E_n)_{ℓ²}. It is a Banach lattice, reflexive because the E_n are finite-dimensional, and the unit vectors form an unconditional basis with the coordinatewise order. Enumerate Ω = Ω_1 ∪ Ω_2 ∪ ⋯ as x_1, x_2, … so that the points of Ω_n precede those of Ω_{n+1}, and, inside Ω_n, x precedes y whenever x → y (possible because the graph is acyclic). Identify x_i with i. Define

C = ⊕_n (1/n)C_n + H, H(x_i, x_{i+1}) = 2^{−i}, all other entries of H equal to 0.

*C is positive, compact and quasinilpotent.* The first summand is the norm limit of its finite partial sums, since ‖C_n‖ ≤ 1. H is a norm convergent series of rank-one operators 2^{−i}e_{x_i} ⊗ e*_{x_{i+1}}, each of norm at most 2^{−i} because ‖e_x‖ = ‖e_x*‖ = 1. So C is compact. All entries C(i,j) with i ≥ j are 0. Let Q_n be the band projection onto E_1 ⊕ ⋯ ⊕ E_n and Q_n′ = 1 − Q_n. Then Q_n′CQ_n = 0, and Q_nCQ_n is a strictly upper triangular finite matrix, hence nilpotent. So the spectral radius of C is at most that of Q_n′CQ_n′, which is at most 1/(n+1) + Σ_{i>|Ω_1|+⋯+|Ω_n|} 2^{−i}. This tends to 0, so C is quasinilpotent.

*C is not a commutator of the required kind.* Suppose C = AB − BA with A, B ≥ 0 and one of them compact. Both are nonzero, so after replacing (A,B) by (cA, c^{-1}B) we may assume ‖A‖ = ‖B‖ = r. By construction C(i,i+1) ≥ 2^{−i} > 0 for all i, so A and B are upper triangular by Lemma 4. Let P_n be the band projection onto E_n. As Ω_n is an interval in the enumeration, P_nABP_n = (P_nAP_n)(P_nBP_n), and likewise for BA. So A_n = √n P_nAP_n and B_n = √n P_nBP_n satisfy

A_nB_n − B_nA_n = nP_nCP_n ≥ C_n, ‖A_n‖, ‖B_n‖ ≤ √n·r.

For n ≥ r² both norms are at most n, which contradicts Proposition 3 with M = n. ∎

**Remarks.** (1) The ℓ²-sum may be replaced by an ℓ^p-sum, 1 ≤ p < ∞, or a c_0-sum; the proof is the same. (2) Nothing contradicts the source paper. Its Theorem 3.1 writes each nilpotent C_n as AB − BA with A central and B nilpotent, but the norms are not bounded as n grows, and Proposition 3 says that this is unavoidable. Its theorem for Σ√c_{ij} < ∞ is about ℓ^p.

## 5. Weighted shifts on ℓ^p: proof of Theorem 2

This extends the earlier note [`../drnovsek/PROOF.md`](../drnovsek/PROOF.md), which treats nonincreasing positive weights. The new point is that the finite solution for *equal* weights transfers to all weights.

**The algebra.** Let U_n be the algebra of real upper triangular n×n matrices with |M|_W = Σ_{d=0}^{n−1} max_i |M(i,i+d)|. This norm is submultiplicative, monotone on nonnegative matrices, and does not increase under compression to an initial interval of indices, which is multiplicative on U_n. Let S_n be the matrix with ones on the first superdiagonal.

**Proposition 5.** For every n there are nonnegative Â, B̂ ∈ U_n with [Â,B̂] = S_n, |Â|_W ≤ 3.1 and |B̂|_W ≤ 152.

*Proof.* Induction on n. For n = 1 take Â = B̂ = 0. If n ≥ 3 is odd, compress a solution of size n+1. Let the size be 2n, and let (A_1,B_1) be a solution of size n. Put φ = 576, h(t) = 48 − √(48² − t) = Σ_{k≥1} h_kt^k, where h_k > 0, with convergence for |t| ≤ 2304. Then h(96 − h) = t, h(576) = 48 − 24√3 < 6.44, h(2304) = 48 and h′(576) = 1/√6912 < 0.0121. Let P = 152A_1, Q = B_1/152, T = Q + P/φ, h = h(P), ψ(t) = h(φt). So [P,Q] = S_n, |P|_W ≤ 471.2 < φ, |Q|_W ≤ 1 and |T|_W ≤ 2. In the block decomposition (H,L), where H_m is index 2m and L_m is index 2m+1 (0 ≤ m < n), put

Â = [1+T, 0; [h,T], T], B_0 = [96 − h, 1; 0, h], B̂ = B_0 + ψ(Â).

*Commutator.* ψ(Â) commutes with Â, so [Â,B̂] = [Â,B_0]. The blocks of [Â,B_0] are:

- (H,H): [1+T, 96−h] − [h,T] = [h,T] − [h,T] = 0.
- (H,L): (1+T) − T = 1.
- (L,H): [h,T](96−h) − h[h,T] = 96[h,T] − [h²,T] = [h(96−h),T] = [P,T] = [P,Q] = S_n.
- (L,L): [h,T] + [T,h] = 0.

The (H,L) block 1 consists of the entries (2m,2m+1), and the (L,H) block S_n of the entries (2m+1,2m+2). So [Â,B̂] = S_{2n}.

*Signs and shape.* [h,T] = [h(P),Q] = Σ_k h_k Σ_{i+j=k−1} P^iS_nP^j ≥ 0, so Â ≥ 0. The (H,H) block of ψ(Â) is ψ(1+T) ≥ ψ(P/φ) = h, so B̂ ≥ 0. The matrix [h,T] is strictly upper triangular, so all matrices are upper triangular in the interleaved order.

*Norms.* A block matrix [X,Y;Z,X′] in the interleaved order satisfies |·|_W ≤ Σ_d max(max_i|X(i,i+d)|, max_i|X′(i,i+d)|) + |Y|_W + |Z|_W, because X, X′ occupy the even superdiagonals and Y, Z the odd ones (Z strictly upper triangular). As T ≤ 1+T, |Â|_W ≤ |1+T|_W + |[h,T]|_W ≤ 3 + Σ_k kh_kφ^{k−1} = 3 + h′(576) < 3.1. So |ψ(Â)|_W ≤ h(576·3.1) ≤ h(2304) = 48. Since 0 ≤ B̂ ≤ [96,1;0,h] + ψ(Â), |B̂|_W ≤ 96 + 6.44 + 1 + 48 < 152. ∎

**Transfer.** For v ∈ [0,1]^{n−1} define Φ_v on U_n by Φ_v(M)(i,j) = M(i,j)·∏_{i≤l<j} v_l. This is an algebra homomorphism of U_n, since the products over [i,z) and [z,j) multiply to the product over [i,j). It maps S_n to the weighted shift C_v with superdiagonal v. Moreover Φ_v(M) = Σ_d Δ_dC_v^d with diagonal Δ_d = diag(M(i,i+d)). So ‖Φ_v(M)‖ ≤ |M|_W on every ℓ^p, because ‖C_v‖ ≤ 1. Scaling gives:

**Corollary 6.** If 0 ≤ v_i ≤ W for all i and W > 0, there are nonnegative upper triangular A, B with [A,B] = C_v, ‖A‖ ≤ 472W and ‖B‖ ≤ 1 on every ℓ^p_n, 1 ≤ p ≤ ∞. *(Take 152W·Φ_{v/W}(Â) and Φ_{v/W}(B̂)/152.)*

**Assembly.** Split ℕ into consecutive pieces I_1, x_1, y_1, I_2, x_2, y_2, …, where the I_k are finite nonempty intervals and x_k, y_k are single indices. Put W_1 = 1/2 + sup_i w_i and W_k = 2^{−k} + sup{w_i : i ≥ y_{k−1}} for k ≥ 2. Choosing I_{k−1} long enough, we get W_k ≤ 2^{1−k} for k ≥ 2. So (W_k) is positive and nonincreasing, ΣW_k < ∞, and w_i ≤ W_k for i ∈ I_k ∪ {x_k,y_k} and for i = y_{k−1}. Put t_k = 510Σ_{j≥k}W_j, so t_k → 0 and t_{k−1} ≥ t_k + 510W_k.

Let (A_k,B_k) be given by Corollary 6 for the weights inside I_k, with W = W_k. Let f_k, l_k be the first and last elements of I_k, and G_k = I_k ∪ {x_k}. Recall that (t − X)^{-1} ≥ 0 with norm at most 1/(t − ‖X‖) if X ≥ 0 and t > ‖X‖. Define

- m_k = w_{l_k}(2 − B_k)^{-1}e_{l_k} ≥ 0, so ‖m_k‖ ≤ W_k; α_k = t_k + W_k; A_{G_k} = [A_k, m_k; 0, α_k], B_{G_k} = [B_k, 0; 0, 2];
- the column n_k on G_k with n_k(x_k) = w_{x_k}/W_k ≤ 1 and n_k|_{I_k} = n_k(x_k)(t_k − A_k)^{-1}m_k. As t_k − ‖A_k‖ ≥ 38W_k, n_k ≥ 0 and ‖n_k‖ ≤ 1.1;
- for k ≥ 2 the row r_k = w_{y_{k−1}}e_{f_k}^T(t_{k−1} − A_{G_k})^{-1} on G_k. As ‖A_{G_k}‖ ≤ 472W_k + W_k + α_k = 474W_k + t_k ≤ t_{k−1} − 36W_k, r_k ≥ 0 and ‖r_k‖ ≤ 1/36.

Let A be block diagonal with blocks A_{G_k} on G_k and t_k at y_k. Let B have diagonal blocks B_{G_k} on G_k and 0 at y_k, the columns n_k at G_k × {y_k}, the rows r_k at {y_{k−1}} × G_k, and zeros elsewhere. Both are nonnegative and upper triangular. The block norms of A are at most 474W_k + t_k → 0, so A is compact on ℓ^p, 1 ≤ p ≤ ∞, and on c_0. The three parts of B map disjoint blocks one-to-one to disjoint blocks, so ‖B‖ ≤ 2 + 1.1 + 1 = 4.1. B also maps c_0 to c_0, since its columns are finitely supported.

*Commutator.* The (X,Y) block of [A,B] is A_XB_{XY} − B_{XY}A_Y, which vanishes where B_{XY} = 0.

1. (G_k,G_k): on I_k this is [A_k,B_k], the weights inside I_k. The column at x_k is 2m_k − B_km_k = w_{l_k}e_{l_k}. The row at x_k is 0.
2. (G_k,y_k): (A_{G_k} − t_k)n_k has x_k entry W_kn_k(x_k) = w_{x_k} and I_k part (A_k − t_k)n_k|_{I_k} + n_k(x_k)m_k = 0.
3. (y_{k−1},G_k): r_k(t_{k−1} − A_{G_k}) = w_{y_{k−1}}e_{f_k}^T.
4. (y_k,y_k): 0.

These are the entries of C. All entries of AB and BA are finite sums. For p < ∞ and c_0 the matrix identity is an operator identity by density. For p = ∞ the rows of A and B are uniformly absolutely summable, so the composition of the operators is given by the matrix product. ∎

**Remark 5.1 (what the method says about ℓ^p).** For a strictly upper triangular C ≥ 0 on ℓ^p_n let κ(C) be the minimum of ‖A‖‖B‖ over A, B ≥ 0 with [A,B] = C. This set is nonempty by Corollary 3.2 of the source. For fixed n, κ is lower semicontinuous by compactness, and κ(cC) = cκ(C). *If Problem 17 has a positive answer on ℓ^p, 1 ≤ p < ∞, then κ is bounded on the contractions, uniformly in n.* Otherwise pick contractions C_k ≥ 0 with κ(C_k) ≥ k², and superdiagonal perturbations H_k ≥ 0 with strictly positive superdiagonal, so small that κ(C_k + kH_k) ≥ k²/2. Put C = ⊕(C_k/k + H_k) + (small positive entries joining consecutive blocks). As in Section 4, C is compact and quasinilpotent, Lemma 4 applies, and [A,B] = C would give ‖A‖‖B‖ ≥ κ(C_k/k + H_k) ≥ k/2 for all k. Whether κ is bounded on ℓ^p is not decided here. The solutions of Section 5 are series in C with bounded diagonal coefficients. The colouring argument of Proposition 3 shows that solutions of this form with uniform bounds do not exist for general C, so other operators are needed on ℓ^p.

## 6. Steps most worth a referee's attention

1. **Lemma 2, Steps 3–5.** The test vector u is built from S itself. The terms where S meets its own descendants must vanish exactly: in type I because ψ_j is cut off on D[ω_j], in type II because y ∉ D[z], which is (1.1) and uses (U).
2. **Lemma 2, Steps 4 and 6.** "Good" depends on B and S′ only, so the bound is legitimate for (A,B) fixed before F is drawn. The union over the discretized pairs then costs exp(O(N² log N)) against exp(−2.3N³). The points π(j,i) must be distinct for different i; this holds because each lies in its own copy.
3. **Lemma 4.** Triangularity uses that one factor is compact, and that all consecutive entries of C are positive. The latter is why H is added.

## 7. Checks made

Both scripts need numpy, scipy and python-flint, and run in about 5 seconds each. They are sanity checks; the proofs do not depend on them.

- `check_shift.py` (ball arithmetic): Proposition 5 for n ≤ 64 (|Â|_W ≤ 2.353, |B̂|_W ≤ 110.3, error below 10^{−84}, no negative entry); the transfer to random weights in [0,1] with zeros, n = 33; the assembly with 5 blocks and non-monotone weights. Last line: `check_shift: OK`.
- `check_lattice.py`: a small instance of Section 1 (the 7-cycle with R = 3, s = 6, m = 12, 40 random transversals). It verifies (U), (1.1), ‖C_0‖ ≤ 1, ‖e_y‖ = 1, ‖1_{Ω_j}‖ ≤ q and the edge inequality of Proposition 3. It also shows that an in-copy matching z ← y with y ∉ D[z] has norm growing with s (at least 3, 7, 19, 27 for s = 7, 28, 70, 140), which is the mechanism behind type II. Last line: `check_lattice: OK`.
- The parameters needed in Lemma 2 are far too large for a direct computation, so the counterexample itself is supported by the proof only.

## 8. Literature

- Used: arXiv:2410.00416 (statement); arXiv:1707.00882 (context, Example 4.3, Question 4.4); Erdős's theorem on graphs with large girth and chromatic number (standard, original paper not opened); the Krein–Rutman theorem; Chernoff bounds. The doubling step of Section 5 comes from the earlier note in this repository.
- The idea of ruling out operators by a random choice of the unit ball goes back to E. D. Gluskin's random finite-dimensional spaces (mentioned from memory, not consulted).
- Search of 23 December 2026: no earlier solution of Problem 17 found. Details and limits are in [STATUS.md](STATUS.md).

## Remarks added after the review

An independent AI referee rederived every step by hand and found **no gap** ([report](../poscomm-review/REPORT.md)):
the problem wording, the lattice and the operator C (positive, compact, quasinilpotent), Lemma 4, the finite lower
bound, the union bound, the assembly of Theorem 1, and Theorem 2 are each marked correct. This is not human peer
review. **Theorem 1 rests on the hand proof only**: no computation reaches its parameters.

1. **Points checked on request.** Problem 17 is quoted verbatim and "Banach lattice" is unrestricted, so one lattice
   answers it as posed; no theorem of arXiv:1707.00882 contradicts Theorem 1. Lemma 4: both cases (A compact, B
   compact) check, including the signs; compression to blocks is exact for triangular A and B and does not increase
   norms. Lemma 2 gives one copy in which every edge has off-diagonal sum ≤ 1/2; colouring vertices by the pair
   (a_xx, b_xx) then gives one edge that works for both diagonals, total at most 3/4 < 1. The net is fixed before the
   random norm is drawn (entries are ≤ M for every F; rounding down keeps the operator norm ≤ M because the norm is a
   lattice norm). The union bound 3·2^L·e^{−3L} with L = N³ beats exp(O(N² log N)). Paths have chromatic number 2, so
   the colouring step fails for them, consistent with Proposition 5; the write-up does not prove too much.
2. **Wording fixes suggested (none is a gap; not carried out in the text above).** (a) Section 8 cites STATUS.md for
   search details that are not there. (b) Lemma 2 should state the order of choice: M, R, the graph, q, then s, then
   m, then L; the factor 2^s is harmless because s is fixed before m. (c) Remark (2) should say that C violates
   Σ√c_ij < ∞; the source's proof of its Theorem 4.1 also works on E. (d) Step 1 should say explicitly that Lemma 1(d)
   gives entries ≤ M for every F, which is why the net does not depend on F. (e) The headline should keep saying that
   the counterexample is a specially built lattice, with ℓ^p and L^p open.
3. **The referee's numerics** (heuristic searches; upper bounds on the minimal cost only; not evidence for or against
   Theorem 1): for paths, small trees and 5-, 7-, 9-cycles in ℓ¹, ℓ², ℓ^∞ the cost found stays small (cycles about 1.0
   to 1.13; paths in ℓ² from 1.52 at n = 3 to 7.02 at n = 16). In norms of the write-up's type, three explicit ways of
   routing C₀ through other copies cost at least 6, 18, 35, 117, 330, 1323 for s = 4, 8, 16, 32, 64, 128. An
   independent 120-digit test of Theorem 2 (different method, four weight sequences), a check that the constants of
   Lemma 2 close for m = 464 M² q² R 2^s, and 3000 random checks of the path identities all pass; the coordinating
   session reran these three scripts.
4. **Priority.** No earlier answer to Problem 17 was found (arXiv, OpenAlex, zbMATH Open, Zenodo, web). Not reached:
   the published Studia Math. text, MathSciNet, Google Scholar, embargoed Zenodo deposits, Erdős 1959.
5. **Not checked.** Remark 5.1 is a sketch (the referee finds its argument sound). No formal verification.
6. The author's two last edits (a remark on complex lattices by complexification; in Remark 5.1 "do not exist for
   general C" → "for the adjacency operators C₀ of Section 1") and the final STATUS.md update were never applied; see
   the index.

## Remarks added after the second review

A second independent AI referee, who did not read the first report or the remarks above until its own verdict was
written, rederived Theorem 1 and found **no gap and no wrong constant** ([report](../poscomm-review2/REPORT.md)).
The review took under five minutes, so it should be weighed accordingly. It is not human peer review; two agreeing
AI reviews may share blind spots.

1. **Cross-block terms.** A and B may have entries between different blocks. Compressing AB − BA to block n gives
   [A_nn, B_nn] + Σ_{m≠n}(A_nm B_mn − B_nm A_mn), and the cross terms vanish term by term: all of Ω is put in one
   global order in which each Ω_n is an interval, H makes every consecutive entry of C positive, Lemma 4 makes A and
   B upper triangular for that order, and A(x,z)B(z,y) ≠ 0 with x, y ∈ Ω_n then forces x ≤ z ≤ y, so z ∈ Ω_n.
2. **Lemma 4.** Both cases rederived with signs. Compactness is used only for Krein–Rutman applied to GKG, whose
   entries are all positive; it is needed (the report gives a positive non-compact pair with a lower triangular
   factor).
3. **Lemma 2.** The net depends only on M and N. The test vector is built from S itself; its self-terms vanish
   exactly (by the cut-off in type I, by unique paths in type II); the other terms are decoupled by a random split
   and the conditioning is legitimate. The union bound 3·exp(2N² ln(16M²N+1) − 2.3N³) closes because L = N³.
   Parameters are chosen in the order M, R, graph, s, m, L. The referee rates Steps 3–6 the most delicate part.
4. **Other checks.** The lattice norm and its normalisations hold for every outcome; C is compact and
   quasinilpotent; the assembly forces ‖A‖‖B‖ ≥ n for every n; nothing in arXiv:1707.00882 contradicts the claim;
   the argument does not prove too much (paths fail the colouring step, ℓ^p norms fail Lemma 2, in finite dimension
   only the cost is bounded below).
5. **Computations** (`check2.py`, exact; rerun by the coordinating session, passes): the entry identity; unique
   paths on 75 random graphs; the norm properties and Steps 3–5 on 12 toy lattices; the non-compact example; the
   Step 6 inequalities with 60-digit logarithms at placeholder parameter values.
6. **Not checked in the second review:** Theorem 2; priority; the original sources for Erdős's theorem,
   Krein–Rutman and Chernoff bounds.
