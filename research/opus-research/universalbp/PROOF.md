# A quadratic lower bound for universal bipartite permutation graphs

*AI-generated research draft. It has not been peer reviewed.*

**Source question.** B. Alecu, V. Lozin, D. Malyshev, *Critical properties of bipartite permutation graphs*,
J. Graph Theory 2023, [Conjecture 4](https://wrap.warwick.ac.uk/id/eprint/177691/) (p. 24):

> "The minimum number of vertices in a bipartite permutation graph containing all n vertex bipartite permutation graphs is Ω(n²)."

"Containing" means as induced subgraphs, and the host must itself be a bipartite permutation graph.

**Verdict: SOLVED (the conjecture is true).** An independent AI referee checked every step and found no error ([report](../universalbp-review/REPORT.md)). No human expert has reviewed the proof yet.

**Theorem 1.** There is an absolute constant c > 0 such that, for all n ≥ 1, every bipartite permutation graph that
contains all n-vertex bipartite permutation graphs as induced subgraphs has at least c n² vertices.

The graph H_{n,n} with n² vertices is universal, so the minimum order is Θ(n²).

**Corollary 2.** Every 321-avoiding permutation that contains all 321-avoiding permutations of length n has length at least c n².
(Pass to inversion graphs. Pattern containment gives an induced subgraph. Every bipartite permutation graph is the
inversion graph of some permutation, which avoids 321 because the graph has no triangle.)

**Not claimed.** The constant is absurdly small (about e^{-10^7}) and no attempt was made to improve it. Nothing is claimed about
321-avoiding superpatterns that may themselves contain 321; those can have length O(n^{3/2}) (Bannister, Devanny, Eppstein,
[arXiv:1310.3770](https://arxiv.org/abs/1310.3770)). The previous bounds were n^{2-o(1)} (Theorem 15 of the source) and Ω(n²/log n)
(an earlier draft in this repository); neither is used here. A literature search (arXiv and web, December 2026) found no earlier proof or
disproof. Related work: a universal 321-avoiding permutation inside the class, which gives an upper bound only (Atminas, Kitaev, Lozin, Valyuzhenich, [arXiv:1307.6192](https://arxiv.org/abs/1307.6192));
Conjecture 3 of Albert, Engen, Pantone, Vatter, *Universal layered permutations* ([arXiv:1710.04240](https://arxiv.org/abs/1710.04240)), that some shortest universal permutation for Av(321) itself avoids 321.
That conjecture already fails for large n by the two bounds quoted above. *Not yet read:* the GitHub repository [arowana92/321-avoiding-superpatterns](https://github.com/arowana92/321-avoiding-superpatterns), which by its
search description disproves the same Conjecture 3 in Lean with a lower bound for 321-avoiding hosts. It should be read before any claim of novelty.

**Idea.** A host is a word over the integers (letters are rows). A zigzag walk through the rows is a pattern whose copies in the host are
essentially greedy subsequences, up to a shift of the rows. We build one walk of length O(n) which, under *every* row shift, is
forced to use up order n² letters of the host. The walk is random at several scales. A single random scale loses a factor log n, because it
needs a union bound over about n shifts. Once a gadget works for every shift at a small scale, the next scale needs a union bound only over
*coarse* shifts, so logarithms are replaced by iterated logarithms. Choosing the length of each visit uniformly at random makes the loss
at each scale a factor 1 - o(1), and the product of these factors converges.

---

## 1. Words and graphs

For a finite word W = W_1…W_N over ℤ let G(W) be the graph on the positions {1,…,N} in which, for i < j,

  i ~ j  ⇔  W_i = W_j + 1.  (1)

So positions carrying letters r and r+1 are adjacent exactly when the one with the *higher* letter comes *earlier*; other pairs are never adjacent.
We call the letter of a position its *row* and its index its *time*.

**Fact 1.1.** Every bipartite permutation graph with N vertices is G(W) for a word W of length N, and every G(W) is a
bipartite permutation graph.

*Proof.* The first part is Theorem 9 of the source: such a graph is a letter graph of a word in letters a_1,…,a_k with decoder
{(a_i,a_{i+1})}, i.e. for i<j, i ~ j iff the index of the later letter is one more than that of the earlier one (so the earlier letter has the smaller index). Replace a_t by the integer −t to get (1).
(This also follows from the universality of H_{N,N}, by Lozin and Rudolf.)
Conversely, for a position x with row r and time i put f(x) = r + i/(N+1). For x in row r, y in row r+1, x ~ y iff time(y) < time(x) iff f(y) − f(x) < 1.
If the rows differ by an odd number ≥ 3 then |f(x)−f(y)| > 2. So for x in an even row and y in an odd row, x ~ y iff |f(x)−f(y)| < 1. Draw x in an even row as a
segment from f(x) on a top line to f(x)+1 on a bottom line, and y in an odd row as a segment from f(y)+1 on top to f(y) on the bottom.
Segments of the same parity do not cross, and segments of different parity cross iff |f(x)−f(y)| < 1. The endpoints are distinct, since distinct positions have distinct
times. So G(W) is a permutation graph, with bipartition by parity of rows. ∎

**Reversal.** Let W⁻ be the word with W⁻_i = −W_{N+1−i}. If i<j and W_i = W_j+1, then position N+1−j precedes N+1−i in W⁻, and
its letter −W_j equals −W_i + 1. So i ↦ N+1−i is an isomorphism G(W) → G(W⁻). It negates rows and reverses time.

For u = (u_1,…,u_h) ∈ ℤ^h and s ∈ ℤ we say *W contains u+s* if (u_1+s,…,u_h+s) is a subsequence (not necessarily contiguous) of W.
A *walk* is a sequence of integers in which consecutive terms differ by exactly 1.

## 2. From induced subgraphs to shifted subsequences

**Proposition 2.1.** Let u be a walk of length h with values in [0,ℓ), ℓ ≥ 2, with first term 0 and last term 1. There is a bipartite permutation graph
P(u) with ℓ + 1 + 42h vertices such that, for every word W, if P(u) is an induced subgraph of G(W) then there is s ∈ ℤ such that W or W⁻ contains u+s.

*Construction.* Let v = uuu; this is a walk, since u ends at 1 and starts at 0. Write v = (v_1,…,v_{3h}). For an integer e let O_e be the word (e, e+1) repeated 7 times. Let

  p = (1, 2, …, ℓ+1) O_{v_1} O_{v_2} … O_{v_{3h}},  P(u) = G(p).

The first ℓ+1 letters are *helpers*; y_r denotes the helper in row r (1 ≤ r ≤ ℓ+1). By (1), y_r is adjacent to every block vertex in row r−1. In a block O_e let a_c (row e) and b_c (row e+1), c=1,…,7, be its vertices, in the time
order a_1 b_1 a_2 b_2 … a_7 b_7. By (1), b_c ~ a_d iff c < d.

Fix an induced embedding φ of G(p) in G(W). For a vertex x of G(p) let ρ(x) = W_{φ(x)} be its host row, and write x ≺ x' if φ(x) < φ(x') (host time). By (1), for all vertices x, x':

- (A) if x ~ x', then |ρ(x) − ρ(x')| = 1 and the one with the higher host row is earlier (≺);
- (B) if x ≁ x' and |ρ(x) − ρ(x')| = 1, then the one with the *lower* host row is earlier.

**Lemma 2.2 (triples).** In each block there are c < d such that, with a = a_c, b = b_c, a⁺ = a_d: ρ(a) = ρ(a⁺), |ρ(b) − ρ(a)| = 1, a ≁ b and b ~ a⁺.

*Proof.* For 2 ≤ c ≤ 6, a_c ~ b_1 gives ρ(a_c) ∈ {ρ(b_1) ± 1}, and b_c ~ a_7 gives ρ(b_c) ∈ {ρ(a_7) ± 1}. So the pair (ρ(a_c), ρ(b_c)) takes at most 4 values for
these 5 indices, and two indices c<d share it. Now a_c ≁ b_c, and b_c ~ a_d gives |ρ(b_c) − ρ(a_d)| = 1. ∎

Fix one such triple in every block, and let a^{(i)}, b^{(i)}, a^{(i)+} be the triple of the i-th block. Say block i has *type +* if ρ(b^{(i)}) = ρ(a^{(i)}) + 1 and *type −* if ρ(b^{(i)}) = ρ(a^{(i)}) − 1.
Replacing W by W⁻ (which negates ρ) if necessary, assume **the first block has type +**.
In a type + block, (A) and (B) give a ≺ b ≺ a⁺. Define the *offset* o_i = ρ(a^{(i)}) − v_i.

**Lemma 2.3.** All blocks have type +, and o_{i+1} − o_i ∈ {0, 2} for all i. If o_{i+1} = o_i then a^{(i)} ≺ a^{(i+1)}.

*Proof.* Let block i have type +. Write a,b,a⁺ for its triple, k = ρ(a) = ρ(a⁺), ρ(b) = k+1, e = v_i, and a',b',a'⁺ for the triple of block i+1. We have |ρ(a')−ρ(b')| = 1 and ρ(a'⁺)=ρ(a').

*Up step, v_{i+1} = e+1.* In p, a', a'⁺ are in row e+1 and b' is in row e+2. Block i is entirely earlier than block i+1, so by (1) no vertex of block i is adjacent to a vertex of block i+1
(the later block never has the lower letter of a pair of adjacent rows). Since e+1 ≤ ℓ−1, the helper y = y_{e+2} exists, and y ~ b, a', a'⁺.
By y ~ b, ρ(y) ∈ {k, k+2}; so ρ(a') ∈ {k−1, k+1, k+3}.

- ρ(a') = k−1. Then ρ(y) = k. From y ~ b, b ≺ y. From y ~ a', y ≺ a'. From a ≁ a' (rows k, k−1), a' ≺ a. So b ≺ y ≺ a' ≺ a ≺ b, a contradiction.
- ρ(a') = k+1. If ρ(b') = k: b ≁ b' (rows k+1, k) gives b' ≺ b; a⁺ ≁ a'⁺ (rows k, k+1) gives a⁺ ≺ a'⁺; b' ~ a'⁺ gives a'⁺ ≺ b'. So a⁺ ≺ a'⁺ ≺ b' ≺ b ≺ a⁺, a contradiction. Hence ρ(b') = k+2: type +, offset unchanged.
 Also a ≁ a' (rows k, k+1) gives a ≺ a'.
- ρ(a') = k+3. Then ρ(y) = k+2; y ~ b gives y ≺ b, and y ~ a' gives a' ≺ y. If ρ(b') = k+2: b ≁ b' gives b ≺ b', and a' ≁ b' gives b' ≺ a'. So b ≺ b' ≺ a' ≺ y ≺ b, a contradiction. Hence ρ(b') = k+4: type +, offset increased by 2.

*Down step, v_{i+1} = e−1.* In p, a', a'⁺ are in row e−1 and b' is in row e. Block i is earlier, so by (1) b ~ b' and a ~ a'. Hence ρ(b') ∈ {k, k+2} and ρ(a') ∈ {k−1, k+1}. As |ρ(a')−ρ(b')| = 1, three cases remain.

- ρ(a') = k−1, ρ(b') = k: type +, offset unchanged. Also a ~ a' gives a ≺ a'.
- ρ(a') = k+1, ρ(b') = k+2: type +, offset increased by 2.
- ρ(a') = k+1, ρ(b') = k: b ~ b' gives b ≺ b'; b' ≁ a' gives b' ≺ a'; a ~ a' gives a' ≺ a. So b ≺ b' ≺ a' ≺ a ≺ b, a contradiction.

Induction on i finishes the proof. ∎

*Proof of Proposition 2.1.* The number of vertices is ℓ+1+14·3h. The first block of the first copy of u (block 1) and the first block of the third copy (block 2h+1) both have v_i = 0, so a^{(1)} and a^{(2h+1)} are both in row 0 of p and both adjacent to the helper y_1.
Therefore |ρ(a^{(1)}) − ρ(a^{(2h+1)})| ≤ 2, i.e. o_{2h+1} − o_1 ≤ 2. By Lemma 2.3 the offset changes at most once in going from block 1 to block 2h+1. Hence it is constant on blocks 1,…,h or on blocks h+1,…,2h. On that copy of u, with constant offset s,
Lemma 2.3 gives a^{(i)} ≺ a^{(i+1)} for consecutive blocks, and these vertices have host rows v_i + s. So their images spell u+s as a subsequence of W (or of W⁻, if we replaced W). ∎

*Remark.* The one possible change of offset really occurs: removing the last letter r of a word and putting r+2 at the front does not change the graph.

## 3. Consumption, and one step of the recursion

Fix a word W of length N ≥ 1. For I ⊂ ℤ and 0 ≤ t ≤ t' ≤ N let μ(I; t, t') be the number of τ with t < τ ≤ t' and W_τ ∈ I.
For a sequence u = (u_1,…,u_h), s ∈ ℤ, and 0 ≤ t ≤ N, define greedy times T_0 = t and T_i = min{τ > T_{i−1} : W_τ = u_i + s} (∞ if there is none), and T(u,s,t) = T_h.
This is non-decreasing in t. If u+s occurs as a subsequence of W at times > t, then T(u,s,t) < ∞. If u is a concatenation u'u'', then T(u,s,t) = T(u'',s,T(u',s,t)).

**Definition.** For an integer ℓ ≥ 2 and reals h ≥ 2, κ > 0, *Property 𝒫(ℓ,h,κ)* says: there is a walk u of length at most h, with values in [0,ℓ), first term 0 and last term 1, such that

  for all s ∈ ℤ and 0 ≤ t ≤ N with T(u,s,t) < ∞:  μ([s,s+ℓ); t, T(u,s,t)) ≥ κhℓ.  (2)

The property depends on W. It says that u uses up at least κhℓ letters of its window under every shift and from every starting time.

**Lemma 3.1 (base).** For every even h ≥ 2, 𝒫(2,h,1/2) holds.

*Proof.* Take u = (0,1,0,1,…,0,1) of length h. If T(u,s,t) < ∞, at least h letters in {s,s+1} were used. ∎

**Lemma 3.2 (step).** Assume 𝒫(ℓ,h,κ). Let δ, A, K, m ≥ 1 be integers with K ≥ A ≥ 2, put ε = 1/A,

  ℓ' = K(ℓ+δ) + δ,  Λ = (1+ε)(A+1)/2 + 2,  h' = mΛh,

and assume

 (i) ℓ' ≤ h; (ii) (1 + 2N/(δκℓ)) · exp(−ε²m/2) < 1.

Then 𝒫(ℓ',h',κ') holds with

  κ' = κ (1−2ε) / [ (1+ε)(1+δ/ℓ)(1+6ε+ε²) ].

*Proof.* Let u be a walk given by 𝒫(ℓ,h,κ), and put X = κhℓ, B = KAX (real numbers).

**The random walk.** For 0 ≤ j < K let b_j = δ + j(ℓ+δ). Choose j_1,…,j_m uniform in {0,…,K−1} and a_1,…,a_m uniform in {1,…,A}, all independent. The walk u' starts at 0 and moves
monotonically by unit steps to b_{j_1}. It then performs a_1 copies of u translated by b_{j_1} (its first "visit"), ending at b_{j_1}+1. It moves monotonically to b_{j_2} and performs a_2 copies of u translated by b_{j_2}, and so on. After the
m-th visit it moves monotonically to 1. Consecutive copies of u join correctly (1 is followed by 0). Since ℓ+δ ≥ 3, b_{j}+1 is never equal to any b_{j'}, so the moves are well defined, and u' is a walk. Its values lie in [0,ℓ'), its first term is 0 and its last term is 1.
Each of the m+1 moves inserts at most ℓ' letters, so by (i) the moves use at most (m+1)ℓ' ≤ 2mh letters, and

  |u'| ≤ h Σ a_i + 2mh.

The a_i are independent, in [1,A], with mean (A+1)/2. By Hoeffding's inequality

  P( Σ a_i > (1+ε) m (A+1)/2 ) ≤ exp( −2 (εm(A+1)/2)² / (m(A−1)²) ) ≤ exp(−ε²m/2). (3)

If this event does not happen, |u'| ≤ h'.

**Coarse classes of shifts.** For q ∈ ℤ put

  E_{q,j} = [qδ + b_j, qδ + b_j + ℓ + δ) (0 ≤ j < K), R_q = ⋃_j E_{q,j} = [qδ+δ, qδ+ℓ').

The E_{q,j} are pairwise disjoint. Let s = qδ + σ with 0 ≤ σ < δ ("s is in class q"). Then

 s + b_j + [0,ℓ) ⊂ E_{q,j}, and R_q ⊂ [s, s+ℓ'). (4)

**The clock.** For a class q and a start t define τ_0 = t and, for i = 1,…,m, let τ_i be the least τ > τ_{i−1} with μ(E_{q,j_i}; τ_{i−1}, τ) ≥ a_i X (∞ if there is none, or if τ_{i−1} = ∞). Write τ_m = τ_m(q,t). It is non-decreasing in t.

*Claim 1.* If s is in class q, then T(u',s,t) ≥ τ_m(q,t).
Let T^{(i)} be the greedy time at which the i-th visit of u' (with shift s) is complete, T^{(0)} = t. We show T^{(i)} ≥ τ_i by induction. We may assume T^{(i)} < ∞. By (2), applied with shift s+b_{j_i}, each of the a_i copies of u uses at least X letters
from rows s+b_{j_i}+[0,ℓ) ⊂ E_{q,j_i}, during disjoint time intervals after T^{(i−1)} ≥ τ_{i−1}. So μ(E_{q,j_i}; τ_{i−1}, T^{(i)}) ≥ a_i X, which gives T^{(i)} ≥ τ_i.

**Cost of one visit.** Fix q and t. Let Z_i = min(B, μ(R_q; τ_{i−1}, τ_i)) if τ_i < ∞, and Z_i = B if τ_i = ∞. Let ℱ_{i−1} be generated by the choices of the first i−1 visits.

*Claim 2.* E[Z_i | ℱ_{i−1}] ≥ B/2.
If τ_{i−1} = ∞ this is trivial. Otherwise τ_{i−1} is determined by ℱ_{i−1}, and (j_i,a_i) is independent of ℱ_{i−1}. Let 0 ≤ x < B. Consider the first ⌊x⌋ letters of W after time τ_{i−1} whose rows are in R_q (all of them, if there are fewer), and let m_j be the number of them in E_{q,j}.
Then Σ_j m_j ≤ x. If a_i X > m_{j_i}, visit i is not complete when these letters have been read; so either it needs more than x letters of R_q (at least ⌊x⌋+1), or it is never completed. In both cases Z_i > x. For given j,
the number of a ∈ {1,…,A} with aX > m_j is max(0, A − ⌊m_j/X⌋) ≥ A − m_j/X. So

 P(Z_i > x | ℱ_{i−1}) ≥ (1/K) Σ_j (1 − m_j/(AX)) ≥ 1 − x/(KAX) = 1 − x/B.

Integrating over x ∈ [0,B) gives the claim.

As 0 ≤ Z_i ≤ B, the Azuma–Hoeffding inequality (Hoeffding's lemma applied conditionally at each step) gives, for fixed (q,t),

  P( Σ_i Z_i < (1−ε)mB/2 ) ≤ exp( −2(εmB/2)²/(mB²) ) = exp(−ε²m/2). (5)

If the event in (5) does not happen, then

  τ_m(q,t) = ∞ or μ(R_q; t, τ_m(q,t)) ≥ (1−ε)mB/2. (6)

**Which pairs (q,t) are needed.** Let M_q be the number of letters of W with rows in R_q. If M_q < X then no visit can be completed, so τ_m(q,t) = ∞ for all t with certainty. Consider q with M_q ≥ X. Let Δ = εmB/2 = mKX/2; since K ≥ 2, Δ ≥ X.
Let Δ_0 = ⌈Δ⌉. For an integer g ≥ 0 with gΔ_0 ≤ M_q let t_{q,g} be the least time t with μ(R_q; 0, t) = gΔ_0. It exists because μ(R_q; 0, ·) grows by 0 or 1 at each time. We require (6) for all pairs (q, t_{q,g}). The number of these pairs is at most

 Σ_{q: M_q ≥ X} (M_q/Δ + 1) ≤ (2/X) Σ_q M_q ≤ (2/X) · N · ℓ'/δ ≤ 2N/(δκℓ).

Here we used that R_q is an interval of ℓ'−δ integers starting at (q+1)δ, so a given row lies in R_q for at most ⌈(ℓ'−δ)/δ⌉ ≤ ℓ'/δ values of q; and then ℓ' ≤ h and X = κhℓ.
By (3), (5) and (ii) there is a choice of the j_i, a_i for which |u'| ≤ h' and (6) holds for all these pairs. Fix it.

**Conclusion.** Let s ∈ ℤ, 0 ≤ t ≤ N, with T(u',s,t) < ∞. Let q be the class of s. By Claim 1, τ_m(q,t) < ∞, so M_q ≥ X. Let g be maximal with gΔ_0 ≤ μ(R_q;0,t), and t* = t_{q,g} ≤ t. Then μ(R_q; t*, t) ≤ Δ_0 − 1 < Δ. By monotonicity τ_m(q,t*) ≤ τ_m(q,t) ≤ T(u',s,t) < ∞, so by (4) and (6)

 μ([s,s+ℓ'); t, T(u',s,t)) ≥ μ(R_q; t, T(u',s,t)) ≥ μ(R_q; t*, τ_m(q,t*)) − Δ ≥ (1−2ε) mB/2.

(If τ_m(q,t*) < t, the middle inequality is still true: then μ(R_q; t*, τ_m(q,t*)) ≤ μ(R_q;t*,t) < Δ, and the middle term is negative.)
Finally mB/2 = mKAκhℓ/2, and

 (1−2ε)(mKAκhℓ/2)/(h'ℓ') = κ(1−2ε) · (Kℓ/ℓ') · A/(2Λ).

Here 2Λ/A = (1+ε)² + 4ε = 1+6ε+ε², and ℓ' ≤ (K+1)(ℓ+δ), so Kℓ/ℓ' ≥ 1/((1+1/K)(1+δ/ℓ)) ≥ 1/((1+ε)(1+δ/ℓ)). So the lower bound is at least κ'h'ℓ', which is (2) for u'. ∎

*Remark.* The uniform random number of copies a_i is what makes Claim 2 sharp. With a fixed visit length, a host serving the sub-windows in long bursts would save a constant factor at every scale.

## 4. The recursion

**Proposition 4.1.** There are absolute constants c_0 > 0 and n_0 such that for n ≥ n_0 and every word W of length N ≤ n², Property 𝒫(ℓ,h,κ) holds for some ℓ ≤ n, h ≤ n, κ with κhℓ ≥ c_0 n².

*Proof.* Let C = 10^7. We use these elementary facts, valid for all real a ≥ C:

  a² ≥ 7(6 ln a + 2)^6, 6 ln a + 2 ≤ a/2, 1 + 80a e^{2a} < e^{3a}, e^{a−1} ≥ 8a^6(a+1). (7)

(At a = 10^7 the first reads 10^{14} ≥ 7·(98.71…)^6 ≈ 6.5·10^{12}. Its left side has logarithmic derivative 2/a, and its right side has 36/(a(6 ln a+2)) < 2/a, so it persists for larger a. The others are immediate.)

Put x_0 = n and a_0 = ⌈ln n⌉, with n so large that a_0 ≥ C. We construct, for i = 1, 2, …, numbers x_i, h_i = n/x_i, integers ℓ_i, a_i = ⌈ln x_i⌉, and κ_i, such that

- (I1) 𝒫(ℓ_i,h_i,κ_i) holds;
- (I2) a_{i−1}^6 ≤ x_i ≤ 2a_{i−1}^6;
- (I3) n/(2x_{i−1}) ≤ ℓ_i ≤ 2n/x_{i−1};
- (I4) κ_i ≥ 1/10.

**Start, i = 1.** For n large there is an even integer h_1 ∈ [n/(2a_0^6), n/a_0^6]. Put x_1 = n/h_1, ℓ_1 = 2, κ_1 = 1/2 and use Lemma 3.1. (I3) reads 1/2 ≤ 2 ≤ 2.

**Step from i to i+1, performed if a := a_{i−1} ≥ C.** From (I2) and (7), a_i ≤ ln(2a^6) + 1 ≤ 6 ln a + 2 ≤ a/2. So the a's decrease, by a factor at least 2 each time. Apply Lemma 3.2 with ℓ=ℓ_i, h=h_i, κ=κ_i, and

- A = a, ε = 1/a;
- δ = 1 if i = 1, and δ = ⌈εℓ_i⌉ if i ≥ 2;
- K the largest integer with K(ℓ_i+δ)+δ ≤ h_i;
- m = ⌊V⌋ with V = x_i/(Λ a_i^6), where Λ = (1+ε)(a+1)/2 + 2. Note a/2 ≤ Λ ≤ a, as a ≥ 7.

*K ≥ A, and (i).* We have δ ≤ ℓ_i, so by (I3) ℓ_i + δ ≤ 4n/x_{i−1}. As x_{i−1} > e^{a−1} and x_i ≤ 2a^6, (7) gives x_{i−1}/x_i ≥ 4(a+1), hence h_i = n/x_i ≥ (a+1)(ℓ_i+δ), and K ≥ a follows since δ ≤ ℓ_i+δ. Condition (i) holds by the choice of K.
Put ℓ_{i+1} = ℓ' = K(ℓ_i+δ)+δ. By maximality of K, h_i ≥ ℓ_{i+1} > h_i − (ℓ_i+δ) ≥ h_i/2. So n/(2x_i) ≤ ℓ_{i+1} ≤ n/x_i, which gives (I3) for i+1.

*Condition (ii).* First, δℓ_i ≥ n²/(4a x_{i−1}²). For i = 1 this says 2 ≥ 1/(4a). For i ≥ 2 use δ ≥ ℓ_i/a and (I3). With κ_i ≥ 1/10, N ≤ n² and x_{i−1} ≤ e^a,

 1 + 2N/(δκ_iℓ_i) ≤ 1 + 80 a x_{i−1}² ≤ 1 + 80 a e^{2a} < e^{3a}.

So (ii) holds if ε²m/2 ≥ 3a, i.e. m ≥ 6a³. By (I2) and Λ ≤ a, V ≥ a^5/a_i^6, and by (7) a_i^6 ≤ (6 ln a+2)^6 ≤ a²/7. So V ≥ 7a³ and m ≥ 7a³ − 1 ≥ 6a³.

*New x.* h' = mΛh_i = n/x_{i+1} with x_{i+1} = x_i/(mΛ) = a_i^6 · V/⌊V⌋ ∈ [a_i^6, 2a_i^6]. This is (I2) for i+1.

*New κ.* If i = 1, then δ/ℓ_1 = 1/2 and κ_2 = (1/2)(1−2ε)/[(3/2)(1+ε)(1+6ε+ε²)] ≥ 0.3, as ε ≤ 10^{-7}. If i ≥ 2, then for n large εℓ_i ≥ n/(2a_{i−1}x_{i−1}) ≥ 1, because x_{i−1} ≤ 2a_{i−2}^6 ≤ 2a_0^6 and a_{i−1} ≤ a_0, so n ≥ 4a_0^7 suffices. So δ ≤ 2εℓ_i and

 κ_{i+1} ≥ κ_i(1−2ε)/[(1+ε)(1+2ε)(1+6ε+ε²)] ≥ κ_i(1−11ε).

(The denominator is D = 1+9ε+21ε²+15ε³+2ε⁴, and (1−11ε)D = 1−2ε−78ε²−216ε³−163ε⁴−22ε⁵ ≤ 1−2ε.)
Since the a's at least halve and all those used are ≥ C, the sum of the ε's used is at most 2/C. So κ_{i+1} ≥ 0.3(1 − 22/C) ≥ 1/10, which is (I4).

**Stop.** The a_i are positive integers that strictly decrease as long as steps are performed. So there is a first index I with a_{I−1} < C. As a_0 ≥ C, I ≥ 2. Then x_{I−1} ≤ e^C and x_I ≤ 2C^6, so ℓ_I ≥ n/(2e^C) and h_I ≥ n/(2C^6). Hence

  κ_I h_I ℓ_I ≥ n² / (40 C^6 e^C) =: c_0 n².

Also h_I = n/x_I ≤ n and, by the step just performed, ℓ_I ≤ h_{I−1} ≤ n. ("n large" was used only at the start, for a_0 ≥ C and the existence of h_1, and in the inequality n ≥ 4a_0^7; these are absolute conditions, uniform in i.) ∎

## 5. Proof of Theorem 1

Let n' be large and n = ⌊n'/44⌋ ≥ n_0. Let H be a bipartite permutation graph with N_0 vertices containing all n'-vertex bipartite permutation graphs. By Fact 1.1, H ≅ G(W) with |W| = N_0. Let W̃ be the concatenation of W and W⁻; its length is N = 2N_0.

If N > n², then N_0 > n²/2 and we are done. Otherwise apply Proposition 4.1 to the word W̃. This gives a walk u of length at most h ≤ n with values in [0,ℓ), ℓ ≤ n, satisfying (2) for W̃, where κhℓ ≥ c_0n².

The graph P(u) of Proposition 2.1 has at most n+1+42n ≤ 44n ≤ n' vertices. Add isolated vertices to get exactly n'; the result is still a bipartite permutation graph (add letters in far-away rows). It is an induced subgraph of H = G(W), hence so is P(u).
By Proposition 2.1, W or W⁻ contains u+s for some s, so W̃ contains u+s. Hence T(u,s,0) < ∞ in W̃, and by (2) with t = 0

  2N_0 = N ≥ μ([s,s+ℓ); 0, T(u,s,0)) ≥ κhℓ ≥ c_0 n².

So N_0 ≥ c_0n²/2 ≥ c n'² for all large n'. For the finitely many remaining n', N_0 ≥ n' ≥ 1, and we decrease c. ∎

---

## 6. Points to referee first

1. **Lemma 2.3 and the end of Proposition 2.1.** An embedding may use rows differently from the pattern. The claim is that the only freedom is a global reversal and at most one jump of the offset by 2. `check_steps.py` confirms the up step, the down step and
 Lemma 2.2 exactly with an SMT solver (all placements of the rows and times), and tests Proposition 2.1 on 160 alternative representations of patterns.
2. **Claim 2 of Lemma 3.2.** E[Z_i] ≥ B/2 holds for every position of the clock and every host, with no stationarity assumption. The script verifies the inequality in exact rational arithmetic on 4000 random services.
3. **The union bound in Lemma 3.2.** The bad events are attached to coarse pairs (q, t_{q,g}), not to all pairs (s,t); Claim 1 and monotonicity transfer the conclusion to all (s,t). Shift classes with fewer than X letters need no probability estimate. The script tests Claim 1 on random small hosts.
4. **Order of quantifiers.** The walk u is chosen after the host W. This is legitimate, because a universal host must contain P(u) for every u.

## 7. Verification script

    python check_steps.py      # needs z3-solver; about 15 seconds

Expected output (the script checks individual steps on small instances; it is not a substitute for the proof):

    up step negation: unsat offsets 0/2: ['sat', 'sat'] OK
    down step negation: unsat offsets 0/2: ['sat', 'sat'] OK
    block triple negation: unsat OK
    alternative representations: 160 nontrivial: 156 failures: 0 OK
    one-visit expectation failures: 0 OK
    clock comparison cases: 167 failures: 0 OK
    constants: OK
