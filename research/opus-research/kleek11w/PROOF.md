# Klee's K11, last part: the covering number wC and Klee's inequality h(O,C) ≤ wC

*AI-generated research draft; not peer reviewed.*

## 1. Source

V. Klee, *Unsolved Problems in Intuitive Geometry* (1960), K11, printed p. 30
([scan/retyped edition](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf)).

> "Suppose C is a smooth convex body in Eⁿ which has O as an interior point, and let B denote the boundary of C.
> For each y in B, let n_y denote the unit outward normal to B at [y]. For each nonzero x ∈ Eⁿ, let H_x denote the
> set of all y in B for which ⟨x,y⟩ > 0 and N_x the set of all y in B for which ⟨x,n_y⟩ > 0. Clearly B can be covered
> by n+1 sets of the form H_x, and by n+1 of the form N_x. Now let wC denote the smallest integer k such that B can be
> covered by k sets of the form H_x ∩ N_x. With the aid of a theorem of McMinn, it can be proved that h(O,C) ≤ wC when
> n = 3 (and it seems probable that this holds also for higher dimensions), so the relationship of the function w to the
> previous problems is evident. In particular, we note the following
> PROBLEM: For each n, determine the largest possible value of wC for n-dimensional smooth convex bodies having O as an
> interior point. Perform the same task for n-dimensional smooth convex bodies which are symmetric about O, and for
> those which have O as an equireciprocal point."

(The source prints "at p"; y is meant.) Same page: h(p,C) is "the smallest integer k for which there exist k convex
bodies D₁,…,D_k whose intersection is C, and such that for each D_i and each line L through p, the segment D_i ∩ L is
longer than the segment C ∩ L".

## 2. Verdict

* **The relation "h(O,C) ≤ wC", called provable for n = 3 and probable for n > 3: DISPROVED for every n ≥ 3** (Theorem 2).
* **The PROBLEM (largest value of wC): PARTIAL.** Solved for n = 2 (value 3 in all three classes). In general the largest
  value lies between n+1 and 2n−1 (Theorem 1), and it is at most 2n−2 for O-symmetric bodies with C² boundary, n ≥ 3
  (Theorem 3); so it is exactly 4 for symmetric C² bodies in E³.

**Theorem 1.** Every smooth convex body C ⊂ Eⁿ (n ≥ 2) with O in its interior has n+1 ≤ wC ≤ 2n−1.

**Theorem 2.** (a) For every n ≥ 3 there is a smooth C with wC = n+1 and h(O,C) ≥ n+2.
(b) For every n ≥ 4 there is a smooth C with h(O,C) ≥ 2^{n−1}+1 > 2n−1 ≥ wC. So h is not even bounded by a polynomial in w.

**Theorem 3.** If n ≥ 3, C = −C and the boundary of C is C², then n+1 ≤ wC ≤ 2n−2.

*Not claimed:* the largest value of wC for n ≥ 3 in the class of all smooth bodies or the equireciprocal class; Theorem 3
for merely smooth symmetric bodies; anything about Borsuk's problem.

## 3. Conventions

For any convex body K with O in its interior let G(K) be the set of pairs (y,m), y ∈ ∂K, m a unit outward normal of K
at y. G(K) is compact, and ⟨y,m⟩ > 0 on it (⟨y,m⟩ is the support function at m). A vector x *hits* (y,m) if ⟨x,y⟩ > 0
and ⟨x,m⟩ > 0; a finite set X hits G(K) if each pair is hit by some x ∈ X. Let w(K) be the least size of such an X.
For smooth K this is Klee's wK.

**Lemma 0.** If K_j → K (Hausdorff) and X hits G(K), then X hits G(K_j) for all large j.
*Proof.* Otherwise there are pairs (y_j,m_j) ∈ G(K_j) not hit by X; a subsequence converges to a pair of G(K) (limits of
boundary points and supporting half-spaces). Being hit is an open condition, so some x ∈ X hits (y_j,m_j) for large j. ∎

## 4. Proof of Theorem 1

*Lower bound.* The sets U_x = H_x ∩ N_x are open in B, and no U_x contains two points y, −λy with λ > 0. Carry them to the
sphere by y ↦ y/|y|: if k of them cover B, the sphere S^{n−1} is covered by k open sets, none containing an antipodal
pair. By the Lusternik–Schnirelmann–Borsuk theorem k ≥ n+1.

*Upper bound* (valid for every convex body K with O inside, smooth or not). Let y₀ be a point of K farthest from O,
R = |y₀|, and choose an orthonormal basis e₁ = y₀/R, e₂,…,e_n. For δ > 0 let

X_δ = {−e₁} ∪ {s e_i + δe₁ : 2 ≤ i ≤ n, s = ±1},  |X_δ| = 2n−1.

Take (y,m) ∈ G(K), with coordinates y_i, m_i. Three cases.

1. *y₁ > 0 and m₁ > 0.* As y₀ ∈ K, ⟨m,y⟩ ≥ ⟨m,y₀⟩ = R m₁, so Σ_{i≥2} y_i m_i ≥ m₁(R − y₁) ≥ 0. Hence y_i m_i ≥ 0 for some
 i ≥ 2, and there is s = ±1 with s y_i ≥ 0 and s m_i ≥ 0. Then s e_i + δe₁ hits (y,m), **for every δ > 0**.
2. *y₁ < 0 and m₁ < 0.* −e₁ hits (y,m).
3. *y₁ m₁ ≤ 0.* Then Σ_{i≥2} y_i m_i = ⟨y,m⟩ − y₁m₁ > 0, so y_i m_i > 0 for some i ≥ 2 and one of ±e_i hits (y,m).

So X₀ = {−e₁, ±e_i (i≥2)} hits every pair of the set G' = {(y,m) ∈ G(K): y₁ ≤ 0 or m₁ ≤ 0}, which is compact. By
compactness max_{x∈X₀} min(⟨x,y⟩,⟨x,m⟩) ≥ c > 0 on G', hence X_δ hits G' if δ·max(R,1) < c. With case 1, X_δ hits G(K). ∎

**Corollary (n = 2).** wC = 3 for every smooth plane C; this answers the PROBLEM for n = 2 in all three classes.
(They are nonempty: a disc centred at O lies in each.)

## 5. Proof of Theorem 2

**Lemma 1 (lower bound for h).** Let Q be a convex body with O in its interior that has (n−1)-dimensional faces F₁,…,F_k
such that for all i ≠ j there are z ∈ relint F_i and λ > 0 with −λz ∈ relint F_j. Then h(O,Q) ≥ k.
*Proof.* Let D₁,…,D_r be as in the definition of h(O,Q). A point of ∂Q lies in ∂D_l for some l (a point interior to all
D_l is interior to their intersection). So for each i the relatively open set relint F_i is covered by finitely many sets
∂D_l; choose l = l(i) and y ∈ relint F_i ∩ ∂D_l. A supporting hyperplane of D_l at y supports Q ⊂ D_l there and contains y,
a relative interior point of F_i, so it contains F_i and is the hyperplane of F_i. Hence F_i ⊂ ∂D_l. If l(i) = l(j) = l with
i ≠ j, take z, −λz as in the hypothesis: both lie in ∂D_l, and O is interior to D_l, so the line L through them satisfies
D_l ∩ L = [z,−λz] = Q ∩ L, contrary to "longer". So l is injective and r ≥ k. ∎

**Lemma 2 (smoothing).** Let Q be a polytope satisfying the hypothesis of Lemma 1 with all its facets F₁,…,F_k. For ρ > 0 let
Q_ρ = {q : q + ρB ⊂ Q} (B the unit ball) and C_ρ = Q_ρ + ρB. For small ρ, C_ρ is a smooth convex body with O in its
interior, h(O,C_ρ) ≥ k and w(C_ρ) ≤ w(Q).
*Proof.* C_ρ is smooth, since each boundary point lies on a ball of radius ρ contained in C_ρ. If Q = {⟨m_i,z⟩ ≤ c_i}, then
Q_ρ = {⟨m_i,z⟩ ≤ c_i − ρ}, which tends to Q as ρ → 0. C_ρ ⊂ Q, and C_ρ meets the hyperplane of F_i in
F_i^ρ = (face of Q_ρ with normal m_i) + ρm_i, which tends to F_i; so each given point of relint F_i lies in relint F_i^ρ for
small ρ (they are convex sets in the same hyperplane). There are finitely many pairs (i,j), so for small ρ the hypothesis of
Lemma 1 holds for C_ρ and F₁^ρ,…,F_k^ρ. The last claim is Lemma 0. ∎

**Lemma 3 (simplex).** Let Δ ⊂ E^d (d ≥ 2) be a regular simplex with centroid O and vertices p₀,…,p_d. Then
X' = {−p₀,…,−p_d} hits G(Δ).
*Proof.* Scale so that ⟨p_i,p_j⟩ = δ_ij − 1/(d+1). A point of ∂Δ is y = Σβ_jp_j, β_j ≥ 0, Σβ_j = 1, some β_j = 0; its normals
are the positive multiples of m = −Σγ_ip_i with γ_i ≥ 0, Σγ_i = 1, and γ_i = 0 unless β_i = 0. As Σp_i = 0,
⟨−p_k,y⟩ = 1/(d+1) − β_k and ⟨−p_k,m⟩ = γ_k − 1/(d+1). At most d of the γ_i are nonzero, so some γ_k ≥ 1/d > 1/(d+1), and
then β_k = 0. Both products are positive. ∎

**Lemma 4 (prism).** For a convex body K ⊂ E^d with O in its interior, w(K×[−1,1]) ≤ w(K) + 1.
*Proof.* Let X' hit G(K), |X'| = w(K). By compactness there is c > 0 such that for each (y',m') ∈ G(K) some x ∈ X' has
⟨x,y'⟩ ≥ c and ⟨x,m'⟩ ≥ c. Put X = {(x,−σ) : x ∈ X'} ∪ {(0,1)} with 0 < σ < c. A boundary point of the prism with a (not
nec. unit) normal has the form (y,t), (m,s), where either m = 0, or m ≠ 0, y ∈ ∂K and m is an outward normal of K at y; and
s > 0 only if t = 1, s < 0 only if t = −1.
If s > 0, then t = 1 and (0,1) hits. If s ≤ 0 and m ≠ 0, choose x ∈ X' for (y,m/|m|): ⟨x,y⟩ − σt ≥ c − σ > 0 and
⟨x,m⟩ − σs ≥ c|m| > 0. If m = 0 and s < 0, then t = −1, y ∈ K; there is x ∈ X' with ⟨x,y⟩ ≥ 0 (if y ≠ 0, take x hitting a
pair at the boundary point on the ray through y), so ⟨x,y⟩ + σ > 0 and −σs > 0. ∎

*Proof of (a).* Let d = n−1 ≥ 2 and Q = Δ×[−1,1] ⊂ Eⁿ, with Δ as in Lemma 3. By Lemmas 3 and 4, w(Q) ≤ d+2 = n+1. Q has
d+1+2 = n+2 facets: the sides F_i×[−1,1], where F_i ⊂ Δ is the facet opposite p_i, the top and the bottom. They satisfy the
hypothesis of Lemma 1:
* sides i ≠ j: let z = Σβ_kp_k with β_i = 0 and all other β_k > 0, β_j > 1/(d+1). In terms of deviations β_k − 1/(d+1) (these sum
 to 0), −λz has deviations −λ(β_k − 1/(d+1)). Take β_j close to 1 and the others (k ≠ i,j) equal and small, and choose λ > 0 with
 λ(β_j − 1/(d+1)) = 1/(d+1): then the j-th barycentric coordinate of −λz is 0 and the others are 1/(d+1) + λ(1/(d+1) − β_k) > 0.
 So z ∈ relint F_i, −λz ∈ relint F_j; use the points (z,0), (−λz,0);
* side i and top (bottom likewise): let q_i = −p_i/d be the centroid of F_i. Then −q_i ∈ int Δ (its deviation at p_i is 1/d of that of p_i, d ≥ 2),
 so −q_i/s ∈ int Δ for some s < 1 close to 1. Use (q_i,−s) ∈ relint(F_i×[−1,1]) and −(1/s)(q_i,−s) = (−q_i/s, 1) ∈ relint of the top;
* top and bottom: (0,1) and (0,−1).

Lemma 2 with k = n+2 gives a smooth C with h(O,C) ≥ n+2 and wC ≤ n+1; by Theorem 1, wC = n+1. ∎

For n = 3 this is a slightly rounded triangular prism, with wC = 4 and h(O,C) ≥ 5.

*Proof of (b).* A finite set {p₁,…,p_k} ⊂ Eⁿ is acute if all angles determined by three of its points are < 90°. Gerencsér and
Harangi ([Acute sets of exponentially optimal size](https://arxiv.org/abs/1709.03411), Discrete Comput. Geom. 2018) construct
acute sets of 2^{n−1}+1 points in Eⁿ for every n. Take such a set, k = 2^{n−1}+1 (n ≥ 4). For i ≠ j put z = p_i − p_j. For
l ≠ i, ⟨z,p_i⟩ > ⟨z,p_l⟩ (for l ≠ j because the angle at p_i in p_jp_ip_l is acute; trivially for l = j), and similarly
⟨z,p_j⟩ < ⟨z,p_l⟩ for l ≠ j. So every p_i is a vertex of P = conv{p_l}, and P is n-dimensional, since an acute set in E^{n−1} has at most
2^{n−1} points (Danzer–Grünbaum). Translate so that O ∈ int P. Let Q = P°, a
polytope with O inside whose facets are F_i = {u ∈ Q : ⟨u,p_i⟩ = 1}, i = 1,…,k. With z = p_i − p_j, ⟨z,p_i⟩ is the strict maximum of
z over the points p_l and is positive (O ∈ int P), so z/⟨z,p_i⟩ ∈ relint F_i; likewise −z is maximal exactly at p_j, so a
positive multiple of −z lies in relint F_j. By Lemma 2 there is a smooth C with h(O,C) ≥ 2^{n−1}+1, and wC ≤ 2n−1 by Theorem 1.
For n ≥ 4, 2^{n−1}+1 > 2n−1. ∎

*Remark.* For the body in (a) Klee's identity h(O,C) = f(C°) says the same as: a rotund body close to the bipyramid over a simplex
has n+2 pairwise antipodal points. The proof above does not use the identity. We do not know which argument Klee had in mind for n = 3;
the literal statement is refuted. In the plane h(O,C) = 3 = wC for smooth C by the facts Klee quotes.

## 6. Proof of Theorem 3

Let R = max_{C}|y| = |y₀|, e₁ = y₀/R. As ±y₀ ∈ C, ⟨m,y⟩ ≥ R|m₁| for (y,m) ∈ G(C). If y₁m₁ > 0 and y ≠ ±y₀ then
Σ_{i≥2}y_im_i ≥ |m₁|(R − |y₁|) > 0; if y₁m₁ ≤ 0 the sum is ⟨y,m⟩ − y₁m₁ > 0. So for *any* orthonormal basis e₂,…,e_n of e₁^⊥ the set
{±e_i : i ≥ 2} hits every pair except (y₀,e₁) and (−y₀,−e₁).

Near y₀ write the boundary as y = (R − φ(p), p), p ∈ E^{n−1} small, with normal direction (1, g(p)), g = ∇φ. φ is C², φ(0) = 0, g(0) = 0,
and R − φ(p) ≤ (R² − |p|²)^{1/2} gives φ(p) ≥ |p|²/2R; so g(p) = Sp + o(|p|) with S symmetric, all eigenvalues λ_i ≥ 1/R. Choose e₂,…,e_n
to be eigenvectors of S: g_i(p) = λ_ip_i + o(|p|). For δ > 0 let

X_δ = {±e₂ + δe₁} ∪ {±e_i − δe₁ : 3 ≤ i ≤ n},  |X_δ| = 2n−2.

*Claim.* There is a neighbourhood N of y₀ in the boundary, independent of δ, such that X_δ hits all pairs with y ∈ N ∪ (−N) for all small δ.

Fix η ∈ (0,1) small (depending only on n, R; see below), and let N be given by |p| ≤ r, where r is so small that R/2 ≤ R − φ ≤ R and
|g_i(p) − λ_ip_i| ≤ (η/R)|p| for all i. Consequences for |p| ≤ r:
 (i) if p_ig_i ≤ 0, then |p_i| ≤ η|p| [since (1/R)|p_i| ≤ λ_i|p_i| ≤ |g_i − λ_ip_i|];
 (ii) if |p_i| ≥ |p|/(2√n) and η ≤ 1/(4√n), then g_i has the sign of p_i and |g_i| ≥ |p_i|/(2R).
For a pair with y ∈ N, a vector s e_i + δe₁ hits it iff s p_i + δ(R − φ) > 0 and s g_i + δ > 0. If p_ig_i ≥ 0 a suitable s does this. If p_ig_i < 0 and
|p_i| < δR/2, take s = sign g_i. So: (iii) if neither of ±e_i + δe₁ hits, then p_ig_i < 0 and |p_i| ≥ δR/2. And (iv) if
p_i, g_i have the same sign and |p_i| > δR, |g_i| > δ, then one of ±e_i − δe₁ hits.

*Pairs at y ∈ N.* If ±e₂ + δe₁ do not hit, then by (iii),(i) δR/2 ≤ |p₂| ≤ η|p|. Some i ≥ 3 has |p_i| ≥ |p|/(2√n) (because p₂² ≤ η²|p|²; here n ≥ 3 is
used). Then |p_i| ≥ δR/(4η√n) and, by (ii), |g_i| ≥ δ/(8η√n) with the sign of p_i. If η < 1/(8√n), (iv) applies and one of ±e_i − δe₁ hits.

*Pairs at −y, y ∈ N.* By symmetry the pair is (−y,−m), and X_δ hits it iff −X_δ = {±e₂ − δe₁} ∪ {±e_i + δe₁ : i ≥ 3} hits (y,m). If no ±e_i + δe₁ (i ≥ 3)
hits, then |p_i| ≤ η|p| for all i ≥ 3, and |p| ≥ δR/(2η). So |p₂| ≥ |p|/(2√n), and as before ±e₂ − δe₁ contains a vector that hits. This proves the claim.

Outside N ∪ (−N) the pairs form a compact set, hit by {±e_i : i ≥ 2}, hence by X_δ for all small δ. ∎

## 7. Checks

`verify.py` (numpy, scipy; about a minute) tests, in exact rational arithmetic for n = 3,…,8, that the n+1 vectors of Lemmas 3–4 hit randomly chosen
pairs of the simplex prism (including vertices and edges), and that its n+2 facets are pairwise opposite in the sense of Lemma 1; and in floating
point that the 2n−1 vectors of Theorem 1 hit sampled pairs of random polytopes, n = 2,…,5. Expected output: two lines starting "A ok" and "B ok".

## 8. What remains open, and what was searched

For n ≥ 3 the largest value of wC lies in [n+1, 2n−1]. In exploratory floating-point searches (several dozen random
polytopes in E³, one in E⁴, and some twenty randomly stretched parallelotopes in dimensions 3, 4, 5 and 8, all on sampled pairs) n+1 vectors always sufficed; this is no proof. A sufficient condition for wC = n+1: there is a simplex P with O inside such that on
every ray from O the outward normals of P and of C make an acute angle.

Searched (25 December 2026): general web search for the formulation, for K11 with "2026", and restricted to hexagonmath.org; one OpenAlex query. Nothing on the function w or on the
inequality was found. Not read: Grünbaum's survey "Borsuk's problem and related questions" (1963). Grünbaum's comments on K11 in the
2010 edition do not mention w. Priority is provisional.

## Remarks added after the review

An independent AI referee tried to break each step and found **all three claims correct**
([report](../kleek11w-review/REPORT.md)). Not human peer review. The edits below have not been carried out in the
text above.

1. **Is Klee's statement refuted? Yes, as printed.** The quotations above match the accessible edition word for
   word, but that edition is a 2010 retyping of Grünbaum's faded mimeograph, not a scan; the original was not
   found. Say so. "Smooth" is defined there as a unique supporting hyperplane at each boundary point; rotundity is
   separate and not assumed. Six other readings were tested: each leaves the counterexample standing, makes the
   inequality trivially true in all dimensions (contradicting Klee's wording), or does not fit the text. Klee's
   argument for n = 3 is not recorded, so where it fails cannot be said.
2. **Scope to add.** The inequality is true for rotund smooth C, for O-symmetric smooth C, and in E³ when O is
   equireciprocal. By Kahn–Kalai with Theorem 1 it is false in large dimensions even for equireciprocal O.
3. **What the problem still leaves open.** Only n = 2 is answered. For O-symmetric smooth bodies in E³ the maximum
   is still 4 or 5; any summary must keep "C²", an extra hypothesis not in Klee.
4. **Checks by the referee.** All proofs by hand, including the flagged case 1 and the order η, N, δ in
   Theorem 3. A face-by-face linear-programming test of the prism (not sampling) for n = 3, 4; the smooth body at
   rounding radius 0.1 has wC = 4 and h ≥ 5. Nine integer points in E⁴ verified exactly to be acute, so
   h ≥ 9 > 7 does not depend on the citation. Theorems 1 and 3 in floating point on 20 and 6 smooth bodies.
5. **To cite.** B. Grünbaum, "Strictly antipodal sets" (1963), has five such points in E³; by polarity h ≥ 5 was
   within reach then; the comparison with w is what is new.
6. **Optional edits.** Use w(C_ρ) ≤ w(Q_ρ) for every ρ instead of a limit; weaken C² to second-order
   differentiability at one farthest point.
7. **Not reached:** Grünbaum's 1963 survey on Borsuk's problem (the likeliest place for an old remark) and
   Boltyanski–Martini–Soltan; novelty is provisional. Chambers's Zenodo deposit has only K22 from Klee's notes.
