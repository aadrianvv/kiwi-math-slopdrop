# Ryabogin–Yaskin–Zvavitch, Questions 19 and 20 in every dimension n ≥ 3, n ≠ 4

**AI-generated research draft, 25 December 2026. Not peer reviewed.**

**Verdict. DISPROVED for every n ≥ 3 except n = 4, and every t > 0 — conditionally on Theorem 1 of [ryz19](../ryz19/PROOF.md)**
(a small-divisor theorem in this repository, checked by two AI referees, not by a human). What is new here is only the
arithmetic input. It removes the restriction n ≡ 0 (mod 3) or n ≡ 5, 8 (mod 9) of ryz19. **Open here: n = 2 and n = 4.**

**Source.** [RYZ survey, p. 9](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=9): "*Question 19. Let K be convex
body in Rⁿ containing the Euclidean ball of radius t > 0 in its interior. Suppose that A_{K,ξ}(t) = A_{K,ξ}(−t) for every
ξ ∈ S^{n−1}. Is K origin symmetric?*" Question 20 is the equivalent form with slabs (equivalence: ryz19, "Q19 ⇔ Q20").

Notation: λ = (n−2)/2, Z_l(x) = C_l^λ(x)/C_l^λ(1) (degree l, parity of l). Quoted result:

> **Theorem 1 of ryz19.** Let n ≥ 3, L ≥ 3 odd, h = cos a, a ∈ (0, π/2), with (R1) Z_L(h) = 0; (R2) Z_l(h) ≠ 0 for all l ≠ L;
> (R3) a/π irrational. Then for small ε > 0 there is a convex body of revolution K_ε ⊂ Rⁿ, real-analytic with positive
> curvature, containing hBⁿ in its interior, with A_{K_ε,ξ}(h) = A_{K_ε,ξ}(−h) for all ξ, and not centrally symmetric about any point.

> **Theorem A.** Let n ≥ 3, n ≠ 4. There is an odd prime p such that **every** positive zero h of Z_p satisfies (R1)–(R3) with L = p.
> One can take: any odd prime p dividing n; if n = 2^k with k ≥ 3, k ≠ 4, any prime p ≥ 5 dividing n+2; if n = 16, p = 11.
>
> **Corollary B.** For every n ≥ 3, n ≠ 4, and every t > 0, Questions 19 and 20 have a negative answer. (Scale K_ε by t/h.)
> The pair K_ε, −K_ε also answers negatively, in these dimensions, the question whether A_{K,ξ}(t) = A_{L,ξ}(t) for all ξ forces K = L.

Theorem A does not depend on ryz19.

## 1. Set-up

Let p be an odd prime, M = (p−1)/2, ρ_r = r(2r+n), σ_r = r(2r+n−2) (integers). r ↦ ρ_r is injective on r ≥ 0, and

(1.1) ρ_r − ρ_j = (r−j)(2r+2j+n).

Since C_l^λ is a multiple of ₂F₁(−j, j+λ; ½; x²) for l = 2j and of x·₂F₁(−j, j+λ+1; 3/2; x²) for l = 2j+1, we have, up to a non-zero
constant, with z = x² (use 2(r−j)(r+j+n/2) = ρ_r − ρ_j, i!(2i+1)!! = (2i+1)!/2^i, and similarly for l even)

(1.2) Z_{2j+1}(x) = x·S(ρ_j), S(T) = Σ_{i=0}^{N} c_i Π_{0≤r<i}(ρ_r − T), c_i = (2z)^i/(2i+1)!, for any N ≥ j;
(1.3) Z_{2j}(x) = Σ_{i=0}^{j} ((2z)^i/(2i)!) Π_{0≤r<i}(σ_r − σ_j).

(For N ≥ j the terms i > j vanish at T = ρ_j.) Consider three conditions on (n, p). Put Φ(T) = Π_{r=0}^{M−1}(ρ_r − T).

* **(A)** Φ(ρ_M) ≢ 0 (mod p). By (1.1), as r−M is prime to p and 2M = p−1, this says: n−1+2r ≢ 0 (mod p) for 0 ≤ r < M.
* **(B)** Φ(ρ_j) ≢ Φ(ρ_M) (mod p) for every integer j ≥ 0 with ρ_j ≢ ρ_M (mod p).
* **(C)** Σ_{r=0}^{M−1} (ρ_r − ρ_M)^{−1} ≢ 0 (mod p), and at least two integers r with 0 ≤ r < (p²−1)/2 satisfy ρ_r ≡ ρ_M (mod p).

For p ≥ 5 the second half of (C) is automatic: (p²−1)/2 ≥ 2p, so r = M and r = M+p qualify.

**Proposition 2.** Let n ≥ 3 and let p satisfy (A), (B), (C). Then every positive zero h of Z_p satisfies (R1)–(R3) with L = p.

*Proof.* Let z = h² ≠ 0. It is algebraic. Embed Q(h) in an algebraic closure of Q_p; let v be the valuation with v(p) = 1, O the valuation
ring, 𝔪 its maximal ideal. s_p(m) is the sum of the base-p digits of m; Legendre's formula is v(m!) = (m − s_p(m))/(p−1).

*Step 1: v(z) = 1/M = 2/(p−1).* z is a zero of the polynomial Σ_{i=0}^{M} z^i·2^iΠ_{r<i}(ρ_r−ρ_M)/(2i+1)!. The coefficient of z⁰ is 1. For
0 < i < M we have 2i+1 < p, so the coefficient has valuation ≥ 0. For i = M the valuation is −v(p!) = −1, by (A). So the Newton polygon is
the segment from (0,0) to (M,−1), and all M zeros have valuation 1/M. In particular this polynomial, call it F_n, is irreducible over Q_p,
hence over Q (each zero has ramification index ≥ M).

*Step 2: even l = 2j.* In (1.3) the term i ≥ 1 has valuation at least 2i/(p−1) − v((2i)!) = s_p(2i)/(p−1) > 0, and the term i = 0 is 1. So the
sum is ≡ 1 (mod 𝔪) and Z_{2j}(h) ≠ 0.

*Step 3: odd l.* Similarly v(c_i) = 2i/(p−1) − v((2i+1)!) = (s_p(2i+1) − 1)/(p−1) ≥ 0, with equality iff 2i+1 is a power of p. Fix j ≥ 0 and
N ≥ max(j, (p²−1)/2). Then S ∈ O[T], and modulo 𝔪

(1.4) S̄(T) = 1 + c̄_M Φ(T) + Σ_{k≥2} c̄_{(p^k−1)/2} Φ_k(T), Φ_k(T) = Π_{r<(p^k−1)/2}(ρ_r − T), a finite sum over k with (p^k−1)/2 ≤ N.

For k ≥ 2, Φ_k(T) is divisible mod p by Φ_2(T), which contains each factor ρ_r − T with 0 ≤ r < p, and by (C) at least two factors that are ≡ ρ_M − T. So:
Φ_k(ρ_i) ≡ 0 for every i ≥ 0, and Φ_k′(ρ_M) ≡ 0. [(p²−1)/2 ≥ p for p ≥ 3.] As S(ρ_M) = 0 (h is a zero of Z_p), (1.4) gives c̄_MΦ(ρ_M) = −1. Hence:

 (a) if ρ_j ≢ ρ_M (mod p), then S̄(ρ_j) = 1 − Φ(ρ_j)/Φ(ρ_M) ≠ 0 by (B); so S(ρ_j) ≠ 0.
 (b) if ρ_j ≡ ρ_M (mod p) and j ≠ M: write S(T) = (T − ρ_M)q(T). T − ρ_M is monic with integer ρ_M, so q ∈ O[T], and
 q(ρ_j) ≡ q(ρ_M) = S′(ρ_M) ≡ c̄_MΦ′(ρ_M) = −Φ′(ρ_M)/Φ(ρ_M) = Σ_{r<M}(ρ_r − ρ_M)^{−1} ≢ 0 (mod 𝔪) by (C).
 So q(ρ_j) ≠ 0, and S(ρ_j) = (ρ_j − ρ_M)q(ρ_j) ≠ 0 because ρ_j ≠ ρ_M.

By (1.2) and h ≠ 0, Z_{2j+1}(h) ≠ 0 for all j ≠ M. With Step 2 this is (R2).

*Step 4: (R3).* Suppose a ∈ πQ. Then ω = −e^{2ia} is a root of unity and 4h² = 2 + 2cos 2a = (1−ω)(1−ω^{−1}). As 1−ω^{−1} = −ω^{−1}(1−ω),
v(1−ω) = ½v(4z) = 1/(p−1). For a root of unity ω ≠ 1, v(1−ω) = 0 unless its order is a power p^m, m ≥ 1, and then it is 1/(p^{m−1}(p−1)). So ω has
order p. Then e^{2ipa} = (−1)^pω^p = −1, so cos(pa) = 0: h is also a zero of the Chebyshev polynomial cos(p·arccos x), which is the case
n = 2 of (1.2). So z is a common zero of F_n and F_2 (F_2 is given by the same formula with n = 2). Both have degree M in z [for n = 2 the leading coefficient of the
Chebyshev polynomial is not 0] and constant term 1, and F_n is irreducible over Q; hence F_n = F_2. But the coefficient of z in F_n is
2(ρ_0−ρ_M)/6 = −M(2M+n)/3, which depends on n. As n ≠ 2, this is a contradiction. ∎

## 2. Choice of the prime

**Lemma 3.** If p | n, then (A), (B), (C) hold.

*Proof.* Modulo p, ρ_r ≡ 2r², so ρ_r ≡ ρ_j iff r ≡ ±j. (A): n−1+2r ≡ 2r−1 takes the values −1, 1, 3, …, p−4. None is ≡ 0.
(B): the residues 0, ±1, …, ±(M−1), ±M are all residues. If ρ_j ≢ ρ_M, then j ≡ ±r with 0 ≤ r < M, so Φ(ρ_j) ≡ 0 ≢ Φ(ρ_M).
(C): r = M and r = M+1 ≡ −M satisfy ρ_r ≡ ρ_M, and both are < (p²−1)/2 (for p = 3 they are 1, 2 < 4). Since M ≡ −½, ρ_M ≡ ½, and
Σ_{r<M}(2r²−½)^{−1} = Σ_{r<M}2/((2r−1)(2r+1)) = Σ_{r<M}[1/(2r−1) − 1/(2r+1)] = −1 − 1/(2M−1) = −1 − 1/(p−2) ≡ −½ ≢ 0. ∎

**Lemma 4.** If p ≥ 5, p ≠ 7 and p | n+2, then (A), (B), (C) hold.

*Proof.* Modulo p, ρ_r ≡ 2r(r−1), so ρ_r ≡ ρ_j iff j ≡ r or j ≡ 1−r, and ρ_r − ρ_j ≡ 2(r−j)(r+j−1). (A): n−1+2r ≡ 2r−3 takes the values
−3, −1, 1, …, p−6; none is ≡ 0 since p ≥ 5. (B): the residues 0,…,M−1 and 1−r (0 ≤ r < M), that is 1, 0, −1, …, −(M−2) ≡ M+3, leave only M, M+1, M+2.
For j in the first set Φ(ρ_j) ≡ 0 ≢ Φ(ρ_M). M+2 ≡ 1−M gives ρ_j ≡ ρ_M. There remains j ≡ M+1. Here
 Φ(ρ_M) ≡ 2^M Π_{r<M}(r−M)(r+M−1) = (−2)^M M!·(2M−2)!/(M−2)!, Φ(ρ_{M+1}) ≡ 2^MΠ_{r<M}(r−M−1)(r+M) = (−2)^M (M+1)!·(2M−1)!/(M−1)!,
with quotient (M+1)(2M−1)/(M−1) ≡ (½)(−2)/(−3/2) = 2/3 ≢ 1 (recall M ≡ −½). So (B) holds.
(C): as 2M−1 ≡ −2 and 1/((r−M)(r+M−1)) = (2M−1)^{−1}[1/(r−M) − 1/(r+M−1)], with H_m = 1+½+…+1/m,
 Σ_{r<M}(ρ_r−ρ_M)^{−1} ≡ ½·(−½)·[−H_M − (H_{2M−2} − H_{M−2})] = ¼[H_M − H_{M−2} + H_{p−3}].
Now H_M − H_{M−2} = 1/M + 1/(M−1) ≡ −2 − 2/3, and H_{p−3} = H_{p−1} − 1/(p−1) − 1/(p−2) ≡ 0 + 1 + ½. The sum is ¼(−8/3+3/2) = −7/24 ≢ 0, as p ≠ 7. ∎

**Lemma 5.** For n = 16, p = 11 satisfies (A), (B), (C).

*Proof.* M = 5, ρ_r ≡ 2r(r−3) (mod 11): ρ_0,…,ρ_10 ≡ 0, 7, 7, 0, 8, 9, 3, 1, 3, 9, 8. (A): n−1+2r ≡ 4, 6, 8, 10, 1. Φ(T) ≡ T²(7−T)²(8−T).
(B): Φ(9) ≡ 6; Φ(0) = Φ(7) = Φ(8) = 0, Φ(3) ≡ 5, Φ(1) ≡ 10, all ≢ 6. (C): 1/(0−9)+1/(7−9)+1/(7−9)+1/(0−9)+1/(8−9) ≡ 6+5+5+6−1 = 21 ≡ 10 ≢ 0. ∎

*Proof of Theorem A.* If n has an odd prime factor p, use Lemma 3 and Proposition 2. Otherwise n = 2^k, k ≥ 3 (n ≠ 4). For k = 4 use Lemma 5. For k ≠ 4,
n+2 = 2(2^{k−1}+1). If 2^{k−1}+1 = 3^b, then b ≥ 2, as k ≥ 3; b odd gives 3^b − 1 ≡ 2 (mod 8), impossible for 2^{k−1} ≥ 4; b even makes
3^{b/2}−1 and 3^{b/2}+1 powers of 2 with difference 2, so b = 2 and k = 4, excluded. So the odd number 2^{k−1}+1 has a prime factor p ≥ 5. p ≠ 7, because
2^m mod 7 ∈ {1, 2, 4} is never −1. Lemma 4 and Proposition 2 apply. ∎

**Remark (n = 2, 4).** The method must fail there: for n = 2, Z_l(cos a) = cos(la), and for n = 4, Z_l(cos a) = sin((l+1)a)/((l+1)sin a), so (R1) makes a/π rational and
infinitely many degrees vanish. In the criterion, for n = 4 condition (A) fails for every p ≥ 5 (r = M−1), and p = 3 fails too; for n = 2, (C) fails.

## 3. What is claimed and what is not

* Corollary B rests on Theorem 1 of ryz19, a Newton iteration with small divisors in the class of bodies of revolution. Its caveats apply unchanged (no explicit
 ε; needs an expert's reading). It is used with L = p > 3, whereas the numerical experiments of the ryz19 reviews concern L = 3. In that text L is a general odd
 number ≥ 3 throughout Sections 1–7; L = 3 enters only in its Theorem 2, which Theorem A replaces.
* Nothing is proved for n = 2 and n = 4.
* The ratio of t to the size of the body is close to a zero of Z_p; no other ratios are claimed.

## 4. Checks

`check_primes.py` (python-flint, exact arithmetic; output in `check_primes.txt`, about a minute):
(1) conditions (A)–(C) for the chosen p for n < 3000 (p < 200) and n = 2^k, 3 ≤ k < 40 (p < 3000);
(2) for 3 ≤ n ≤ 33, n ≠ 4, and n = 64, 128: F_n is irreducible of degree (p−1)/2 over Q and has no common factor with the polynomial of Z_l for any l ≤ 160, l ≠ p;
(3) controls: it finds the common zeros that must exist for n = 2 and n = 4 (p = 3), and the known accident n = 13, p = 3, l = 9 (here p does not divide n and (A) fails).

## 5. Literature and credits

* The questions: D. Ryabogin, V. Yaskin, A. Zvavitch. Theorem 1, and the case p = 3: ryz19 and the sources credited there.
* For n = 3 stronger arithmetic is known: Legendre polynomials of different degrees have no common non-zero root (Z. Deng, [arXiv:2609.22330](https://arxiv.org/abs/2609.22330), a
 2-adic proof; see also [arXiv:2611.35364](https://arxiv.org/abs/2611.35364) on Jacobi polynomials and spherical harmonics vanishing on a cone; abstracts read only).
 Eisenstein/Newton-polygon arguments at a prime p for degree p are classical for Legendre polynomials. No novelty is claimed for that technique. A statement like Theorem A for all
 n was not found, but the search was short.
* Search on 25 December 2026 (web): no answer to Question 19 or 20 was found. See the ryz19 file for the earlier search and for one deleted Zenodo record that could not be read.

## Remarks added after the review

An independent AI referee rederived Proposition 2, Lemmas 3, 4, 5 and the choice of p in full and found **no error
and no repair needed** ([report](../ryz19-dims-review/REPORT.md)). This is not human peer review. The additions
below have not been carried out in the text above.

1. **Theorem 1 of ryz19 with L > 3.** The referee tabulated every use of L, h and n there: the proof is uniform in L;
   no step or constant is specific to L = 3, which enters only through ryz19's Theorem 2, replaced here by
   Theorem A. The hypotheses used are exactly (R1)–(R3), "2i, 2j > 2L", L odd, L ≥ 3. The referee did not rederive
   Lemma 8's hand calculation or the strip bookkeeping of (St) and relies there on the earlier referees. Corollary B
   is therefore only as certain as that theorem: three AI readers, no human.
2. **The suspect points hold.** z = h² has valuation 2/(p−1) (integral, not a unit); c_i has valuation
   (s_p(2i+1) − 1)/(p−1) ≥ 0, so S is p-integral before reduction; the double zero of Φ_k is exactly what the second
   half of (C) gives, with no information mod p² needed. In Lemma 4 the values 2/3 and −7/24 are correct, and p = 7
   is excluded only because 7 divides that sum (and 7 never divides 2^m + 1). All l and all positive zeros are covered
   by proof, not computation; irreducibility comes from the one-segment Newton polygon.
3. **Credit to add.** arXiv:2611.35364 proves (Theorem 1.4) that Gegenbauer polynomials with λ = r + ½ are
   irreducible in large degree, i.e. for every odd dimension; with its Corollary 1.7 this gives a suitable large L
   for every odd n (the referee's deduction; that paper's proof was not checked). What Theorem A adds: all even
   n ≥ 6, an explicit small L, and a short self-contained proof. arXiv:2611.09312 (Kadets–Mangoubi) should be cited.
4. **To state in the text:** why (C) fails for n = 2 (for n = 4, (A) fails for every p), and that the admissible
   size ε of the perturbation depends on L.
5. **Computations by the referee.** Exact: 53 further pairs (n, p), including n = 512 (p = 257) and n = 4096
   (p = 683), with l up to 3000 (1500 for p ≥ 60): no common zero, no rational angle. Lemmas 3 and 4 confirmed by
   brute force for all odd primes p < 700. Floating point, evidence only: truncated Newton residuals fall to
   10⁻¹⁵–10⁻¹⁷ for n = 7, 8, 10 at small ε, but the iteration fails for n = 32, L = 17 at ε = 0.002 and for n = 7
   at the largest zero with ε = 0.01, so the admissible ε appears to shrink quickly with n and L.
6. **Not checked:** explicit constants, the original Baker–Wüstholz paper, the proofs in the cited preprints,
   rigorous numerics for an actual body. OpenAlex was unavailable; zbMATH and Crossref got one or two queries each.
   No answer to Questions 19/20 in any further dimension was found.
