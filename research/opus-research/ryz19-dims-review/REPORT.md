# Referee report on `ryz19-dims/PROOF.md` (RYZ Questions 19, 20 in every n ≥ 3, n ≠ 4)

*AI-generated referee report, 25 December 2026. Not peer reviewed.*

## Verdict

| item | verdict |
|---|---|
| Theorem A (arithmetic) | **CORRECT**. Rederived in full; no repair needed |
| Proposition 2 (Steps 1–4) | correct |
| Lemma 3 (p divides n), Lemma 4 (p divides n+2), Lemma 5 (16, 11) | correct |
| Choice of p for every n ≥ 3, n ≠ 4 | correct |
| Theorem 1 of ryz19 for general odd L ≥ 3 under exactly (R1)–(R3) | **The proof is uniform in L**: no step, constant or numerical check is specific to L = 3. Its status is unchanged: no gap found by three AI readers, no human review |
| Corollary B | follows from the two, so it is conditional on Theorem 1 |
| Literature section | **needs a correction**: for *odd* n an existence form of Theorem A already follows from arXiv:2611.35364 (see §8) |

Theorem A is unconditional and elementary. Corollary B is no more certain than ryz19's small-divisor theorem.

## 1. Proposition 2

**Formulas.** With λ+1 = n/2: (−j)_i(j+n/2)_i/((3/2)_i i!) = Π(ρ_r−ρ_j)·2^{−i}·2^i/((2i+1)!! i!) and (2i+1)! = 2^i i!(2i+1)!!. This gives c_i = (2z)^i/(2i+1)!. The even case is the same with σ_r. Both formulas hold.

**Where z lives.** Embed Q(h) in an algebraic closure of Q_p. z = h² is integral, not a unit: v(z) = 2/(p−1) = 1/M. It generates a totally ramified extension of degree M. No normalisation is needed beyond the factor already divided out.

**Step 1.** The coefficient of z^i is 2^iΠ_{r<i}(ρ_r−ρ_M)/(2i+1)!. For i < M it is p-integral, since 2i+1 ≤ p−2. For i = M it has valuation exactly −1, by (A). The polygon is one segment of slope −1/M with no interior lattice point, so F_n is irreducible over Q_p, hence over Q. This is how irreducibility is obtained for every n; it is not a computation.

**Valuations of all terms (all l).**
- Odd l: v(c_i) = 2i/(p−1) − (2i+1−s_p(2i+1))/(p−1) = (s_p(2i+1)−1)/(p−1) ≥ 0. Equality holds iff 2i+1 = p^k.
- Even l: the term i ≥ 1 has valuation ≥ s_p(2i)/(p−1) > 0.

The growth of v((2i+1)!) is cancelled exactly by v(z^i). The products of the integers ρ_r − T contribute ≥ 0, and 2 is a unit. So S ∈ O[T] *before* any reduction, for any truncation N.

**Step 3, case ρ_j ≡ ρ_M.**
- For k ≥ 2 the product Φ_k has at least (p²−1)/2 ≥ p factors, for every p ≥ 3. So it contains every residue ρ_r and vanishes at every ρ_i mod p.
- By the second half of (C) it has at least two factors ≡ ρ_M − T, so Φ_k′(ρ_M) ≡ 0.
- S(ρ_M) = 0 then gives c̄_MΦ(ρ_M) = −1.
- T − ρ_M is monic over Z, so S = (T−ρ_M)q with q ∈ O[T]. Then q(ρ_j) ≡ q(ρ_M) = S′(ρ_M) ≡ −Φ′(ρ_M)/Φ(ρ_M) = Σ_{r<M}(ρ_r−ρ_M)^{−1}.
- If this is non-zero mod 𝔪, then q(ρ_j) ≠ 0 *exactly*, and S(ρ_j) = (ρ_j−ρ_M)q(ρ_j) ≠ 0 because ρ is injective on r ≥ 0.

No higher congruence (mod p²) is needed. In ryz19 a mod 9 computation was needed for n ≡ 2 (mod 3) because there only r = 1 has ρ_r ≡ ρ_1 among r < 4, i.e. the second half of (C) fails.

S depends on N, and N is chosen after j. That is harmless: z is fixed and S(ρ_M) = 0 for every N ≥ M.

**Step 4 (R3).**
- (1−ω)(1−ω^{−1}) = 2+2cos 2a = 4z, so v(1−ω) = 1/(p−1). A root of unity with this valuation has order exactly p. (The embedding has to be extended to ω; trivial.)
- Then cos pa = 0, so z is a root of F_2. deg F_2 = M, because ρ (n=2) is injective.
- Irreducibility gives F_n = F_2, contradicted by the coefficient −M(2M+n)/3.

Correct. As an independent test, all conjugates of 4z are real in (0,4), so by Kronecker a/π ∈ Q iff 4z is an algebraic integer. Exact arithmetic gives "not integral" in all 53 cases of §7 and "integral" for n = 4.

## 2. Lemmas 3, 4, 5

- **Lemma 3.** ρ_r ≡ 2r². (A): the values are 2r−1 ∈ {−1,…,p−4}. (C): the telescoping sum is −1−1/(p−2) ≡ −½. For p = 3 the two residues are r = 1, 2 < 4. Correct.
- **Lemma 4.**
 - ρ_r−ρ_j ≡ 2(r−j)(r+j−1). The residues left over are M, M+1, M+2, with M+2 ≡ 1−M; M+1 is its own partner.
 - Quotient: (M+1)(2M−1)/(M−1) ≡ (½)(−2)/(−3/2) = **2/3**, never ≡ 1.
 - Sum: ¼[H_M−H_{M−2}+H_{p−3}] with H_M−H_{M−2} ≡ −8/3 and H_{p−3} ≡ 3/2, i.e. **−7/24**.
 - It vanishes mod p only for p = 7. That is the only reason 7 is excluded: (A) and (B) still hold there, and no accidental zero was found for p = 7 and n ≤ 60, l ≤ 400. The lemma needs p ≥ 5, because (A) fails for p = 3.
- **Lemma 5.** All eleven residues, Φ(9) ≡ 6, Φ(3) ≡ 5, Φ(1) ≡ 10 and the sum 21 ≡ 10 recomputed. Correct.
- `ref_table.py` confirms by brute force that n ≡ 0 always works and n ≡ −2 works exactly for p ≠ 7, for all 124 odd primes p < 700 (p = 3 excepted for −2).

## 3. ryz19's Theorem 1 with L > 3

I read Sections 1–7 and both earlier reports, and looked at every place where L, h or n enters. I rederived the symbol computation of Proposition 1, the parities, the measure estimate in Lemma 10, Lemma 7 and the first variations at the ball. I did *not* rederive the Taylor/residue calculation in Lemma 8 or the full strip bookkeeping of (St) and Proposition 2. For those I rely on the two earlier reports and the numerics below.

| place | what is used | general L? |
|---|---|---|
| Lemma 1 | h algebraic (Z_L has rational coefficients), (R3) | yes |
| (1.1), Lemmas 3–6, Prop. 1 | only a ∈ (0,π/2) and n ≥ 3 (h ≠ 0 for 1/q) | L does not occur |
| choice of modes | 2i ≠ 2j, both > 2L | defined for each L |
| z_L, Dκ = 0, [z_L,z_L]_L = 0 | parity: L odd | yes |
| Lemma 7, constant mode | Z_L(h)=0, simple zero, h ≠ 0: value −hZ_L′(h) | yes |
| Lemma 7, modes 2i | weights of H_L⊗H_L are ≤ 2L < 2i | yes, n ≥ 3 |
| Lemma 8 | λ(n−4)cot a ≠ 0; Σ_j/μ_j unbounded | n ≠ 4, automatic from (R1),(R3) |
| Lemma 9 | Z_l(h) ≠ 0 for the finitely many l ≠ L that occur | (R2) |
| Lemma 10 | d*_k ≠ 0 for k < k₀, k ≠ L+λ; Lemma 1 for large k | (R2), (R3); **all** degrees, even ones too |
| Prop. 2, 4×4 matrix | [C_hψ]_L = 0 for every ψ; k_L = L+λ | (R1) |
| Section 7 | constants may depend on n, a, L | yes |
| asymmetry | Z_L and Z_1 independent | L ≥ 3 |

(R1)–(R3) are used exactly as stated, and Theorem A delivers them for every l ≥ 0 (l = 0 and l = 1 included). L = 3 appears only in Lemma 2/Theorem 2, which is not used here. The zero h may be any positive zero of Z_L, and the other zeros of Z_L play no role. The earlier numerics concern L = 3, but they are not part of the proof. The known one-line repairs (Claim of Lemma 9; proof of (St)) are also independent of L; they are still not in the text of ryz19.

**New numerics for L > 3** (floating point; evidence only).
- `ref_theorem1.py`, (n,L) = (5,5), (7,7), (8,5), (10,5), (16,11), smallest and largest h:
 - (a) the mixed second derivative with the constant mode equals −hZ_L′(h) to about six digits;
 - (a) it is 0 for modes 2L+2, 2L+4, 2L+6, and *not* 0 for the tested even modes 2, 2L−2, 2L. So "2i > 2L" must indeed grow with L;
 - (b) k²·(column sum of 𝔼⁻¹𝓡)/ε is flat in k up to degree 240 and has a limit as ε → 0. The constant grows with n: about 16 for n = 5, 5000 for n = 16. This uses the second referee's `p1.py` with new parameters.
- `ref_body.py`, own truncated Newton code: max|A(h)−A(−h)| decays spectrally.
 - n=7, L=7, h=0.3316, ε=0.003: 1e−9, 1e−9, 3e−14, 1.5e−17 at truncations 9, 15, 23, 35.
 - n=8, L=5: 7e−17. n=10, L=5: 4e−16 to 1e−15 (both at ε = 0.003).
 - n=16, L=11, ε=0.002: about 1e−13 to 3e−13 at truncation 39.
- **Failures.** n=7, L=7, h=0.855, ε=0.01 does not converge (ε=0.003 does). n=32, L=17, ε=0.002 fails for both zeros tested. The equations there are very badly conditioned and ε is probably too large. This does not conflict with a theorem for small ε, but there is no numerical support for n = 32. Admissible ε shrinks quickly with n and L.

## 4. Coverage of all n

If n has an odd prime factor, Lemma 3 applies. If n = 2^k, k ≥ 3, then n+2 = 2(2^{k−1}+1).
- 2^{k−1}+1 = 3^b with 4 | 2^{k−1} forces b even, then b = 2 and k = 4.
- 2^m ≡ −1 (mod 7) is impossible.

So for k ≠ 4 there is a prime p ≥ 5, p ≠ 7, dividing n+2. Only n = 16 is left, and Lemma 5 covers it. n = 4 gives n+2 = 6. Correct (also checked for k < 200).

## 5. All l, all zeros

Yes. Steps 2 and 3 treat an arbitrary j with N ≥ j and use no bound on l. Every root z of F_n is treated in the same way (all have v(z) = 1/M), so all positive zeros of Z_p are covered. The computations are not used in the proof.

## 6. n = 2 and n = 4

- **n = 4:** (A) fails for every odd p, at r = M−1: n−1+2r = 2M+1 = p. The zeros are at rational angles.
- **n = 2:** (A) and (B) hold but (C) fails. ρ_r−ρ_M ≡ 2(r−M)², so for p ≥ 5 the sum is ½Σ_{m≤M}m^{−2} ≡ 0. For p = 3 the sum is non-zero, but only r = 1 qualifies among r < 4.

These explain the controls. The text states the n = 2 failure without this reason; one sentence would help. The method cannot see n = 4, and nothing here suggests an answer there.

## 7. Own computations

Python with python-flint, numpy; outputs in the `.txt` files of the same name.
- `ref_exact.py` (exact, own recurrence, gcd over F_q with q = 2^61−1). A trivial gcd with unchanged degree of F_n rigorously excludes a common root over Q̄.
 - 53 pairs, with l ≤ 3000 (l ≤ 1500 for p ≥ 60): all n = 34…60 with *every* odd prime divisor; (15,5), (21,7), (33,11), (105,7), (1001,13), (97,97), (211,211);
 - powers of 2: n = 8, 16, 32, 64, 128 (p = 13), 256 (43), 512 (257), 1024 (19), 2048 (5 and 41), 4096 (683). n = 512 is the first power of 2 where p is forced to be large.
 - No common zero; 4z never integral; irreducible (factored only for p < 100).
- `ref_table.py` lists the residues n mod p satisfying (A)–(C) for p ≤ 43. In the 104 pairs n ≤ 60, p ≤ 13 that satisfy them there is no common zero for l ≤ 400. The controls detect the zeros for n = 2, n = 4 and the accident (n,L,l) = (13,3,9), where (A) fails. That was the only accident for n ≤ 60, p ≤ 13, l ≤ 400, n ≠ 4.
- The author's `check_primes.py` was rerun: output identical to the stored file.

## 8. Literature

- **arXiv:2609.22330** (Z. Deng, v1, 16 Sep 2026; I read the introduction, set-up and statement of the key estimate). It proves that P_m, P_n (m ≠ n) have no common non-zero root, by a 2-adic Newton polygon of (1/X)∫Q_mQ_n. Legendre only (n = 3 here). Consistent with Theorem A.
- **arXiv:2611.35364** (K.-H. Nguyen-Dang, v2, 10 Dec 2026, 59 pp.; I read the introduction and parts of Section 6). **The author cites it from the abstract and misses its relevance.**
 - Theorem 1.4: for integers r ≥ 0 and m ≥ max(100r, 1000), C^{r+1/2}_{2m+δ}(x)/x^δ is irreducible over Q. In our notation λ = r+½, i.e. n = 2r+3: *every odd dimension*.
 - Consequence (mine, not stated there): for odd n take L = 2m+1 large. A common root with degree l would make the irreducible Z_L/x divide Z_l. For l < L−1 the degree is too small. For l = L−1 consecutive orthogonal polynomials share no zero. For l > L, Z_l/x^δ is itself irreducible of larger degree. So (R2) holds for all l.
 - (R3) holds for m large, because Corollary 1.7 there gives a Galois group with quotient S_m, whereas a rational angle would make it abelian.
 - So *existence* of a suitable L in every odd dimension follows from that preprint, whose proof I did not check. For n = 3 Deng's theorem gives (R2) for every odd L ≥ 3.
 - It does not cover even n. There λ is an integer and its condition for half-integral parameters (D even, Theorem 1.6) fails. **What Theorem A adds:** all even n ≥ 6, an explicit small L, and a short self-contained proof. PROOF.md §5 should say this.
 - No contradiction. Its example C_2^{7/2} = (27/2)(3x−1)(3x+1) (n = 9, L = 2) is not of the form covered here.
- **arXiv:2611.09312** (Kadets–Mangoubi, 6 Nov 2026; abstract and introduction read; not cited by the author): a non-zero root of P_l is a root of at most 2l Legendre polynomials. Legendre only.
- **Questions 19/20.** I confirmed the wording in the survey PDF. No answer was found, in any dimension.
 - Searched: arXiv (Yaskin's listing, Barker–Larman, sections at a distance, floating bodies), web searches (one naming hexagonmath.org and zenodo.org), zbMATH Open and Crossref (one or two queries each).
 - arXiv:2610.10229 (7 Oct 2026) still calls the two-body problem for one t open "even in the plane".
 - Haddad's arXiv:2612.37667 (22 Dec 2026) and 2612.32525 concern n = 4 but give origin-*symmetric* bodies (constant sections), so they do not answer Question 19 for n = 4.
- **Not reached:** OpenAlex (search paused for anonymous users); one Crossref query returned nothing usable.

## 9. Requested changes (none affects correctness)

1. §5 of PROOF.md: credit arXiv:2611.35364, Theorem 1.4 and Corollary 1.7, for odd n; add arXiv:2611.09312.
2. Remark on n = 2: add the reason that (C) fails (§6 above).
3. §3 of PROOF.md: say that the admissible ε also depends on L and appears to shrink fast with n.
4. ryz19 itself should carry the listed repairs (Lemma 9 Claim, proof of (St)) in its text, now that more rests on it.

## 10. Not checked

- ryz19: explicit constants, (St) line by line, the hand calculation of Lemma 8, the original Baker–Wüstholz paper.
- The proofs in the three arXiv preprints above.
- The deleted Zenodo record mentioned in ryz19.
- Any rigorous numerics for an actual body.
