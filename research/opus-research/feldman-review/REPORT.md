# Referee report on `../feldman/PROOF.md` (Feldman 1999, Question 1)

*AI-generated referee report on an AI-generated draft. This is not human peer review.*

## Verdict

**Theorem: correct.** I rederived every step and found no gap. The question answered is the one in the source. Suggested edits are cosmetic (end of this file).

| Part | Verdict |
|---|---|
| Statement and definitions | correct, quotations match the author PDF |
| (P1) closed graph | correct |
| (P2) and inequality (2) | correct |
| Lemma 1 (small area ⇒ small harmonic measure) | correct |
| Lemma 2 (small harmonic measure ⇒ small area) | correct, all constants check |
| Steps 1–3 (iteration) | correct, quantifiers in the right order |
| Novelty | no earlier solution found; the search was limited |

## 1. Statement

Section 0 of the paper defines Lᵖₐ(G) and Hᵖ(G) (harmonic majorant, norm u_f(a)^{1/p}, 1 ≤ p < ∞) as quoted. Question 1 is on p. 8, and p. 4 asks it "for any region G". Feldman's Corollary 1.5 is the simply connected case. It is stated for p = 2, and Corollary 1.2 extends it to all p.

(P1): |f|ˢ ≤ u_f and Harnack bound point evaluations locally uniformly by u_f(a), and Minkowski on an exhaustion gives the triangle inequality. Feldman also states that both spaces are Banach. The complement needs no hypothesis: 1 ∈ Hˢ(G) always, so the inclusion forces |G| < ∞. That excludes polar complements, and no lemma uses boundary regularity of G.

## 2. Harmonic measure for arbitrary G

p(R) is not harmonic measure on ∂G. It is the supremum, over bounded regular Ω with a ∈ Ω and Ω̄ ⊂ G, of ω_Ω(a, ∂Ω ∩ {|z| ≥ R}). This is the right quantity for both uses:

* (2): on each Ωⱼ of a regular exhaustion, ∫|f|ˢ dω_{Ωⱼ} ≤ M₂ + M₁ ω_{Ωⱼ}(a, F ∩ ∂Ωⱼ) ≤ M₂ + M₁ p(R). The integrals increase to u_f(a). No boundary values on ∂G are used.
* Lemma 1 works on one fixed Ω, with a bound independent of Ω.

## 3. Lemma 1

h = ω_Ω(·, ∂Ω ∩ {|w| ≥ R′}) has data vanishing near each point of ∂Ω ∩ {|w| < R′}. These points are regular, so the extension by 0 is continuous and subharmonic on {|z| < R′}. No quasi-everywhere argument is needed.
If more than half (in angle) of almost every circle of radius τ < ℓ about z lay in G, then |G ∩ B(z,ℓ)| > πℓ²/2 = α, a contradiction. So some closed disc inside {|w| < R′} gives h(z) ≤ ½M(t+ℓ).
The iteration uses t = r+ℓ, …, r+Nℓ with (N+1)ℓ ≤ R′−r, and N ≥ (R′−r)/ℓ − 2, which gives the factor 4. The bound is far weaker than Carleman–Ahlfors decay, which is why it holds for all open sets with a short proof.

## 4. Lemma 2

* Full-disc transform: conj(z−c)/ρ inside, ρ/(z−c) outside. The error is at most (1/(πρ))·2√(π·πρ²/1600) = 1/20. Hence 1.05 everywhere, 0.5 + 0.05 beyond 2ρ, and 0.95 − 0.05 on the ring.
* Geometry: |c| ≥ R+2ρ puts B(c,2ρ) in {|z| ≥ R}, so the part where |f| may exceed 0.55 is charged to p(R). The base point needs no separate treatment.
* Density: B̄(c,ρ) lies in {R < |z| ≤ T+2ρ} for **every** c ∈ Q, and (3) bounds the total area of G there by πρ²/1600. So the density condition holds for every disc used, not only on average.
* Exponent: 1/log(1/0.55) = 1.6727, log(7/6) = 0.15415, product 0.2579 < 0.26, so q^{0.74} ≤ q^{1/2}. The rounding of k costs at most (7/6)ˢ, which is in C₁. The case q = 1 is fine.
* Averaging: for R+3ρ ≤ |z| ≤ T the whole ring of centres lies in Q. Its area is 0.0975πρ², |Q| ≤ π(T+1)², and 2/0.0975 = 20.51 < 21.

## 5. Iteration

Checked: Rₙ₊₁ = Rₙ + 3ρₙ; Tₙ₊₁ + 2ρₙ = Tₙ − 2⁻ⁿ/6; ℓ ≤ 0.8·8^{−(n−2)}S^{−1/2}; 1.25/64 > 0.0195; 0.0195·log 2 > 0.0135; condition (3) needs S ≥ 73339; the factor 4·36·2 = 288; and 4ⁿ·64ⁿ = 256ⁿ. The base case n = 1 uses A₀ ≤ 1/S correctly.
S is chosen after C₀, C₁, |G|, |a| and the area tail, and before n. The final inequality is uniform in n because 4ⁿ ≥ 4n. An open set of area 0 is empty, and connectedness finishes.

Why the iteration works: log(1/Aₙ₊₁) is at least about 2⁻ⁿ/√Aₙ up to polynomial factors. This beats the geometric loss of scale, as in a De Giorgi iteration.

## 6. Attempts to break it

* **Horn {x > 0, |y| < e^{−x}}.** The Ahlfors bound for p(R) lies below the Lemma 1 bound for R = 3,…,11. The conclusion of Lemma 2 would need log C ≥ 7.9, 107, 849, 6350, 47000 at R = 3, 5, 7, 9, 11, so no constant C₀ exists. This agrees with Feldman's Corollary 1.5.
* **Does it prove too much?** Bounded regions satisfying the inclusion can have thin corridors. The iteration then needs smallness relative to C₁, and C₀ is exponentially large in 1/width, so there is no contradiction.
* **Dust-like complement.** G of finite area has full-measure complement far out, whatever its topology. The Cauchy transform sees only the area of the complement, so connectivity cannot matter.
* **Scripts.** `check.py` reruns with `all checks passed`. In four of its six Lemma 1 cases the claimed bound exceeds 1, so that test is nearly empty. `check_review.py` (here; needs numpy, last line `all ok`) tests the Cauchy transform bounds for full-width strips at density 1/1600 by an exact edge formula (sup 0.9996, far 0.4991, ring minimum 0.949), the horn, and the recursion with log C₁ = 50. Both are floating point and not part of the proof.

## 7. Priority

No earlier answer found. Searched on 22 December 2026:

* web (three queries); hexagonmath.org site search ("Hardy space Bergman": 0 works; "Feldman": 1 unrelated work);
* OpenAlex and Zenodo (five queries each), Crossref (four; the fifth failed), zbMATH Open (four), arXiv (five; two returned nothing);
* the 23 works citing Feldman 1999 in OpenAlex, by title only: multipliers, composition operators and embeddings, mostly on the disc or ball;
* full text of arXiv 2612.07107, 2607.17845, 2504.04207 (Hardy and Bergman numbers of domains) and 2612.11486, by keyword: none mentions Feldman or the question.

Not reached: MathSciNet, Google Scholar, theses. An empty search is weak evidence of novelty. The proof is short, so a specialist may know it or an equivalent.

## Not checked

* The repository's older finite-connectivity note cited in Remark 4. The proof does not use it.
* The paper's Corollary 2.6 (triangle example), used only in a "not claimed" comment.
* No formal verification was done.

## Suggested edits (none affects correctness)

1. In "Source" or the verdict, say that Corollary 1.5 is stated for p = 2 and that Corollary 1.2 gives all p.
2. In (P1), add a line on completeness, or cite Section 0 of the paper, which states it.
3. In Lemma 1, say that Ω is connected, so h is either identically 0 or positive on Ω. This is what "harmonic where it is positive" uses.
4. Replace the nearly empty Lemma 1 cases in `check.py`, or say that they are nearly empty.
5. Change "Not done: an independent referee pass" in STATUS.md, and keep the "not peer reviewed" label.
