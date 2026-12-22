# H²(G) ⊆ L²ₐ(G) forces G to be bounded: Feldman's Question 1 for every region

*AI-generated research draft. It has not been peer reviewed.*

**Source.** N. S. Feldman, *Pointwise multipliers from the Hardy space to the Bergman space*, Illinois J. Math. 43 (1999), 211–220
([author PDF](https://feldman.academic.wlu.edu/files/pdffiles/Multipliers.pdf), p. 8; [doi:10.1215/ijm/1255985210](https://doi.org/10.1215/ijm/1255985210)):

> **Question 1** If G is a region such that H²(G) ⊆ L²ₐ(G), then must G be bounded?

Section 1 of the paper says: "for arbitrary regions of finite area it is not clear that boundedness holds."

**Definitions in the source (Section 0).** G is a region (open connected set) in ℂ and 1 ≤ p < ∞. "The Bergman space Lᵖₐ(G) is the space of all analytic functions f on G so that |f|ᵖ is integrable with respect to area measure on G." "The Hardy space Hᵖ(G) is the space of all analytic functions f on G so that |f|ᵖ has a harmonic majorant." For a base point a ∈ G, ‖f‖ᵖ in Hᵖ(G) is u_f(a), where u_f is the least harmonic majorant of |f|ᵖ. Nothing is assumed about the connectivity or the boundary of G.

**Verdict: SOLVED (yes).**

> **Theorem.** Let G ⊆ ℂ be any region and 1 ≤ p < ∞. If Hᵖ(G) ⊆ Lᵖₐ(G), then G is bounded.

Question 1 is the case p = 2. Feldman proved the case of simply connected G (Corollary 1.5).

**Not claimed.** Nothing is said about Question 2 (is G the image of the disc under a map whose derivative is a multiplier?). The theorem gives a necessary condition only. Bounded regions need not satisfy the inclusion (a triangle does not, by Feldman's Corollary 2.6).

**Idea.** Where G is sparse, the Cauchy transform of the complement in a disc is analytic on G, has modulus close to 1 near the edge of that disc, and is at most about 1/2 far away. A high power of it turns the inclusion into the statement "the area of G far out is at most a power of the harmonic measure seen from a". Conversely, small area makes the harmonic measure further out very small. Iterating the two statements over annuli of width 2⁻ⁿ forces the area of G in a fixed annulus to be 0.

---

## Notation and preliminaries

|E| is area. B(c,ρ) is an open disc and B̄(c,ρ) a closed one. Fix a ∈ G. For a bounded region Ω that is regular for the Dirichlet problem, ω_Ω is harmonic measure. For R > 0 put

  **p(R) = sup_Ω ω_Ω(a, ∂Ω ∩ {|z| ≥ R})**,

the supremum being over all bounded regular regions Ω with a ∈ Ω and Ω̄ ⊂ G. So 0 ≤ p(R) ≤ 1. The exponent in the theorem is written **s** from here on, 1 ≤ s < ∞, to avoid confusion with p(R).

**(P1) The inclusion is bounded.** Suppose Hˢ(G) ⊆ Lˢₐ(G). Both are Banach spaces. Convergence in either implies locally uniform convergence: use |f(z)|ˢ ≤ u_f(z) and Harnack's inequality in the first, and the area mean value inequality in the second. By the closed graph theorem there is C₀ ≥ 1 with

  ∫_G |f|ˢ dA ≤ C₀ u_f(a)  for f ∈ Hˢ(G).  (1)

The function f = 1 gives |G| ≤ C₀ < ∞.

**(P2) Computing u_f(a).** Let f be bounded and analytic on G and v = |f|ˢ, which is continuous and subharmonic. Let Ω₁ ⊂ Ω₂ ⊂ … be bounded regular regions exhausting G with a ∈ Ω₁ and Ω̄ⱼ ⊂ Ωⱼ₊₁. Let uⱼ be the harmonic function on Ωⱼ with boundary values v. Then v ≤ uⱼ ≤ uⱼ₊₁ on Ωⱼ, and uⱼ is at most any harmonic majorant of v. So uⱼ increases to the least harmonic majorant, and u_f(a) = limⱼ ∫ v dω_{Ωⱼ}(a,·).
Hence: if v ≤ M₁ on G, and v ≤ M₂ at the points of G outside a set F ⊂ {|z| ≥ R}, then

  u_f(a) ≤ M₂ + M₁ p(R).  (2)

## Lemma 1 (small area gives small harmonic measure)

> Let |a| ≤ r < R′, let α > 0 with |G ∩ {r < |z| < R′}| ≤ α, and put ℓ = √(2α/π). Then p(R′) ≤ 4 · 2^{−(R′−r)/ℓ}.

*Proof.* Let Ω be as in the definition of p(R′). Let h(z) = ω_Ω(z, ∂Ω ∩ {|w| ≥ R′}) on Ω. Set h = 0 on {|z| < R′} \ Ω. At each point of ∂Ω ∩ {|z| < R′} the boundary data vanish nearby, so h tends to 0 there by regularity. Thus h is continuous on {|z| < R′}, with 0 ≤ h ≤ 1, and it is harmonic where it is positive. So h is subharmonic on {|z| < R′}.

For 0 < t ≤ R′ let M(t) = sup{h(z) : |z| < R′, |z| ≤ t}. By the maximum principle M(t) = max_{|z|=t} h for t < R′.

Suppose r + ℓ ≤ t and t + ℓ ≤ R′. Let |z| = t. Then B(z,ℓ) ⊂ {r < |w| < R′}, so |G ∩ B(z,ℓ)| ≤ α = πℓ²/2. In polar coordinates about z,

  ∫₀^ℓ |{θ ∈ [0,2π) : z + τe^{iθ} ∈ G}| τ dτ ≤ πℓ²/2 = ∫₀^ℓ π τ dτ,

so for some τ ∈ (0,ℓ) at most half of the circle |w − z| = τ (in angle) lies in G. Since h = 0 off Ω ⊂ G, the sub-mean value inequality on this circle gives h(z) ≤ ½ M(t+ℓ). Hence M(t) ≤ ½ M(t+ℓ).

Let N = ⌊(R′−r)/ℓ⌋ − 1. If N ≥ 1, apply this for t = r + jℓ, j = 1,…,N. We get h(a) ≤ M(r) ≤ M(r+ℓ) ≤ 2^{−N} ≤ 4·2^{−(R′−r)/ℓ}. If N ≤ 0, then (R′−r)/ℓ < 2 and the claimed bound exceeds 1. Take the supremum over Ω. ∎

## Lemma 2 (small harmonic measure gives small area)

> Assume (1). Let 0 < ρ ≤ 1, R > 0, T ≥ R + 3ρ, and let 0 < q ≤ 1 with p(R) ≤ q. If
>
>   |G ∩ {R < |z| < T + 2ρ}| ≤ πρ²/1600,  (3)
>
> then |G ∩ {R + 3ρ ≤ |z| ≤ T}| ≤ C₁ (T+1)² ρ^{−2} q^{1/2}, where C₁ = 21 C₀ (7/6)ˢ.

*Proof.* Let Q = {R + 2ρ ≤ |c| ≤ T + ρ} and fix c ∈ Q. Let K = B̄(c,ρ) \ G, a compact set disjoint from G. Define

  f(z) = (1/(πρ)) ∫_K dA(w)/(z − w).

It is analytic off K, so on G. The same integral over the whole of B̄(c,ρ) equals conj(z−c)/ρ if |z−c| ≤ ρ, and ρ/(z−c) if |z−c| ≥ ρ. The difference is at most

  (1/(πρ)) ∫_{G∩B̄(c,ρ)} dA(w)/|z−w| ≤ (1/(πρ)) · 2 √(π |G ∩ B̄(c,ρ)|) ≤ 1/20.

Here we used that among sets E of given area ∫_E dA(w)/|z−w| is largest for the disc centred at z, where it is 2√(π|E|); and that B̄(c,ρ) ⊂ {R < |z| ≤ T + 2ρ}, so (3) applies (the circle |z| = T + 2ρ has area 0). Therefore, on G,

* |f| ≤ 1.05 everywhere;
* |f| ≤ 0.55 where |z−c| ≥ 2ρ;
* |f| ≥ 0.90 where 0.95ρ ≤ |z−c| ≤ ρ.

Let λ = log(1/q) and β = 1/log(1/0.55) < 1.673. Let k be the least positive integer with sk ≥ βλ. Then sk ≤ βλ + s and 0.55^{sk} ≤ q. The function fᵏ is bounded and analytic on G. Since B(c,2ρ) ⊂ {|z| ≥ R}, (2) with F = G ∩ B(c,2ρ) shows that the least harmonic majorant of |fᵏ|ˢ is at a at most

  0.55^{sk} + 1.05^{sk} p(R) ≤ 2 · 1.05^{sk} q.

Apply (1) to fᵏ and keep only the part of G in the ring 0.95ρ ≤ |z−c| ≤ ρ:

  |G ∩ {0.95ρ ≤ |z−c| ≤ ρ}| ≤ 2C₀ q (1.05/0.90)^{sk} ≤ 2C₀ (7/6)ˢ q · q^{−β log(7/6)} ≤ 2C₀ (7/6)ˢ q^{1/2},  (4)

because β log(7/6) < 1.673 · 0.1542 < 0.26 and q ≤ 1.

Now integrate (4) over c ∈ Q. If z ∈ G and R + 3ρ ≤ |z| ≤ T, then every c with 0.95ρ ≤ |z−c| ≤ ρ lies in Q, and these c have area π(1 − 0.9025)ρ² = 0.0975πρ². By Fubini,

  0.0975 πρ² · |G ∩ {R+3ρ ≤ |z| ≤ T}| ≤ |Q| · 2C₀(7/6)ˢ q^{1/2} ≤ π(T+1)² · 2C₀(7/6)ˢ q^{1/2}.

Since 2/0.0975 < 21, this is the claim. ∎

## Proof of the theorem

Assume Hˢ(G) ⊆ Lˢₐ(G), so (1) holds and α := |G| < ∞. In what follows "large" means larger than a number that depends only on α, C₁, |a| and the function R ↦ |G ∩ {|z| > R}|, which tends to 0 because |G| < ∞.

**Step 1 (one step at unit scale).** Let ℓ₀ = √(2α/π) and b = (log 2)/(2ℓ₀) > 0. For R ≥ 2|a|, Lemma 1 with r = R/2 and R′ = R gives p(R) ≤ 4e^{−bR}. For R large, |G ∩ {|z| > R}| ≤ π/1600 and 4e^{−bR} ≤ 1. Lemma 2 with ρ = 1, T = R + 7 and q = 4e^{−bR} gives

  |G ∩ {R+3 ≤ |z| ≤ R+7}| ≤ 2C₁ (R+8)² e^{−bR/2}.

Write S = R + 3. The right side is below 1/S for R large. So for all large S,

  |G ∩ {S < |z| < S+3}| ≤ 1/S.  (5)

**Step 2 (shrinking annuli).** Fix a large S; in particular S ≥ 73400, S ≥ |a|, and (5) holds. For n ≥ 0 put

  Rₙ = S + 1 − 2^{−n}, Tₙ = S + 2 + 2^{−n}, ρₙ = 2^{−n}/6, Aₙ = |G ∩ {Rₙ < |z| < Tₙ}|.

The annuli decrease with n, R₀ = S and T₀ = S + 3. Also Rₙ₊₁ = Rₙ + 3ρₙ and Tₙ₊₁ + 2ρₙ = Tₙ − 2^{−n}/6 < Tₙ.

**Claim.** If S is large, then Aₙ ≤ 64^{−(n−1)}/S for all n ≥ 1.

For n = 1 this is A₁ ≤ A₀ ≤ 1/S, which is (5). Let n ≥ 1 and suppose the claim holds for n. We also know Aₙ₋₁ ≤ 64^{−(n−2)}/S: this is the claim for n − 1 if n ≥ 2, and it follows from (5) if n = 1.

*(a) Harmonic measure.* Lemma 1 with r = Rₙ₋₁, R′ = Rₙ (so R′ − r = 2^{−n}) and α = 64^{−(n−2)}/S has ℓ ≤ 0.8 · 8^{−(n−2)} S^{−1/2}. So (R′−r)/ℓ ≥ 1.25 · 2^{−n} 8^{n−2} √S > 0.0195 · 4ⁿ√S, and

  p(Rₙ) ≤ 4 · 2^{−0.0195·4ⁿ√S} ≤ 4 exp(−0.0135 · 4ⁿ √S) =: qₙ.

For S large, qₙ ≤ 1 for all n ≥ 1.

*(b) Area.* Condition (3) of Lemma 2 for R = Rₙ, T = Tₙ₊₁, ρ = ρₙ follows from Aₙ ≤ πρₙ²/1600 = π4^{−n}/57600. This holds because Aₙ ≤ 64 · 64^{−n}/S ≤ 16^{−1}·64 · 4^{−n}/S = 4 · 4^{−n}/S (as 64^{−n} ≤ 16^{−1}4^{−n} for n ≥ 1) and 4/S ≤ π/57600 as S ≥ 73400. Also Tₙ₊₁ + 1 ≤ S + 4 ≤ 2S and Tₙ₊₁ ≥ Rₙ + 3ρₙ. Lemma 2 gives

  Aₙ₊₁ ≤ C₁ (2S)² · 36 · 4ⁿ · 2 exp(−0.0067 · 4ⁿ√S) = 288 C₁ S² 4ⁿ exp(−0.0067 · 4ⁿ√S).

*(c) Closing the induction.* We need the right side to be at most 64^{−n}/S, that is,

  288 C₁ S³ · 256ⁿ exp(−0.0067 · 4ⁿ√S) ≤ 1 for all n ≥ 1.

As 4ⁿ ≥ 4n, the left side is at most 288 C₁S³ · (256 e^{−0.0268√S})ⁿ. For S large the bracket is below 1, so this is at most 288 · 256 C₁ S³ e^{−0.0268√S}, which tends to 0 as S → ∞. "S large" here does not depend on n. This proves the claim.

**Step 3 (conclusion).** By the claim, |G ∩ {S+1 < |z| < S+2}| ≤ Aₙ for every n, and Aₙ → 0. An open set of area 0 is empty. So G does not meet the annulus {S+1 < |z| < S+2}. G is connected and contains a with |a| ≤ S. Hence G ⊂ {|z| ≤ S+1}. ∎

---

## Remarks

1. Only functions fᵏ with f a bounded Cauchy transform were used. So the conclusion already follows from ∫_G |g|ˢ dA ≤ C₀ u_g(a) for all bounded analytic g on G, together with |G| < ∞ (the case g = 1).
2. A fixed scale does not suffice: it gives a very fast decay of |G ∩ {|z| > R}| but no contradiction. The scales 2^{−n} have finite sum, while the bound for log(1/p(Rₙ)) grows at least like 4ⁿ√S; that is why the iteration ends inside one bounded annulus.
3. No single-valued harmonic conjugates, uniformization, or boundary regularity are used, so infinite connectivity plays no role.
4. For regions with finitely many complementary components, an earlier unrefereed note in this repository (`major-open-problems-2026-12-16/analysis/feldman-hardy-bergman-finite-connectivity.md`) had already answered Question 1 by filling holes. The proof here does not use that note.

## Where an error would most likely be, and what was checked

* **Lemma 2, control of the power.** The error factor (1.05/0.90)^{sk} costs q^{−0.26} because sk is only about 1.673 log(1/q). The density bound 1/1600 is fixed and does not have to shrink with q. This is the point the first heuristic worried about.
* **Lemma 1, uniformity over all G.** h must be extended by 0 across ∂Ω inside {|z| < R′}. This is why p(R) is defined through regular Ω with Ω̄ ⊂ G, which are also exactly the regions that compute u_f(a) in (P2).
* **Step 2, order of choices.** S is fixed first, by finitely many conditions depending on |G|, C₁, |a| and the tail of the area, none on n. Then n runs.
* **Consistency with bounded examples.** Long thin corridors in a bounded G are compatible with the theorem: a corridor of width w and unit length has area w while its far end has harmonic measure about e^{−π/w}. So, heuristically, C₀ is then exponentially large in 1/w, and "S large" depends on C₁.
* `check.py` tests the numerical constants, the three bounds for |f| in Lemma 2 on random sparse sets G ∩ B (closed formulas for unions of discs), Lemma 1 on six finite-difference examples (a mild test: its bound is far from sharp there), and inequality (c). This is a floating-point sanity check and not part of the proof. Command: `python3 check.py` (needs numpy, scipy); expected last line: `all checks passed`.

## Literature search (22 December 2026)

No published answer to Question 1 was found. Searched: web (two queries); arXiv, OpenAlex, Crossref and Zenodo (six title or keyword queries each; one arXiv query returned nothing usable); zbMATH Open (three); hexagonmath.org ("Hardy Bergman", "Feldman", "harmonic majorant", "Hardy space region bounded", "Bergman", "Hardy space", "multiplier", "Cauchy transform"; for the longer result lists only the first entries were read). The 23 papers that OpenAlex lists as citing Feldman (1999) were judged by title. Texts searched for a treatment of the question, without success: arXiv:2607.14265, 2607.17845, 2504.04207, 2502.08406, 1810.12987. Not searched: MathSciNet, Google Scholar, theses. An empty search is weak evidence.

---

## Remarks added after the review

An independent AI referee rederived every step, looking for an error, and found no gap
([report](../feldman-review/REPORT.md)); the coordinating session also checked every line of Lemmas 1 and 2 and of the
iteration by hand (constants, inclusions of discs and annuli, index shifts) and found no error. Verdict: **the theorem is
correct.** This is not human peer review. The following is part of this document.

1. **Earlier case.** Feldman proved the simply connected case: Corollary 1.5 for p = 2, and Corollary 1.2 extends it to
   all p.
2. **(P1).** Completeness of Hˢ(G) and Lˢₐ(G) is standard (see Section 0 of the source for Hˢ(G); the norm of Hˢ(G)
   depends on the base point only up to equivalence, by Harnack's inequality).
3. **Lemma 1.** Ω is connected, so h is either identically 0 or positive on Ω; the extension by 0 is made on a regular
   Ω, so irregular boundary points of G never arise. In the induction, "suppose the claim holds for n" means for all
   indices up to n.
4. **Tests of the theorem on examples (referee).** The horn {x > 0, |y| < e^{−x}} satisfies Lemma 1 and would need
   log C₀ ≥ 7.9, 107, …, 47000 at R = 3, 5, …, 11 in Lemma 2, so the inclusion fails there, as Feldman's Corollary 1.5
   says. Thin corridors in bounded regions give no contradiction, because C₀ is then exponentially large in 1/width.
5. **The scripts are floating point only.** Four of the six Lemma 1 cases in `check.py` test a bound above 1 and so are
   empty; the referee's `check_review.py` covers strips at the critical density, the horn, and the recursion.
6. **Priority.** No earlier answer was found by the author or the referee (web, hexagonmath.org, OpenAlex, Crossref,
   Zenodo, zbMATH Open, arXiv; the 23 papers citing Feldman (1999) judged by title; a keyword search of
   arXiv:2612.07107, 2607.17845, 2504.04207 and 2612.11486). MathSciNet, Google Scholar and theses were not reached.
   The proof is short, so a specialist may already know it: describe it as "no earlier solution found", not as "new".
