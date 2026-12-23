# Problem 25 of arXiv:2410.00416 (closedness of ranges, Latushkin)

**Verdict: ALREADY KNOWN. The answer is yes, for every C₀-semigroup on every Banach space.**
Reference: S. Król, *A complement to spectral mapping theorems for C₀-semigroups*, Bull. London Math. Soc. 43
(2011), no. 1, 17–25, [doi:10.1112/blms/bdq076](https://doi.org/10.1112/blms/bdq076) (online 29 October 2010).
Nothing in this folder is claimed as new. AI-generated research draft, not peer reviewed.

## The problem, verbatim

Source: K. R. Madou, I. Remizov, R. Vafadar (eds.), *Open problems in one-parameter operator semigroups theory*,
[arXiv:2410.00416v2](https://arxiv.org/pdf/2410.00416#page=19), Section 7, p. 19.

> Problem 25 (Closedness of ranges). Consider the following properties of the generation A of a C₀-semigroups
> (T(t))_{t≥0}.
> (i) rg A closed.
> (ii) rg(1 − T(t)) closed for one t > 0.
> Does assertion (ii) imply assertion (i)?
> Comment. This is a version of a "spectral inclusion theorem". The converse implication does not hold.
> Source: Rainger Nagel's list of problems collected in 2003 at a workshop in Bari, where the problem was posed by
> Yuri Latushkin.

The problem text contains no further hypothesis, remark or reference: no boundedness, positivity or Hilbert space
assumption, and the space is not named. We read it as "Banach space", as in the abstract of the list.

## What the literature says

1. **Król 2011 (settles it).** Abstract, as given by OpenAlex: "We obtain a complement to the classical spectral mapping
   (inclusion) theorems for C₀-semigroups. More precisely, we show that if (T(t))_{t⩾0} is a C₀-semigroup on a complex
   Banach space X with generator A and if, for fixed k ∈ ℕ and t > 0, the operator (T(t)−I)^k has closed range, then the
   range of A^k is also closed. In particular, for k = 1 this implies the validity of the following version of the
   spectral mapping (inclusion) theorem e^{tσ_R(A)} ⊂ σ_R(T(t)), t > 0, where σ_R(A) := {λ ∈ ℂ: the range of λ−A is not
   closed}. Our results are, in a sense, optimal."
   The case k = 1 is Problem 25 as posed. Only the abstract and the bibliographic record were read; the article is not
   open access. The proof below confirms the case k = 1 independently.
2. **Zenodo deposit, 14 August 2026.** F. Zampaglione, *Closedness of rg(1−T(τ)) implies closedness of rg A for
   C₀-semigroups (OPSO Problem 25)*, [record 21935508](https://zenodo.org/records/21935508), open access; proof and
   README read in full. It proves the same statement by a different argument: P = (1/τ)∫₀^τ T(s)ds maps ker(1−T(τ))
   into ker A, which gives dist(x, ker A) ≤ C‖Ax‖. We found no gap in it. Its README and proof file cite Król 2011 and
   disclaim priority; its Zenodo description still says that it "answers Problem 25" and does not mention Król.
3. **Tajmouati, Amouch, Alhomidi,** *Spectral inclusion for C₀-semigroups Drazin invertible and quasi-Fredholm
   operators*, [arXiv:1606.07159](https://arxiv.org/abs/1606.07159), Bull. Malays. Math. Sci. Soc. (2017),
   doi:10.1007/s40840-017-0548-y. The proof of Theorem 2.1 contains the step "R(e^{λt₀} − T(t₀))ⁿ closed ⇒ R(λ−A)ⁿ
   closed", by essentially the argument below (arXiv version read; the theorem there is stated for λ ≠ 0).
4. **Analogues for integrated semigroups:** [arXiv:1801.09743](https://arxiv.org/abs/1801.09743), Corollary 3.1, and
   [arXiv:1801.09733](https://arxiv.org/abs/1801.09733), Proposition 2.1.

## Check of the known statement (not new)

**Statement.** Let A generate a C₀-semigroup T on a real or complex Banach space X, and let t > 0. Put
Sx = ∫₀ᵗ T(s)x ds and Vx = ∫₀ᵗ∫₀ˢ T(r)x dr ds; both are bounded operators on X. Then
rg A = {y ∈ X : Sy ∈ rg(1 − T(t))}. In particular, if rg(1 − T(t)) is closed, so is rg A.

*Proof.* Standard facts: for x ∈ X and s ≥ 0, ∫₀ˢ T(r)x dr ∈ D(A) and A∫₀ˢ T(r)x dr = T(s)x − x; for x ∈ D(A),
∫₀ˢ T(r)Ax dr = T(s)x − x.

(⊂) If y = Ax with x ∈ D(A), then Sy = T(t)x − x ∈ rg(1 − T(t)).

(⊃) The function s ↦ ∫₀ˢ T(r)y dr is continuous with values in D(A), and its image under A, s ↦ T(s)y − y, is
continuous. As A is closed, Vy ∈ D(A) and AVy = ∫₀ᵗ (T(s)y − y) ds = Sy − ty. If Sy ∈ rg(1 − T(t)), write
Sy = T(t)x − x = ASx with x ∈ X. Then ty = Sy − AVy = A(Sx − Vy), so y ∈ rg A.

Thus rg A is the preimage of rg(1 − T(t)) under the bounded operator S, and the preimage of a closed set under a
continuous map is closed. ∎

No decomposition of X, quotient by ker(1 − T(t)), or growth assumption is needed, so the periodic part of
ker(1 − T(t)) causes no difficulty. Applied to e^{−λs}T(s), it gives: rg(e^{λt} − T(t)) closed ⇒ rg(λ − A) closed.

**The converse fails, for every t at once.** On L²({x ∈ ℝ : |x| ≥ 1}) let (Af)(x) = ixf(x), which generates the unitary
group T(t)f = e^{itx}f. A is invertible, so rg A is the whole space. For each t > 0, 1 − T(t) is injective (its symbol
vanishes only on a null set) but not bounded below (the symbol tends to 0 at 2πk/t), so its range is not closed.

**"For one t" matters only in the hypothesis.** One t suffices for the conclusion, but closedness for one t does not give
it for all t. On ℓ²(ℤ) let Ae_n = 2πi n e_n. Then 1 − T(1) = 0 has closed range. For irrational t the numbers
1 − e^{2πi n t}, n ≠ 0, are nonzero and accumulate at 0, so rg(1 − T(t)) is not closed.

## Not claimed

No novelty for any statement here, including the short proof. Król's theorem for k ≥ 2 was not checked, and his method
was not compared with the proof above.

## Searches

- Reached: arXiv, OpenAlex (works citing the list and works citing Król), Crossref, Zenodo API, general web search.
- Not reached: full text of Król 2011 (closed access). Elkoutri–Taoudi, IJMMS 2003 (server returned an HTML page, then
  503). Latushkin–Tomilov, Illinois J. Math. (bot-block page at Project Euclid, stopped there). zbMATH Open (the one
  title query returned no entry). Hexagon was not searched, because the question was already settled.
- Correction for `scout5/TARGETS.md`, entry 11, whose pre-check found nothing on Zenodo: Problem 25 belongs under
  "Do not assign".
