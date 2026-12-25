# Referee report on `mazya36/PROOF.md` (Maz'ya's Problem 36, §5.15)

*AI-generated review, 25 December 2026. Not a human expert review. The reviewed folder was not edited.*

## Summary

| Claim | Correctness |
|---|---|
| 1. Property (positive lim inf of difference quotients) ⇔ limsup I(r) < ∞ | **Correct** |
| 2. "I converges" is sufficient, not necessary; ϕ = −\|ξ\|/log(1/\|ξ\|) | **Correct** as mathematics; whether it "corrects" the list depends on the reading of (5.15), see B1 |
| 3. Derivative finite positive / +∞ / 0 ⇔ I converges / → −∞ / → +∞ | **Correct** |
| 4. v(te_n)/t = (C+o(1)) exp(−(2/\|S^{n−1}\|) I(t)), with the independent proof of §§2–5 | **Correct**; no gap found, constant confirmed in four ways |

**Novelty: immediate corollary of the cited formula.** The deduction itself was not found in print, but nearly identical criteria are, and three of them are not cited in the text (A2–A4).
The text should not be presented as "an open problem solved". A fair label is: "the exercise Maz'ya set, carried out by the route he names, with a self-contained proof of the case m = 1 of the Kozlov–Maz'ya formula". The header "Verdict: SOLVED" needs that qualification next to it.

## A. Novelty

**A1. What the list says (read in the author's copy, p. 20).** The quotation in PROOF.md is accurate. The list adds that (5.15) "is much weaker than the Dini condition ... which previously appeared in the same context (see [2])", [2] being Alvarado–Brigham–Maz'ya–Mitrea–Ziadé,
and the Remark: "One possible approach is to use the asymptotic formula for harmonic functions near the Lipschitz boundary established in [30]", [30] being Kozlov–Maz'ya, Ann. Mat. Pura Appl. 184 (2005), 185–213. The problem starts with "Prove that"; its author knew the answer and the route.

**A2. The formula is in print with the right constant.** Maz'ya–Shaposhnikova, arXiv:1010.0480, §4.1, displays, for (−Δ)^m and ∫κ²dρ/ρ < ∞,
u ~ C(x_n−ϕ(x′))^m exp(−m Γ(n/2)π^{−n/2} ∫_{|x|<|y′|<1} ϕ(y′)|y′|^{−n}dy′). For m = 1, Γ(n/2)π^{−n/2} = 2/|S^{n−1}|: this is (1.1). Claims 1 and 3 follow in the few lines of PROOF.md §1 (comparison on Ω∩B_ρ). Nothing in §§2–5 is needed for the answer.

**A3. The sibling criterion is explicitly stated by Kozlov and Maz'ya in 2003 (not cited in the text).** V. Kozlov, V. Maz'ya, Ann. Sc. Norm. Super. Pisa (5) 2 (2003), 551–600 ([Numdam](https://www.numdam.org/item/ASNSP_2003_5_2_3_551_0/)), pp. 552–553, for −div(A∇u) = 0 near a smooth boundary point:
"Another direct application of (4) is the following criterion. Under the condition ∫ϰ(ρ)²dρ/ρ < ∞ all solutions u are Lipschitz at the origin if and only if liminf_{r→0} ∫_{G_δ∖G_r} ℜQ dx > −∞. Needless to say, this new one-sided restriction is weaker than the classical Dini condition." The survey repeats it as (4.7)–(4.8).
- Flattening y_n = x_n − ϕ(x′) turns the present problem into theirs, with ϰ ≤ Cω. I computed Q: up to terms O(ω²)|y|^{−n} it equals n y_n (y′·∇ϕ)/(|S^{n−1}||y|^{n+2}). Integrating in y_n and then by parts in y′ gives ∫_{|y|>r}Q = c_n I(r) + const + o(1), c_n > 0.
- So "Lipschitz at O ⇔ liminf I > −∞" is their criterion transported, and claim 1 is its mirror image (lower instead of upper bound) read off the same formula (4).
- Side remark: with |S^{n−1}| in the denominator of (3), as printed, c_n = 1/|S^{n−1}|; my first-order computation (and the exactly solvable case ∆u = c|y|^{−2}u for their next formula) gives twice that if the integral is over the half-ball. This does not affect their criterion, and PROOF.md, which has 2/|S^{n−1}|, is right.

**A4. Without (5.14), all cases but one are older (not cited in the text).** For any Lipschitz ϕ put I^± = ∫ϕ^±|ξ|^{−n}dξ. The Burdzy–Carroll–Gardiner theorem, as stated in K. Hirata's Hokkaido preprint 725 (2005), Theorem A, and in T. Carroll, Ann. Acad. Sci. Fenn. Math. 27 (2002), 231–236 (Theorems B, 1, 2), says for positive harmonic v vanishing on the graph near O:
- I^+ < ∞ = I^−: v(te_n)/t → ∞;
- I^+ = ∞ > I^−: v(te_n)/t → 0;
- both finite: the limit exists and is in (0,∞).

Original sources: Burdzy, Math. Z. 192 (1986), 89–107; Burdzy–Williams (d ≥ 3, as credited by Carroll); Carroll, J. London Math. Soc. 38 (1988), 423–441; Gardiner, Bull. London Math. Soc. 23 (1991), 575–579 (these four seen only through the two papers above).
- Hence for ϕ of one sign the whole criterion is known, and **the counterexample of claim 2 is a special case** (I^+ = 0, I^− = ∞).
- What (5.14) buys is only the case I^+ = I^− = ∞, i.e. cancellation; Carroll (2002) writes of it "Little is known if both integrals are infinite". There the text's statement goes beyond this theorem; example: ϕ = |ξ|cos(log L)/L, L = log(1/|ξ|).
- For n = 2, (5.14) is the type of hypothesis in the classical Ahlfors–Warschawski strip estimates (∫θ′² < ∞), which give the same formula. This is from memory; I opened no source for it.

**A5. The normal-derivative survey.** arXiv:2206.08043 (Apushkinskaya–Nazarov), end of §3 (pp. 49–50): from the asymptotics in the **2003** paper "Apparently ... one can also deduce a condition for the fulfillment of the normal derivative lemma, which is more precise than the Dini condition". So specialists had pointed at exactly this corollary by 2022 without writing it.
The survey (§2.2) also credits Verzhbinskii–Maz'ya, Dokl. 176 (1967), with a necessary and sufficient Dini condition for a paraboloid-type domain; the text does not mention it.

**A6. Is it written down anywhere? Not found.** Searched:
- the 23 works citing the 2005 paper in OpenAlex (one is the list itself), by title;
- the 62 works citing the list in OpenAlex plus its 55 full-text hits, by title: several 2026 papers settle other items (e.g. Problem 54, polyharmonic capacity), none names §5.15 or Problem 36;
- arXiv:2410.15782 and arXiv:2609.15923 (2026), keyword search and selected passages: they cite Kozlov–Maz'ya and use the Dini condition, and do not state this criterion;
- eight general web searches, two of them aimed at 2025–2026 preprints (one naming Zenodo and preprints.org).

**Not reached:** the 2005 paper itself. The publisher answered 503, no abstract is in OpenAlex, zbMATH withholds the review text, and the Linköping record failed to load. Its last section contains further corollaries, according to the survey. Since the 2003 paper states its criterion on its second page, the 2005 paper may well contain the present one. **A human should open it before any claim of priority.**

**Answer to the novelty question.** Claim 1 is an immediate corollary of the cited formula. In print as a problem it was open only in the sense that nobody had, as far as I found, published the deduction. The part with some independent value is the short elementary proof of (1.1) for the Laplacian (slope function, three-annulus lemma, measure replacement), as an alternative to the operator-theoretic proof. I cannot certify that this proof is new.

## B. Correctness

**B1. Meaning of (5.15).** Three readings, all decided by (1.1):
- (a) *"Bounded above"*, property = positive lim inf: exactly claim 1.
- (b) *Literal*: "the improper integral [lim I(r)] is < ∞", so the limit exists in [−∞,∞). This matches the property read strictly as "the derivative exists in (0,+∞]". Necessity is (1.1) for functions vanishing near O. Sufficiency for general u (sketch, mine): represent u − u(O) in Ω∩B_ρ by its boundary measure. The densities of the kernel divided by t converge by (1.1);
  if the limit density has infinite integral or I → −∞, Fatou (or comparison) gives +∞; otherwise boundary Harnack gives domination and the limit is finite. Under this reading the printed statement is literally true and claim 2 does **not** contradict it.
- (c) *"Converges to a finite number"*: sufficient but not necessary (claim 2).

The value +∞ must count as "strictly positive": already in the half-space with boundary data |x′| near O the derivative is +∞. The wording "< ∞" (not "converges") and the one-sided condition of the 2003 paper both favour (a) or (b). So the list was very probably not wrong. The text's heading "with the meaning of (5.15) made precise" is fair; "Maz'ya's condition is not necessary" would not be. I recommend adding (b) to the text.

**B2. Reduction (§1).** Correct.
- Part 1: compactly supported g on ∂B_ρ∩Ω, the strong maximum principle on supp g and v → 0 on the graph make the comparison legitimate even if u is not continuous on ∂Ω∖{O}.
- Part 2: ∂Ω has graph portions outside a smaller ball, so the bounded solution is non-trivial; it vanishes near O, so (1.1) applies.
- Oscillating I: if limsup I < ∞ and I has no limit, the quotient oscillates between positive bounds or is unbounded, and D(u) > 0 holds; if limsup I = ∞, D = 0 along a sequence even when liminf I < ∞. Both directions hold.

**B3. Counterexample.** ω(r) = (1+o(1))/log(1/r), and ∫dr/(r log²(1/r)) = ∫du/u² converges: **yes**, (5.14) holds. I(r) = −|S^{n−2}| log log(1/r) + O(1) → −∞, and the derivative grows like (log(1/t))^{2|S^{n−2}|/|S^{n−1}|}. For n = 2 this is (log(1/t))^{2/π}, which agrees with the strip of width π + 2/u. Also covered by A4.

**B4. Slope function (§2).** Rederived: Δ(x_nψ) = x_n(ψ″+(n+1)ψ′/r); κr^{n+1}s′ = F with the right sign; |F| ≤ Cr^nωs; hence (2.3). m(r) ≥ cv(re_n) holds because the negative part of the integrand is O(ω). The bound for μ(B_r) needs only the cutoff test, not Caccioppoli. All correct.

**B5. Lemma 1 (flagged).** Correct.
- (a) Near p, Ω lies inside the cone of slope ω̄ (valid as |y′| < 4Λ), λ ≥ 1−Cω̄, and boundary Harnack gives v ≤ C(Λ)d^{1−Cω̄}. Because ω̄^{−Cω̄} → 1 there is no logarithmic loss. The gradient bound follows by interior estimates.
- (b) H ⊂ Ω, and the radii |y| on the spherical parts lie within factor 2 of Λ^{±1}, as E requires.
- (c) Where ρθ_n ≥ 2ω_1 = 12Λω̄ the segment stays at height ≥ ρθ_n/2 above ∂Ω, so the difference is ≤ C(Λ)ω̄θ_n^{−Cω̄}, integrable; the rest has measure O(ω̄). The part θ_n < 0 contributes O(ω̄²).
- (d) The factors are Λ^{−2}·ΛE(Λ) and Λ^{−n}·Λ^{−1}E(Λ^{−1}), both ≤ Λ^{−1}(…), with constants depending on n only; so Λ can be fixed first and ω̄ made small afterwards. The order of quantifiers is right.

**B6. Corollary 2.** The constants 7/8 and 11/16 and the sup argument are right (the recursion is used for k ≥ 1, h_0 ≥ e_0 at the end point, e bounded). ℓ² follows from Young's inequality.

**B7. Lemma 3 (flagged).** Correct. ∫Ψdμ = −∫∇v·∇Ψ uses v ∈ H¹ with zero extension; w + s_jϕ vanishes on ∂Ω; Caccioppoli gives (E_j+ω_j)s_jt_j^{n/2}; the second factor ω_j comes from |∇Ψ| ≤ CAω_j. The product ω_j(E_j+ω_j) is summable.

**B8. Bookkeeping (§5, flagged).** Correct.
- W_ρ bounds, the part |x| < ρ = O(ω(ρ)), and independence of ρ for |x| > ρ all check; only boundedly many dyadic terms near ρ change with ρ, and they tend to 0.
- Replacing s_j by s(|x′|) costs relative O(ω_j) on a term of size O(ω_j), so O(ω_j²).
- The kernel (t/τ)^{n−1/2} is recovered by exchanging the integrals, and the Schur bound applies. The error series converge absolutely, so they give const + o(1), not merely O(1); this is what the "limit exists" part of claim 3 needs.

**B9. Constant 2/|S^{n−1}|.** Four checks.
- Hadamard/first order: v = x_n − P[ϕ], and the normal derivative of the Poisson extension at 0 is (2/|S^{n−1}|)∫ϕ|y|^{−n} for ϕ vanishing near 0, any n.
- Planar angle, as in the text: 2ε/π.
- Circular cone ϕ = c|ξ|, n = 3: P_λ(sin c) = 0 gives λ − 1 = c + O(c²), and 2|S¹|/|S²| = 1.
- ϕ = c|ξ|^{1+α}: I converges, the derivative is finite and positive, as Hopf–Oleinik in C^{1,α} domains requires.

**B10. Numerical test (non-rigorous).** Finite differences in the half-strip for n = 2, ϕ = |ξ|a cos(b log L)/L, L = log(1/|ξ|) from 3 to 200. Here log(v/t) + I/π should tend to a constant.
- For the oscillating case a = 1, b = 4, I moves over [0, 0.97] while the sum stays within [−0.029, −0.013] for L ≥ 10. For a = 0 (flat boundary, exact value 0) the discretisation drift alone reaches 0.021.
- For a = ±1, b = 0, I reaches ±8.2 and the sum varies by about 0.03 for L ≥ 10.
- Refining the grid reduces the drift. Consistent with (1.1), sign and constant included.

Script: `numerical_check.py` (numpy, scipy; no arguments; under five minutes).

## Requested changes to PROOF.md (none affects the mathematics)

1. Cite the 2003 Annali SNS paper and its criterion (A3), the Burdzy–Carroll–Gardiner theorem (A4) and Verzhbinskii–Maz'ya 1967; say that the example in claim 2 falls under A4.
2. Correct "We found no place where the corollary is drawn" by adding that the mirror criterion for variable coefficients is stated in print.
3. The survey's "apparently" refers to the 2003 paper; the text's wording ("related Kozlov–Maz'ya asymptotics for variable coefficients") is right but gives no reference.
4. Add reading (b) of (5.15), and avoid any suggestion that the list's statement is wrong.
5. State next to the verdict that the answer is a corollary of a published formula by the route the list suggests.

## Not checked

- The 2005 paper (not reached); the proofs in the 2003 paper (only the introduction was read); the originals of Burdzy, Burdzy–Williams, Carroll 1988, Gardiner and Verzhbinskii–Maz'ya.
- The cited standard facts (Carleson, boundary Harnack, cap eigenvalue) were taken as known.
- hexagonmath.org was not queried; MathSciNet was not available.
- The sufficiency argument for reading (b) in B1 is a sketch.
