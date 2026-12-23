# Ryabogin–Yaskin–Zvavitch, Questions 19 and 20 — working status

*AI-generated research draft. Not peer reviewed.*

**Source.** [RYZ survey, p. 9](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=9), opened 23 Dec 2026. Verbatim:

> "In particular, is the following true? Question 17. […] Such questions are directly related to questions about t-sections, mentioned before.
> Question 18. Let K be convex body in Rⁿ containing the Euclidean ball of radius t > 0 in its interior. Suppose that the sections K ∩ {ξ^⊥ + tξ} are (n−1)-dimensional centrally symmetric bodies for all ξ ∈ S^{n−1}. Is it true that K is origin symmetric? Is it an ellipsoid?
> Question 19. Let K be convex body in Rⁿ containing the Euclidean ball of radius t > 0 in its interior. Suppose that A_{K,ξ}(t) = A_{K,ξ}(−t) for every ξ ∈ S^{n−1}. Is K origin symmetric?
> As one can check, the latter question is equivalent to the following question about slabs.
> Question 20. Let K be a convex body in Rⁿ containing the Euclidean ball of radius t > 0 in its interior. Suppose that vol_n(K ∩ {x : |⟨x,ξ⟩| ≤ t}) = max_{a∈R} vol_n(K ∩ {x : −t+a ≤ ⟨x,ξ⟩ ≤ t+a}) for all ξ ∈ S^{n−1}. Does this imply that K is origin symmetric?"

**State: DONE — see PROOF.md. Negative answer for n≡0 (mod 3) or n≡5,8 (mod 9) (so n=3, 5, 6, 8, 9, …), every t>0. Self-checked only; needs an independent referee.** Literature: no answer to Q19 found (arXiv, OpenAlex, Zenodo, web, web restricted to hexagonmath.org).

## Plan (route found 23 Dec)
1. It suffices to find a non-symmetric K with A_{K,ξ}(t)=E(ξ), E EVEN and otherwise free. No parity splitting is needed.
2. Linearisation at the ball: degree-l harmonics are multiplied by const·Z_l(h), h=t (normalised Gegenbauer). At h²=3/(n+2): Z_3(h)=0.
   3-adic argument (n divisible by 3): Z_l(h)≠0 for every other l. Angle a0=arccos h irrational multiple of π (Niven).
3. Work with bodies of revolution, meridian parametrised so that every chord at distance t joins γ(x−a0), γ(x+a0) (a0 FIXED).
   Then the derivative of the section function is an operator with kernel b(x,u) on the fixed sphere section {ω·ν=h}; symbol calculus to order k^{-2}:
   it is conjugate to diag(d_k)+O(εk^{-2}), d_k depending on K only through ONE number κ(K).
4. Prescribe κ(K)=κ_ball+εb by using two extra even modes in E. b chosen once (measure argument), so no parameter excision during Newton.
5. Newton iteration on analytic strips from a formal solution of high order in ε.

## Remarks for a successor
* Other dimensions. Theorem 1 is conditional on (R1)–(R3). For L=3: n=4 and n=10 fail (R3); n=13 fails (R2) (Z_9 vanishes too). For n≡2 (mod 9) the 3-adic argument of Lemma 2 must be refined (exact values for n=11, 20, l≤129 show no further zeros). For n≡1 (mod 3) another prime is needed. Several resonances (an odd L plus further even or odd degrees) could be treated with more auxiliary even modes; not done.
* Planar case (heuristic, unproved): K and −K give two invariant curves, with the same rotation number, of one twist-type map (determined by the chord-length function). For irrational rotation number one expects them to coincide, so a planar counterexample would need rational rotation number and two separatrix connections. This is why n=2 was abandoned. The same applies to bodies of revolution in R^4.
* The route "solve only the odd part of the equation" is worse: opposite chords x and x' are related by an involution not commuting with the translations. Prescribing an even target E avoids this.

## Literature searched (23 Dec 2026)
arXiv API (authors Yaskin, Ryabogin, Zvavitch; three abstract searches returned nothing usable), OpenAlex (two queries), Zenodo (one query, irrelevant hits), five web searches, two of them limited to hexagonmath.org/zenodo.org/arxiv.org and one to hexagonmath.org. Opened: the survey; arXiv 2612.32525, 2610.10229, 2609.10257, 2603.00002, 2605.00299 (first pages and keyword search only); Hexagon 2610.00629 (read in full). No answer to Question 19 found.
Not reached: the Hexagon preprint on Barker–Larman in dimension 3 (seen only in a search summary: resonance of degree 2 at t=1/√3); the list of works citing the survey; zbMATH; Makai–Martini–Ódor (Mathematika 2000); the original Baker–Wüstholz paper (quoted through Stewart's lecture notes).
