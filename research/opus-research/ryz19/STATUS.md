# Ryabogin–Yaskin–Zvavitch, Questions 19 and 20 — working status

*AI-generated research draft. Not peer reviewed.*

**Source.** [RYZ survey, p. 9](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=9), opened 23 Dec 2026. Verbatim:

> "In particular, is the following true? Question 17. […] Such questions are directly related to questions about t-sections, mentioned before.
> Question 18. Let K be convex body in Rⁿ containing the Euclidean ball of radius t > 0 in its interior. Suppose that the sections K ∩ {ξ^⊥ + tξ} are (n−1)-dimensional centrally symmetric bodies for all ξ ∈ S^{n−1}. Is it true that K is origin symmetric? Is it an ellipsoid?
> Question 19. Let K be convex body in Rⁿ containing the Euclidean ball of radius t > 0 in its interior. Suppose that A_{K,ξ}(t) = A_{K,ξ}(−t) for every ξ ∈ S^{n−1}. Is K origin symmetric?
> As one can check, the latter question is equivalent to the following question about slabs.
> Question 20. Let K be a convex body in Rⁿ containing the Euclidean ball of radius t > 0 in its interior. Suppose that vol_n(K ∩ {x : |⟨x,ξ⟩| ≤ t}) = max_{a∈R} vol_n(K ∩ {x : −t+a ≤ ⟨x,ξ⟩ ≤ t+a}) for all ξ ∈ S^{n−1}. Does this imply that K is origin symmetric?"

**State: proof in progress (negative answer expected).** Literature: no answer to Q19 found (arXiv, OpenAlex, Zenodo, web, web restricted to hexagonmath.org).

## Plan (route found 23 Dec)
1. It suffices to find a non-symmetric K with A_{K,ξ}(t)=E(ξ), E EVEN and otherwise free. No parity splitting is needed.
2. Linearisation at the ball: degree-l harmonics are multiplied by const·Z_l(h), h=t (normalised Gegenbauer). At h²=3/(n+2): Z_3(h)=0.
   3-adic argument (n divisible by 3): Z_l(h)≠0 for every other l. Angle a0=arccos h irrational multiple of π (Niven).
3. Work with bodies of revolution, meridian parametrised so that every chord at distance t joins γ(x−a0), γ(x+a0) (a0 FIXED).
   Then the derivative of the section function is an operator with kernel b(x,u) on the fixed sphere section {ω·ν=h}; symbol calculus to order k^{-2}:
   it is conjugate to diag(d_k)+O(εk^{-2}), d_k depending on K only through ONE number κ(K).
4. Prescribe κ(K)=κ_ball+εb by using two extra even modes in E. b chosen once (measure argument), so no parameter excision during Newton.
5. Newton iteration on analytic strips from a formal solution of high order in ε.
