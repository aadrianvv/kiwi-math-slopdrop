# Maz'ya §6.8 (Riccati equation, boundary singularity): status

AI-generated research draft, not peer reviewed.

**Verdict: SOLVED, subject to refereeing.** Full statement and proof: `PROOF.md`. Exploratory checks: `check.py`.

- Hypotheses match the printed text: α, β smooth and positive on the closed domain (overline seen in the page image of p. 28).
- Proved: every classical solution is 0 or exactly one u_C, C in R, with u_C = κ log(1/r) + φ(θ) + C + o(1) non-tangentially,
  (1+κα(O))(1+κβ(O)) = 4; the family is strictly ordered and is parametrised by u(p) in (0,∞) for any fixed p in Ω.
- Not claimed: degenerate coefficients at O (false there, Zeraoulia 2026), a rate, a uniform expansion in the boundary layers.
- The earlier notes of the repository are not used and their existence/uniform-profile proofs were not refereed here.
- Dead ends avoided: comparison with exp(λu), λ = min or max, never gives the sharp edge rate 1/A_22(O), and the edge drift 2/θ is
  exactly critical, so crude bounds cannot be bootstrapped linearly; the fix is the barrier in Lemma 4 (singular profiles at the box corners).
- Next step: an independent referee, starting with the points listed in §9 of PROOF.md.
