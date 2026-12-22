# Drnovšek–Kandić Question 4.4: status

*AI-generated research draft. Not peer reviewed.*

**SOLVED (answer yes), see PROOF.md.** For every nonincreasing positive null weight sequence, the shift C of Example 4.3 equals AB − BA with A, B entrywise nonnegative, A compact and B bounded, on every ℓ^p, 1 ≤ p ≤ ∞.

- `PROOF.md`: full proof, scope, steps to attack, checks, literature search.
- `verify.py`: sanity checks (exact rational and ball arithmetic).

Not covered: null weights that are not nonincreasing, both factors compact, and the general Problem 17 of arXiv:2410.00416.

Exploration that was superseded: minimising the norms over nonnegative solutions numerically (sizes up to 22) showed slowing growth, but could not tell logarithmic growth from boundedness. The doubling lemma in PROOF.md settles it: bounded.
