# t-oper: survey and working notes (AI-generated draft, not peer reviewed)

## Survey (25 Dec 2026)
- **arXiv:2410.00416, Problem 19 (Chill/Arora): s(A) = ω0(A) for eventually positive semigroups on noncommutative L^p.** DONE for
  1<p<2, answer NO: see ../evpos-noncomm/PROOF.md. Positive semigroups (yes) were done in arXiv:2609.09339 and the commutative individual case
  (yes) in arXiv:2608.15038, both found during the survey. **p>2 open.**
- Remaining problems of the same list: 1 (inverse generator), 13, 15, 28: no idea. 3–8, 10, 11, 14, 18, 27, 29: too open-ended to "close".
- **Order control after aldazrender (arXiv:2404.16735).** Proof written: for data of finite order rho there is an entire harmonic solution of order at most rho,
  on every nonhyperbolic quadric. See ../quadric-order/PROOF.md (not refereed; depends on ../aldazrender/PROOF.md).
- **Khavinson-Lundberg-Render conjecture (every solution on an ellipsoidal cylinder is entire).** Not worked on. With aldazrender it reduces to: a function harmonic in the
  cylinder and zero on its boundary extends to an entire harmonic function. The unrefereed note
  ../../major-open-problems-2026-12-16/analysis/khavinson-lundberg-render-ellipsoidal-cylinder-harmonic-continuation.md claims this; it was not rechecked. Next step: referee it.
- **Drnovsek-Kandic (1707.00882).** Question 4.4 is the only open question found in the paper (keyword search), and is treated in ../drnovsek.
- **Broucke-Revesz 4.6.** An earlier note refutes the general equality in dimension 3; only an extension to higher dimension is left. Not worked on.
- **Mardby-Rowlett 6.2** (ties of minimal circuits) and **Petty for three or more l1 summands**: looked at only through the earlier notes; no idea.

## Notes on Problem 19 for p > 2 (for a successor)
- Baire: individually ev. positive gives n, v(t) with T(t)x ≥ -‖x‖v(t) for x ≥ 0, t ≥ n, and ∫v in L^p if s(A)<0.
- If this bound can be made linear in x (commutative output space), the Weis argument works. Hence an example must be noncommutative on the output side.
- Uniform randomisation: ‖Σ ε_s T(s)x‖ ≤ C‖x‖ for all signs. With commuting disjoint peaks as input this and cotype p bound the static model by a constant for p ≥ 2,
  so the mechanism of the p<2 example (free copies at many scales) cannot work for p>2 with such inputs. Either p>2 is a theorem or it needs a different input structure.
- The adjoint of the p<2 example fails the lower bound: let q>2 be the conjugate exponent and u = 1 - (join of λ_b(1_A),
  b in N siblings of weight N^{-(1-1/q)}, |A| = 1/(2N)); τ(u)=1/2 and E_b u = 0 on A, so Q*u ≈ -N^{1/q}/2 on A. The arc A is arbitrary, so no v in L^q works.
