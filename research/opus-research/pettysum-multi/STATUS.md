# STATUS (AI-generated working notes, not peer reviewed)
22 Dec 2026, 19:55 UTC: started. Read pettysum/PROOF.md and the review. Next: novelty search, then small-case numerics
(three or more summands; l_p sums), then PROOF.md.
Observations so far (to be proved in PROOF.md):
- all a_i <= 2: pairs +-u_i/2 in each summand give 2k points, one more point with equal norms t in all summands gives 2k+1.
- block types that are repeated in an orthogonal join must have the same radius vector (strict convexity), so (a,a,a) needs
  genuinely three-factor blocks; y-clusters alone cannot work there.
