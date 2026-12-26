# Integer dynamic programme for the square-class centralizer bound

This is a numerical diagnostic for the finite staircase Specht proof, not a closed Lean degree.

For a cycle partition λ of n let z_λ=∏_j j^{m_j} m_j!. For a uniform permutation g, E[z_{type(g²)}]=Σ_λ z_{type(g²)}/z_λ. Group this sum by output cycle length j. Squaring fixes each odd-length j-cycle and turns each original 2j-cycle into two j-cycles. If a and b are the respective counts (a=0 for even j), the local ratio is

  j^{a+2b}(a+2b)! / (j^a a! (2j)^b b!)
  = binom(a+2b,2b)(2b−1)!! j^b.

Every original cycle is assigned to exactly one output length, so the coefficient of x^n in the product of these finite local generating functions gives the expectation. All calculations are integers. The number I_n of involutions is Σ_b binom(n,2b)(2b−1)!!. If χ is a source character of dimension d and N=n!, then the column orthogonality bound |χ(g²)|²≤z_{type(g²)} and the identity value d give

  Σ_g |χ(g²)|² ≤ N(E[z_{type(g²)}]−I_n)+d² I_n.

The script computes these bounds across degrees 26–64 and independently enumerates the cycle partitions at degree 37 to verify the coefficient formula exactly. This avoids evaluating any nonidentity source character. It does not certify target multiplicities or replace the remaining native proof.
