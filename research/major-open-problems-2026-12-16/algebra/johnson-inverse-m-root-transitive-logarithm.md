# Ordinary inverse-M roots: transitive logarithms and the exact tail of orders

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

An inverse \(M\)-matrix is an invertible entrywise nonnegative matrix whose inverse has nonpositive off-diagonal entries. A Metzler matrix is a real matrix with nonnegative off-diagonal entries. All powers in this note are **ordinary matrix powers**, not entrywise powers.

**Theorem.** For a real square matrix \(A\), the following are equivalent:
1. \(A\) has an inverse \(M\)-matrix root of some positive integer order.
2. \(A=\exp Q\) for a real Metzler matrix \(Q\) with
   \[
     Q_{ij}>0\quad\Longleftrightarrow\quad A_{ij}>0\qquad(i\ne j).
     \tag{1}
   \]
3. \(A\) has an inverse \(M\)-matrix root at every sufficiently large integer order.

Moreover, if an order \(m\) is possible, so are **all** integer orders \(k\ge m\), not just multiples of \(m\). Thus the set of such orders is empty or an integer tail. In (2) the directed graph of \(Q\) is transitively closed, and equivalently one may ask for a Metzler logarithm whose directed graph is transitively closed even without first knowing \(A\)'s support. In particular, for irreducible \(A\), the criterion is a logarithm with strictly positive off-diagonals, not merely a Metzler logarithm. Reducible matrices, repeated eigenvalues and nonprimary logarithms are allowed; there is no assertion that the principal logarithm of \(A\) must work.

**Prior and exact scope.** [C. R. Johnson, *Inverse M-matrices* (1982)](https://www.sciencedirect.com/science/article/pii/0024379582902385) asked about nonnegative matrices that have nonnegative roots of all orders and whether they must have an inverse-M root. The question is also printed in [Johnson–Smith–Tsatsomeros, *Matrix Positivity* (2020), Question 5.8.3](https://doi.org/10.1017/9781108778619.006). [Van-Brunt (2018), arXiv:1709.09561v2, Theorems 1–2, p. 6 and the 2022 erratum](https://arxiv.org/pdf/1709.09561#page=6) identifies the nonsingular infinitely divisible class as the exponentials of Metzler matrices and the nonsingular part of the closure of the powers of inverse M-matrices. He gives the ordinary strict-off-diagonal sufficient condition for an inverse-M root and explicitly states that some infinitely divisible matrices have no such root. The original negative answer, dense-log sufficiency and closure theorem are not new. Here the advance is an exact support-matching criterion for the powers themselves, not just their closure, including necessity and all reducible patterns, together with the exact shape and arbitrarily large possible threshold of admissible orders. The power-series facts about principal roots of \(M\)-matrices are classical (Johnson 1982 Theorem 11; *Matrix Positivity*, Theorems 5.8.1 and 5.14.4).

Van-Brunt’s Lemma 4 and Corollary 1 already give the zero-support/transitivity ingredient. The final two-dimensional special case is also known, as reported in [Fallat–Mondal, Theorem 1.6](https://arxiv.org/abs/2609.09252).

## 1. Graph saturation under a logarithm

We use the elementary graph fact that if \(P\) is entrywise nonnegative, then \((P^j)_{uv}>0\) holds exactly when a length-\(j\) directed walk with positive edge weights connects \(u\) to \(v\). Choose any \(d\) so that \(Q+dI\ge0\) entrywise. Since
\[
 \exp(tQ)=e^{-td}\sum_{j\ge0}\frac{t^j}{j!}(Q+dI)^j\qquad(t>0),
\]
the off-diagonal support of \(\exp(tQ)\) is exactly the transitive closure of the off-diagonal support of \(Q\). Diagonal loops do not affect off-diagonal reachability. If there is no such walk from \(i\) to \(j\), then \((Q^k)_{ij}=0\) for all \(k\ge1\) as well; this follows either by expanding in \(Q+dI\) or directly by the possible indices in a matrix product, regardless of the sign on the diagonal.

Suppose \(A=B^m\) with \(B\) inverse M. Write \(B^{-1}=a(I-P)\), \(a>0\), \(P\ge0\), \(\rho(P)<1\). The convergent matrix logarithm series gives
\[
  Q=-m\log a\, I+m\sum_{j\ge1}P^j/j,\qquad \exp Q=B^m=A .
\]
Convergence when \(\rho(P)<1\), without \(\|P\|<1\), follows from the usual power-series functional calculus or from Jordan form and a geometric bound on powers. The off-diagonal support of \(Q\) is the transitive closure of that of \(P\); the same is true of \(A=a^{-m}(I-P)^{-m}\), since all coefficients of \((1-z)^{-m}\) are strictly positive. Thus (1) holds.

Conversely, suppose (2). The Metzler property gives \(B_k=\exp(Q/k)\ge0\) entrywise, and \(B_k^k=A\). For \(i\ne j\) with \(A_{ij}>0\),
\[
 (B_k^{-1})_{ij}=(\exp(-Q/k))_{ij}=-Q_{ij}/k+O_Q(k^{-2})<0
\]
for sufficiently large \(k\), simultaneously over finitely many entries. Where \(A_{ij}=0\), there are no directed paths, so the same entry is identically zero at every \(k\) by the graph fact. Hence \(B_k\) is inverse M for every sufficiently large \(k\). The other implication is immediate.

## 2. Exact tail and no dimension-only root-order bound

If \(A=B^m\) as above and \(k\ge m\), choose the **principal power of this particular \(B\)** with exponent \(\theta=m/k\), not of \(A\). Then its inverse has the binomial representation
\[
  (B^\theta)^{-1}=a^\theta(I-P)^\theta
  =a^\theta\left(I-\sum_{j\ge1}\gamma_j(\theta)P^j\right),
  \qquad 0<\theta\le1,\quad\gamma_j(\theta)\ge0 .
\]
The inverse of this matrix is \(B^\theta=a^{-\theta}(I-P)^{-\theta}\ge0\) by its positive-coefficient binomial series; the matrix itself is a nonsingular Z-matrix. Consequently \(B^\theta\) is inverse M and \((B^\theta)^k=B^m=A\). This proves the integer tail, without any branch change on \(A\).

For an explicit three-dimensional calibration, let \(N_\epsilon=E_{12}+E_{23}+\epsilon E_{13}\), \(\epsilon\ge0\), and \(A_\epsilon=\exp N_\epsilon\). This has nonnegative roots at every order, as \(N_\epsilon\) is Metzler. Its unique real logarithm is \(N_\epsilon\): any real logarithm commutes with \(A_\epsilon\), hence with the polynomial \(N_\epsilon=(A_\epsilon-I)-(A_\epsilon-I)^2/2\); the centralizer of the single nilpotent Jordan block consists of polynomials in that block. Its real constant eigenvalue must exponentiate to \(1\), hence is \(0\); exponential and logarithm are mutually inverse on the resulting unipotent/nilpotent polynomials. Likewise, any inverse-M \(k\)-th root commutes with \(N_\epsilon\) and has a real positive constant eigenvalue, which must be \(1\), so it equals \(\exp(N_\epsilon/k)\). The inverse of this candidate is
\[
 I-\frac{E_{12}+E_{23}}k+\left(\frac1{2k^2}-\frac{\epsilon}{k}\right)E_{13}.
\]
Thus for \(\epsilon>0\) the exact set of orders is \(k\ge \lceil 1/(2\epsilon)\rceil\); for \(\epsilon=0\) it is empty. This particular example also illustrates the prior negative existence answer. In dimension two, by contrast, a Metzler logarithm has no indirect off-diagonal reachability, so every nonsingular nonnegative matrix with nonnegative roots of all orders is already inverse M: its determinant is positive by the square-root assumption and the explicit two-by-two inverse has the required sign.
