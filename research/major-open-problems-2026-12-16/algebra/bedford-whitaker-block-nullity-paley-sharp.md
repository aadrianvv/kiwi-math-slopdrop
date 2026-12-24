# The Bedford–Whitaker block-nullity statement is false even for positive semidefinite matrices

[Bedford and Whitaker, BCC16.22 (DM335), printed p. 39](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=39) (1997) ask whether their \(t\times t\) block matrix \(X=(B_{ij})\), with blocks of size \(n\times n\), always has nullity \(t-1\). The conditions are \(B_{ii}=nI_n\); for \(i\ne j\), the diagonal entries of \(B_{ij}\) are 1, its other entries are 0, 1 or 2, all row and column sums are \(n\), and \(B_{ji}=B_{ij}^{\mathsf T}\) and \(B_{ij}+B_{ji}=2J_n\), where \(J_n\) is the all-ones matrix.

**Theorem.** For every prime power \(q\equiv3\pmod4\) there is an admissible positive semidefinite matrix with \(n=t=q\) and
\[
 \operatorname{null}X=(q-1)+\frac{(q-1)^2}{2}.
\tag{1}
\]
In particular \(n=t=3\) gives nullity 4 rather than 2. More generally every admissible \(X\) satisfies
\[
 \operatorname{rank}X\ \ge\ 1+\frac{nt(n-1)}{n+t-1}.
\tag{2}
\]
Consequently the limsup of the maximum nullity fraction among admissible square-block-array matrices (\(t=n\)) is exactly \(1/2\); this remains true if the full matrix must be positive semidefinite. No claim is made of the maximum at each fixed \(n\).

## 1. The Paley tensor

Index the rows and columns of the real matrix \(S\) by \(\mathbb F_q\), and put \(S_{ij}=\chi(j-i)\) for the quadratic character with \(\chi(0)=0\). This is the classical Paley skew tournament matrix. In particular it is skew-symmetric because \(\chi(-1)=-1\), and \(S\mathbf1=0\). The character identity
\(\sum_x\chi(x-i)\chi(x-j)=-1\) for \(i\ne j\) follows by substituting \(z=(x-i)/(x-j)\) for \(x\ne j\), which bijects onto the residues other than 1, and using \(\chi((x-j)^2)=1\). For \(i=j\) the sum is \(q-1\). Hence \(SS^{\mathsf T}=qI-J_q\) and \(S^2=J_q-qI\). (See also [Cameron’s notes on Paley and skew conference matrices, §4](https://webspace.maths.qmul.ac.uk/p.j.cameron/csgnotes/conftalk.pdf#page=5).)

Set
\[
 B_{ii}=qI_q,\qquad B_{ij}=J_q+S_{ij}S\quad(i\ne j).
\]
The zero diagonal and the \(0,\pm1\) entries of \(S\) give exactly the required entry restrictions, and its row and column sums give those of \(B_{ij}\). Skew symmetry of both \(S\) and its indexed coefficients gives \(B_{ji}=B_{ij}^{\mathsf T}\) and \(B_{ij}+B_{ji}=2J_q\). Thus
\[
 X=qI_{q^2}+(J_q-I_q)\otimes J_q+S\otimes S.
\]

On vectors constant within each block, \(X=qJ_q\) in block coordinates and contributes nullity \(q-1\). On the orthogonal complement, the second tensor term vanishes. On \(\mathbf1^\perp\), \(S^2=-qI\), so \(S\) has eigenvalues \(+i\sqrt q\) and \(-i\sqrt q\), each of multiplicity \((q-1)/2\). The other eigenvalue of the first tensor factor \(S\), on the constant line, is zero. Thus on the block-zero-sum subspace, \(qI+S\otimes S\) has only the eigenvalues \(q,0,2q\); the zero eigenvalues correspond to the two equal-sign pairs of nonzero imaginary eigenvalues. Their multiplicity is \(2[(q-1)/2]^2\), proving (1) and positive semidefiniteness. For example at \(q=3\) one may use
\[
 S=\begin{pmatrix}0&1&-1\\-1&0&1\\1&-1&0\end{pmatrix}.
\]

## 2. Uniform bound and sharp fraction

For an arbitrary admissible \(X\), define \(S_{ij}=B_{ij}-J_n\) for \(i\ne j\). Each \(S_{ij}\) is skew-symmetric, with zero diagonal and off-diagonal entries in \(\{-1,0,1\}\), and annihilates the constant vector. Thus on the \(t\)-dimensional space of blockwise constants \(X\) is \(nJ_t\), of rank one. On its orthogonal complement the restriction \(A\) is symmetric with diagonal blocks \(nI_{n-1}\) and off-diagonal blocks the restrictions of \(S_{ij}\) to \(\mathbf1^\perp\). Because these off-diagonal blocks also have zero action on the constant line, their squared Hilbert–Schmidt norms are at most \(n(n-1)\), the bound obtained by adding the squared original entries. It follows that
\[
 \operatorname{tr}A=nt(n-1),\qquad
 \operatorname{tr}(A^2)\le n^2t(n-1)+t(t-1)n(n-1)
                      =nt(n-1)(n+t-1).
\]
If \(n=1\), (2) is immediate; otherwise Cauchy–Schwarz on the nonzero real eigenvalues implies \(\operatorname{rank} A\ge(\operatorname{tr}A)^2/\operatorname{tr}(A^2)\). Adding the constant-sector rank gives (2), without any semidefiniteness assumption. When \(t=n\), (2) bounds the maximum nullity fraction in upper limit by \(1/2\). Taking \(q=3^{2j+1}\) in (1) realizes the matching fraction even within the positive semidefinite class.

As a small boundary check, if \(t=2\) the off-diagonal perturbation on the zero-sum sector has norm at most \(n-1<n\) by the row and column absolute sums of \(S_{12}\); hence the original nullity \(1\) holds in that case. If \(n\le2\), every such skew zero-row-sum block vanishes, so the original \(t-1\) also holds. Thus the \(3\)-by-\(3\) block array of blocks of size \(3\) is smallest in both nontrivial parameters.

The quadratic-character matrix is classical; the application is to the literal Bedford–Whitaker blocks, together with a sharp leading-order obstruction. Searches by problem number, author names, block conditions and Paley tensor did not locate an exact prior counterexample or rank bound.