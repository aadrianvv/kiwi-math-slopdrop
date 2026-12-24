# The critical Poisson correction in the fixed-characteristic clique-extension census

Research proof, 18 December 2026. Not externally refereed. Companion to the fixed-characteristic census in the Nelson–Redlin–van der Pol clique setting, not a separate answer to their all-extension asymptotic.

Let \(p\) be a fixed odd prime, \(B_n=\{0,1\}^n\subset\mathbb F_p^n\), and let \(F_{n,r}^{(p)}\) be the number of \(r\)-dimensional subspaces spanned by their Boolean points. In the accompanying census this equals the number of labeled rank-\(n\) single-element extensions of \(M(K_{n+1})\) representable over characteristic \(p\) with Boolean-zero rank \(r\), allowing any extension field. Define
\[
 \lambda_n=2^n p^{r-n}.
\]

**Theorem.** For any \(0\le r\le n\) with \(\lambda_n=O(1)\),
\[
 F_{n,r}^{(p)}=\big(e^{-\lambda_n}+o(1)\big)\frac{2^{nr}}{r!}.               \tag{1}
\]
If \(X\in\mathbb F_p^{r\times n}\) has independent uniformly Boolean entries, set \(M=|\operatorname{rowspan} X\cap B_n|-r-1\) on the full-rank event and \(M=0\) otherwise. For \(\lambda_n\to\lambda\in[0,\infty)\), \(M\) converges in law to \(\operatorname{Poisson}(\lambda)\). This is the number of points beyond the planted rows and zero, not the Boolean intersection size of a Haar-uniform finite-field subspace. The critical location is \(r=(1-\log_p 2)n+O(1)\) when \(\lambda_n\) is bounded away from zero as well as infinity. Formula (1) also includes the entire subcritical side \(\lambda_n\to0\).

## 1. One-column facts and the planted rank

For \(b\in\mathbb F_p^r\), \(bX\) has iid coordinates. If \(b\ne0\), the probability that one coordinate is zero is at most \(1/2\) by conditioning on all but one active bit. If \(b\notin\{0,e_1,\ldots,e_r\}\), the probability that one coordinate belongs to \(\{0,1\}\) is at most \(3/4\): support one with coefficient other than 1 gives \(1/2\), and support at least two gives at most three successes among the four outcomes of two active bits because there are at least three distinct sums in odd characteristic. For \(s\) active bits, all nontrivial Fourier coefficients have absolute value at most \(\theta^s\), \(\theta=\cos(\pi/p)<1\), by multiplying the individual coefficients.

Fix any constant \(C_p\) large enough that \(\theta^{C_p\log n}\le n^{-3}\). Union bounds over the \(\exp(O_p((\log n)^2))\) vectors of support at most \(C_p\log n\) and over all other coefficient vectors show
\[
 \begin{split}
 \mathbb P\{\operatorname{rank}X<r\}
 &\le \exp(O_p((\log n)^2))2^{-n}+p^r(p^{-1}+n^{-3})^n=o(1),\\
 \mathbb P\{bX\in B_n\text{ for some nontrivial }b,\ \operatorname{supp}b\le C_p\log n\}
 &\le \exp(O_p((\log n)^2))(3/4)^n=o(1).                                  \tag{2}
 \end{split}
\]
Here "nontrivial" always excludes zero and the \(r\) coordinate vectors. The first bound uses \(p^{r-n}=O(2^{-n})\); \(r=0\) is trivial. Let \(\widehat M\) count all nontrivial \(b\) for which \(bX\) is Boolean, whether or not \(X\) has full rank. It equals \(M\) whenever the rank is \(r\). If \(\lambda_n\to0\), the first-moment bound for \(\widehat M\) follows by the same sparse sum and \(p^r(2/p+2n^{-3})^n=(1+o(1))\lambda_n\), so \(\widehat M=0\) with high probability. Below assume \(\lambda_n\to\lambda>0\).

## 2. Factorial moments: the multiscale sparse gate

For fixed \(k\ge1\), sum the joint probabilities over ordered \(k\)-tuples \(b_1,\ldots,b_k\) of distinct nontrivial vectors. For a coefficient relation \(a\in\mathbb F_p^k\), write \(b(a)=\sum_i a_i b_i\). Take \(D=D_{p,k}\) sufficiently large. Call the tuple generic if every nonzero \(a\) satisfies \(|\operatorname{supp}b(a)|>D\log n\). For uniformly sampled independent coefficients \(b_i\), any fixed nonzero \(a\) gives a uniform \(b(a)\) in \(\mathbb F_p^r\); there are just \(p^k-1\) such \(a\). Since \(r\) is proportional to \(n\), the number of generic admissible tuples is \((1+o(1))p^{kr}\). For a single column, Fourier inversion on \(\mathbb F_p^k\) shows that the image \((b_i\cdot X_{\cdot j})_i\) is within \(O_{p,k}(n^{-3})\) in each mass from uniform. Thus the generic tuple contribution to \(\mathbb E(\widehat M)_k\) is
\[
 (1+o(1))p^{kr}(2/p)^{kn}=(1+o(1))\lambda_n^k.                            \tag{3}
\]

For a nongeneric tuple take the \(k+2\) cutoffs \(s_j=(2k+2)^jD\log n\) for \(j=0,\ldots,k+1\), and let \(H_j\subseteq\mathbb F_p^k\) be the span of all \(a\) with \(|\operatorname{supp}b(a)|\le s_j\). Some consecutive pair has the same dimension and hence the same space \(H=H_j=H_{j+1}\). Since the tuple is nongeneric, \(H\ne0\). Choose a basis of \(H\) consisting of vectors whose images are of support at most \(s_j\), and let \(I\subseteq[r]\) be the union of their supports. Thus \(|I|\le k s_j=O_{p,k}(\log n)\), and \(b(H)\) is supported in \(I\). For every \(a\notin H\), the support outside \(I\) is at least \(s_{j+1}-ks_j>D\log n\). Therefore for one independent column, conditional on its bits on \(I\), the vector of its \(k\) evaluations is \(O_{p,k}(n^{-3})\)-close in each mass to uniform on the affine coset of \(L=H^\perp\) corresponding to those bits. Indeed outside \(I\), the vector belongs to \(L\); every nontrivial character on \(L\) is represented by some \(a\notin H\) and has the stated small Fourier coefficient.

Put \(d=\dim L<k\). Select \(d\) coordinate positions of \(\mathbb F_p^k\) for which projection is a bijection from \(L\) onto \(\mathbb F_p^d\) (e.g. a full-rank set of rows of a basis matrix of \(L\)); call them pivot positions. The corresponding projection on any translate of \(L\) is also a bijection. Each of the \(k-d\) remaining coordinates of that translate is an affine function of the pivot coordinates, with linear part fixed by \(L\), and with constant term of the form \(c\cdot U\), where \(U\) is the vector of column bits on \(I\) and \(c\) is the corresponding coefficient relation supported on \(I\). The translate meets \(\{0,1\}^k\) in at most \(2^d\) points. To attain equality its nonpivot affine functions must map the whole \(d\)-cube to \(\{0,1\}\). An affine function with at least two nonzero coefficients cannot do this, by varying the same two bits as in §1. With one nonzero coefficient the only possibilities are a copy of a pivot coordinate (coefficient 1 and constant 0) or its complement (coefficient \(-1\) and constant 1). With zero linear part the constant must itself be Boolean.

Fix any one nonpivot coordinate \(i\). If its linear part is zero, \(b_i\) is supported in \(I\) and is nontrivial, so by §1 its constant is Boolean with probability at most \(3/4\). If its linear part is a copy of a pivot \(\ell\), the relation \(c=b_i-b_\ell\) is nonzero by distinctness; its constant is 0 with probability at most \(1/2\), conditioning on one active bit. In the complement case the relation \(b_i+b_\ell\) might be zero, but then its constant cannot be 1; if nonzero the same concentration upper bound \(1/2\) holds. Every other linear part makes equality impossible. Thus with probability at least \(1/4\) the intersection loses at least one point. This includes \(d=0\). Averaging over the bits on \(I\) and using the Fourier error, the single-column probability for a nongeneric tuple of this kind is at most
\[
 p^{-d}(2^d-1/4)+O_{p,k}(n^{-3})
 \ \le\ (2/p)^d(1-c_k)
\]
for a suitable fixed \(c_k>0\) at large \(n\).

Finally, for each \(H\) and pivot choice, its \(d\) coefficient rows are arbitrary (at most \(p^{dr}\) choices). The other rows equal fixed linear combinations of these rows plus vectors supported on \(I\), because their linear dependencies vanish on \(L\) and belong to \(H\). Summing over choices of \(I\) of size \(O_{p,k}(\log n)\) and the supported corrections costs only \(\exp(O_{p,k}((\log n)^2))\); choices of \(H\), pivots and cutoffs are bounded in terms of \(p,k\). Independence across columns now bounds the total nongeneric contribution by
\[
 \exp(O_{p,k}((\log n)^2))\sum_{d=0}^{k-1}\lambda_n^d(1-c_k)^n=o(1).
\]
Together with (3), all factorial moments of \(\widehat M\) converge to \(\lambda^k\), yielding the Poisson law by the factorial-moment criterion (Poisson moments determine its law). The high-probability rank event transfers the distributional assertion to \(M\); no claim about moments after changing the random variable on exceptional rank events is needed.

## 3. The exact reciprocal basis weighting

For an \(r\)-space \(W\) spanned by its Boolean points, write \(\mathfrak b(W)\) for the number of unordered Boolean bases. Choosing the \(r\) rows of \(X\) in order gives all \(2^{nr}\) ordered Boolean matrices equally. Each full-rank \(W\) occurs exactly \(r!\mathfrak b(W)\) times. Consequently there is the exact identity
\[
 \frac{r!F_{n,r}^{(p)}}{2^{nr}}
 =\mathbb E\!\left[\frac{1_{\{\operatorname{rank}X=r\}}}{\mathfrak b(\operatorname{rowspan}X)}\right],
\]
with the integrand set to zero on failure of full rank. On the full-rank event with no extra Boolean points, \(\mathfrak b(W)=1\). On the event of an extra point, provided (2)'s sparse exception fails, that point has more than \(C_p\log n\) nonzero basis coordinates. Replacing any of these basis rows by the extra point gives a different unordered Boolean basis, so the reciprocal is \(O(1/\log n)\). The sparse exception itself has vanishing probability. Thus the displayed expectation is \(\mathbb P(M=0)+o(1)=e^{-\lambda}+o(1)\) if \(\lambda_n\to\lambda\); the case \(\lambda=0\) already follows from §1. Bounded sequences \(\lambda_n\) give the form (1) by subsequences, including rounding oscillations.

**Scope and priority.** The clique reduction belongs to the companion census, building on [Nelson–Redlin–van der Pol, Lemma 2.1 and §3.1](https://arxiv.org/pdf/2111.06585#page=3); all abstract extensions there are far more numerous. [Odlyzko (1988), theorem p. 2](https://www-users.cse.umn.edu/~odlyzko/doc/arch/random.vectors.pdf#page=2) gives a stronger old rank enumeration implication over characteristic zero: normalize one sign generator to the all-ones vector and convert the rest to Boolean rows, using full rank modulo 2 with the appended ones row to exclude complements. It does not give the odd fixed-characteristic critical law. [Mikhailov (2003)](https://doi.org/10.4213/dm200) treats points of a set in a *uniform* random finite-field subspace; here the subspace is drawn with weights proportional to its Boolean basis count, and already contains \(r\) planted points. [Kopyttsev–Mikhailov (2012), Theorem 1, conditions (4) and (10)](https://www.mathnet.ru/links/3433596c8bcef086775187705f4717c7/dm1202.pdf#page=3) treat more general linear inclusion tests with individually near-uniform independent matrix entries; their relative entry bias must vanish times the output dimension, unlike fixed odd-characteristic Boolean inputs here. This comparison does not assert exhaustive priority.
