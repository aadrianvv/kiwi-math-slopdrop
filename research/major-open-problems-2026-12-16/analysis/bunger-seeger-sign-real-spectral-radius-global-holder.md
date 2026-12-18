# The sign-real spectral radius satisfies the global Elsner bound

**Theorem.** For every pair of real \(n\times n\) matrices \(A,B\),
\[
 \big|\rho^{\mathbb R}(A)-\rho^{\mathbb R}(B)\big|
 \le (\|A\|_2+\|B\|_2)^{\,1-1/n}\,\|A-B\|_2^{\,1/n},
 \tag{1}
\]
where \(\|\,\cdot\,\|_2\) is the Euclidean operator norm and \(\rho^{\mathbb R}(A)\) is the maximum absolute real eigenvalue over all \(SA\) with \(S\) a diagonal sign matrix. For \(n=1\) the factor of exponent zero is read as one. In particular the Hölder exponent \(1/n\) holds uniformly on bounded sets, and it is optimal in general.

**Exact original scope.** [Bünger–Seeger, *Perturbation properties of the generalized spectral radius*, Linear Multilinear Algebra 73 (2025), 633–648, online 18 June 2024](https://doi.org/10.1080/03081087.2024.2366951) give (1) globally for the sign-complex radius in Theorem 3.2 and with one matrix fixed, in a point-dependent vicinity, for the sign-real radius in Theorem 3.3. [The paragraph after Corollary 3.2, printed p. 639 / PDF p. 8](https://d-nb.info/1362070777/34#page=8) explicitly leaves local Hölder continuity of the sign-real radius open, with “local” meaning the two-point estimate on each bounded set (their Definition 3.1). This proves exactly the same two-point bound as their (4)–(5), not just a qualitative weaker exponent. Their Example 3.1 already proves sharpness of the exponent. Targeted searches by the title, the exact local question and sign-real/Elsner perturbation terms found no later accessible proof of this global estimate.

## Proof

Fix a real \(n\times n\) matrix \(A\), set \(a=\rho^{\mathbb R}(A)\), and let \(S\) be a diagonal sign matrix. Then
\[
 \det(rI-SA)\ \ge\ (r-a)^n\qquad(r>a).
 \tag{2}
\]
Indeed [Rump’s Theorem 2.9(ii)](https://www.tuhh.de/ti3/paper/rump/Rump03a.pdf#page=6) says that \(sI-SA\) has all principal minors positive for \(s>a\). Expanding \(\det((r-s)I+(sI-SA))\) in principal minors for \(a<s<r\) bounds it below by \((r-s)^n\); let \(s\downarrow a\). The input is classical \(P\)-matrix positivity, not a spectral approximation.

For an elementary alternative to that input, all \(\det(I-QA/s)\) are positive for diagonal signs \(Q\), since \(QA\) has no real eigenvalue at least \(s\) and each monic characteristic polynomial is positive at infinity. Their uniform average is \(1\), by rowwise multiaffinity. Taking independent \(Q_{ii}\) with means \((s/r)S_{ii}\) changes the average to \(\det(I-SA/r)\). Every sign profile has probability at least \(2^{-n}(1-s/r)^n\), so this average is at least \((1-s/r)^n\), giving (2) again.

Now assume \(r=\rho^{\mathbb R}(B)>a\), interchanging \(A,B\) if necessary and with equality of radii trivial. Choose \(S\) and a real unit vector \(x\) with \(SBx=rx\); the global sign of \(S\) can be reversed to make the eigenvalue positive. In an orthonormal basis whose first vector is \(x\), the first column of \(rI-SA\) has norm \(\|(rI-SA)x\|_2=\|(B-A)x\|_2\le\|A-B\|_2\). All other columns have norm at most \(r+\|A\|_2\). Hadamard’s determinant inequality and (2) give
\[
 (r-a)^n
 \le \det(rI-SA)
 \le (r+\|A\|_2)^{n-1}\|A-B\|_2
 \le (\|B\|_2+\|A\|_2)^{n-1}\|A-B\|_2.
\]
The final step holds because \(S\) is orthogonal and \(r\le\|SB\|_2=\|B\|_2\). Taking the \(n\)-th root completes the proof. The intermediate \(r+\|A\|_2\) is an optional asymmetric sharpening, where \(A\) is the matrix of smaller sign-real radius.

For sharpness, Bünger–Seeger’s Example 3.1 takes \(A_\epsilon=I+J+\epsilon E_{n1}\), with \(J\) the nilpotent shift on the superdiagonal, and \(n\ge2\). These matrices are nonnegative, their sign-real radii equal their Perron roots \(1+\epsilon^{1/n}\), and \(\|A_\epsilon-A_0\|_2=\epsilon\). For \(n=1\), absolute value gives the ordinary Lipschitz bound. No additional sharpness example is claimed.
