# Multilevel logarithmic Toeplitz estimates and a nonsingular counterexample

17 December 2026. Proof draft, independent review requested. This addresses the multilevel questions in [Böttcher–Grudsky–Schwartz (2008), Problems 4.2 and 4.3, printed p. 92](https://www.ece.mcmaster.ca/~schwam10/publications/MSjrnl8.pdf#page=12). Their notation uses the ordinary determinant, but [printed p. 87](https://www.ece.mcmaster.ca/~schwam10/publications/MSjrnl8.pdf#page=7) sets \(\log 0:=0\), and the proof of Proposition 3.4 uses the logarithm eigenvalue by eigenvalue. At singular finite sections these two readings differ: assigning zero to the logarithm of a zero determinant does not compute the sum of the logarithms of the nonzero eigenvalues.

We use the intended Haar normalization in the surrounding equation (19): the printed line of Problem 4.2 has an extra factor \(1/(2\pi)\) before the already normalized integral, which is a typographical discrepancy not present in Problem 4.3.

Use normalized Haar measure on \(\mathbb T^d\), and let \(T_n(a)\) denote the \(N n^d\)-dimensional block Toeplitz section on \(\{1,\ldots,n\}^d\) of a Hermitian \(N\times N\) trigonometric matrix polynomial \(a\). Write \(T^+\) for the Moore–Penrose inverse and \(\operatorname{pdet}T\) for the product of its nonzero eigenvalues (empty product one).

**Logarithmic estimate.** Suppose \(\|a\|_\infty<1\) and \(\det a\) is not identically zero. For some \(\alpha\in(0,1]\), depending only on a Fourier degree bound and \(N\), one has
\[
 \frac1{n^d}\log|\operatorname{pdet}T_n(a)|
 = \int_{\mathbb T^d}\log|\det a(\theta)|\,d\theta
   +O_a\!\big(n^{-\alpha}(\log n+\log^+\|T_n(a)^+\|)\big). \tag{1}
\]
Here \(\log^+0=0\). Thus the estimate asked in Problem 4.2 holds on all nonsingular sizes (and for all sizes when the determinant is interpreted as the product of nonzero eigenvalues), with \(o(1)\) term \(O_a(n^{-\alpha}\log n)\). With the ordinary determinant at exactly singular sizes the literal formula is false, even if the integral is finite.

**Nonsingular counterexample.** Problem 4.3 fails even for a genuinely two-variable nearest-neighbor \(2\times2\) Hermitian symbol all of whose finite sections are nonsingular. Take
\[
 a(\theta)=\begin{pmatrix}0&\overline{f(\theta)}\\f(\theta)&0\end{pmatrix},
 \qquad f(\theta)=2e^{i\theta_1}+2+\cos\theta_2 . \tag{2}
\]
Its normalized finite logarithmic determinants converge along the full sequence to a strictly smaller finite value than the symbol integral. Even after rescaling this symbol to meet \(\|a\|_\infty<1\), no exponent greater than \(1\) can hold in (1) uniformly for the class that includes (2); the exponent \(1\) does hold for (2).

## 1. Finite-order neighborhoods and the Fourier grid

A real analytic, not identically zero trigonometric polynomial \(g\) on the torus satisfies
\[
       |\{\theta: |g(\theta)|\le\delta\}|\le C_g \delta^\alpha,\qquad 0<\delta<1 ,
       \tag{3}
\]
for some \(\alpha\in(0,1]\). One may take the reciprocal of the larger of 1 and the total degree of the ordinary polynomial obtained by multiplying \(g\) by a monomial and clearing negative powers. Indeed the local holomorphic exponential coordinate map has invertible derivative, and multiplication by a nonzero monomial factor does not change the order of a zero. A nonzero real homogeneous leading form has a real direction where it is nonzero, so at every zero some directional derivative of order no greater than that degree is nonzero. Cover the zero set by finitely many small coordinate boxes, each with one such derivative bounded away from zero, using that direction as one of the box axes. On parallel lines in each box, a function \(h\) with \(|h^{(j)}|\ge c>0\) has sublevel length \(O_j((\delta/c)^{1/j})\). To see this, choose \(j+1\) ordered points in the sublevel set with consecutive spacings at least a fixed multiple of its length (by separation in cumulative measure), and use the mean value formula for divided differences. At each chosen point the value is at most \(\delta\) in absolute value, so the lower bound on the derivative forces the asserted length bound. Fubini on the boxes and the strictly positive infimum of \(|g|\) away from them prove (3). For the determinant of a polynomial with Fourier exponents \(|u_i|\le M_i\), this argument permits \(\alpha=1/\max(1,2N\sum_i M_i)\); if a stronger sublevel bound is available, the proof uses that larger \(\alpha\le1\).

Write \(\lambda_1(\theta),\ldots,\lambda_N(\theta)\) for the ordered real eigenvalues of \(a(\theta)\). Weyl's inequality gives a common Lipschitz bound on the torus. As all absolute values are at most one, \(\min_j|\lambda_j(\theta)|\le\delta\) implies \(|\det a(\theta)|\le\delta\). Thus (3) bounds also the total measure of small-eigenvalue samples, summed over eigenvalue labels, and shows that \(\log|\det a|\) is integrable.

Periodize the finite-band polynomial on \((\mathbb Z/n\mathbb Z)^d\) to form the block circulant \(C_n(a)\). Its eigenvalues are exactly the \(N\) eigenvalues of \(a\) sampled at each point of the \(n^d\) Fourier grid, by the unitary finite Fourier transform in the spatial indices. For \(n\) larger than twice the fixed bandwidth, the difference \(T_n(a)-C_n(a)\) is zero away from the rows within a fixed lattice distance of the boundary of the box. Hence its rank is \(O_a(n^{d-1})\). For each grid site with an eigenvalue of absolute value at most \(\delta\), the same ordered eigenvalue has absolute value at most \(\delta+C/n\) on the whole corresponding grid cell, by the Lipschitz bound. The cells of the full grid are disjoint up to null sets and have normalized volume \(n^{-d}\). By (3) and the rank-interlacing inequality for Hermitian matrices, therefore
\[
  \frac{1}{n^d}\#\{j:|\lambda_j(T_n(a))|\le\delta\}
       \le C_a\big((\delta+C_a/n)^\alpha+n^{-1}\big). \tag{4}
\]
No invertibility is needed.

## 2. Truncating and removing the logarithm

Choose \(h=C_a'/n\ge1/n\), with \(C_a'\) large enough that every individual ordered symbol eigenvalue varies by at most \(h\) on a Fourier cell. At large \(n\) we have \(h<1\). Use \(F_h(x)=\log\max(|x|,h)\). Its variation on \([-1,1]\) is \(2\log(1/h)\). Integrating the rank bound on spectral distribution functions against this bounded-variation test function bounds the normalized trace difference between \(T_n(a)\) and \(C_n(a)\) by \(O_a(n^{-1}\log n)\).

For the circulant trace versus the symbol integral with test \(F_h\), consider a point in a grid cell where the target eigenvalue has modulus \(u\). If \(u\le2h\), the grid eigenvalue differs by at most \(h\) and the truncated log difference is at most \(\log3\). If \(u>2h\), the difference is at most \(2h/u\). Integrating the first case uses \(O(h^\alpha)\) from (3). For the second case, layer cake and \(u\le1\) give
\[
 h\int_{u>2h}u^{-1}d\theta
  \le h\left(1+\int_{2h}^1 s^{-2}|\{u\le s\}|\,ds\right)
  =O_a(h^\alpha(1+|\log h|)).
\]
The same estimates summed over \(N\) labels give the uniform scalar size of the grid error even without smooth eigenvalue branches. The symbol truncation error itself is \(O_a(h^\alpha)\), since its absolute value for a label equals \(\int_0^h|\{u<s\}|\,ds/s\).

Finally (4) gives at most \(O_a(n^{d-\alpha})\) eigenvalues of \(T_n(a)\) of absolute value at most \(h\). For each nonzero one the omitted log difference is bounded by \(\log^+\|T_n(a)^+\|\); a zero contributes \(\log h\) in the cutoff trace and is absent in the pseudodeterminant. The aggregate normalized error is at most \(O_a(n^{-\alpha}(\log^+\|T_n(a)^+\|+\log n))\). This proves (1).

The literal all-sizes statement with \(\log|\det T_n|\) fails even with the source's convention \(\log 0:=0\). Take the scalar symbol \(a(\theta)=c(2\cos\theta_1+2\cos\theta_2)\) with \(0<c<1/4\). Its finite eigenvalues are
\[
 2c\left(\cos\frac{j\pi}{n+1}+\cos\frac{k\pi}{n+1}\right)
 =4c\cos\frac{(j+k)\pi}{2(n+1)}\cos\frac{(j-k)\pi}{2(n+1)},\qquad 1\le j,k\le n.
\]
The pairs \(k=n+1-j\) give zero eigenvalues at every size. Any nonzero cosine in the product has absolute value at least \(\sin(\pi/(2(n+1)))\), so \(\log\|T_n(a)^+\|=O_c(\log n)\) for \(n\ge2\). With \(z=e^{i\theta_1}\) one has \(2\cos\theta_1+2\cos\theta_2=z^{-1}(z+e^{i\theta_2})(z+e^{-i\theta_2})\), and both roots are on the unit circle. Jensen and log integrability from (3) give \(\int\log|a|=\log c\ne0\). The literal left side is zero under the source's convention (or \(-\infty\) under the extended real convention), while the right side tends to \(\log c\) for every \(\beta>0\). Under the eigenvaluewise convention the left side is instead the log pseudodeterminant and (1) applies. Symbols with \(\det a\equiv0\) are outside (1): their target is \(-\infty\) for the usual log, and even assigning zero to the logarithm of a zero symbol determinant is not an eigenvaluewise convention (e.g. the constant two-by-two symbol \(\operatorname{diag}(0,c)\)).

## 3. The genuine two-variable nonsingular obstruction to Problem 4.3

The symbol (2) is exactly of the form (20) in Böttcher–Grudsky–Schwartz: take \(w=2X\), \(v=X/2\), \(u=\begin{pmatrix}0&0\\2&0\end{pmatrix}\), where \(X=\begin{pmatrix}0&1\\1&0\end{pmatrix}\). Its two variables both occur nontrivially. With \(S_n\) the one-sided finite shift, reorder sites and fiber components so
\[
  T_n(a)=\begin{pmatrix}0& F_n^*\\F_n&0\end{pmatrix},
  \qquad F_n=2S_n\otimes I_n+I_n\otimes Q_n,\qquad
  Q_n=2I_n+(S_n+S_n^*)/2 .
\]
Possible transposition of the chosen shift convention leaves the statement unchanged. \(Q_n\ge I_n\), and \(F_n\) is block triangular with \(n\) diagonal blocks \(Q_n\). Thus
\[
   \det T_n(a)=(-1)^{n^2}(\det Q_n)^{2n},\qquad \det Q_n>0 .
\]
Its normalized log absolute determinant is \(2n^{-1}\log\det Q_n\), which tends to \(2\log((2+\sqrt3)/2)=2\int_{\mathbb T}\log(2+\cos\theta)\,d\theta\). The limit follows either from the path eigenvalues or from the determinant recurrence \(d_n=2d_{n-1}-d_{n-2}/4\) with \(d_0=1,d_1=2\); the integral is the same by Jensen's formula. On the other hand, for each fixed \(\theta_2\), the mean of \(\log|2e^{i\theta_1}+2+\cos\theta_2|\) over \(\theta_1\) is \(\log\max(2,2+\cos\theta_2)\), again by Jensen. Fubini is valid: \(f\) has only the two zeros \((\pi,\pi/2)\), \((\pi,3\pi/2)\) modulo \(2\pi\), each transverse as a map to \(\mathbb R^2\simeq\mathbb C\), and their logarithmic singularities are locally integrable. Since \(\det a=-|f|^2\), the symbol log integral is therefore
\[
     2\int_{\mathbb T}\log\max(2,2+\cos\theta)\,d\theta
        >2\int_{\mathbb T}\log(2+\cos\theta)\,d\theta .
\]
This answers Problem 4.3 in the negative on every progression, with nonsingularity at all finite sizes and a finite nonzero discrepancy.

For the last claim about exponents, near either transverse zero the sublevel sets of \(|\det a|=|f|^2\) have area \(O(\delta)\); hence (1) applies with \(\alpha=1\) after a fixed scalar rescaling. But after diagonalizing \(Q_n\), the inverse \(F_n^{-1}\) is a direct sum of \((qI+2S_n)^{-1}=q^{-1}\sum_{j=0}^{n-1}(-2/q)^j S_n^j\) with \(1\le q\le3\). Its norm is at most \(n2^{n-1}\). Thus \(\log^+\|T_n(a)^{-1}\|=O(n)\), and an exponent \(\alpha>1\) in Problem 4.2 or (1) would make the right side asymptotically equal the symbol integral, contradicting the displayed strict gap. The fixed rescaling needed for \(\|a\|_\infty<1\) changes both normalized logs by the same additive constant.

## Prior and scope

The source itself suggests the circulant strategy for 4.2; the ingredients used here supply the continuous-spectrum truncation and a uniform grid count through the zero set, with the exact singular-size qualification. The opposite-winding anti-diagonal block mechanism in one spatial dimension is classical, and is explicitly computed in [Basor–Dubail–Emig–Santachiara, *Modified Szegő–Widom Asymptotics for Block Toeplitz Matrices with Zero Modes*, Example 1 and §3](https://arxiv.org/abs/1806.09494). The construction above retains both variables and the precise nearest-neighbor form of Problem 4.3, with a symbol possessing transverse zeros, yet its finite sections are all invertible. No new general block Szegő–Widom asymptotic is claimed, and no negative claim is made here for nonsingular scalar symbols on all progressions.