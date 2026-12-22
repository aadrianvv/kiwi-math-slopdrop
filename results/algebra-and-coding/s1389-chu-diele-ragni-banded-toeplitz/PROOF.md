# Maximal eigenvalue multiplicity of banded Toeplitz matrices, and the prescribed top-three problem

For a real symmetric \(n\times n\) Toeplitz matrix \(T=(a_{|i-j|})\) of actual half-bandwidth \(1\le m<n\) (so \(a_m\ne0\) and \(a_j=0\) for \(j>m\)), set \(N=n+m\) and
\[
 P_\lambda(z)=\frac{z^m}{a_m}
 \left(a_0-\lambda+\sum_{j=1}^m a_j(z^j+z^{-j})\right).
\]
Its eigenvalue multiplicity is at most \(m\). Equality holds if and only if the monic reciprocal polynomial \(P_\lambda\) divides \(z^N-\sigma\) for \(\sigma\in\{1,-1\}\). This classifies all normalized pairs \((T,\lambda)\) and their inertia. In particular, if \(p\) denotes the number of eigenvalues strictly above an \(m\)-fold eigenvalue, counting multiplicity, then **every \(p\in\{0,\ldots,n-m\}\) can occur unless \(n,m\) are both even, when exactly the even \(p\)'s occur**.

For pentadiagonal Toeplitz matrices of order \(n\ge3\) (half-bandwidth at most two) this gives the following answer to the extremal question in [Chu–Diele–Ragni, *Inverse Problems* 21 (2005), 1879–1894](https://doi.org/10.1088/0266-5611/21/6/005).
* **Odd order:** any real triple is realizable as the three largest eigenvalues, with repetitions allowed, when the second band may have either sign.
* **Even order:** the allowable \(\alpha=(\lambda_n-\lambda_{n-2})/(\lambda_{n-1}-\lambda_{n-2})\) among nonscalar matrices form \([1,A_n]\), with \(A_n<\infty\), but \(\sup_{n\ {\rm even}}A_n=\infty\). Already explicit matrices with positive second band attain \(\alpha=\frac38 n+O(1)\). This does **not** assert the matching upper growth of \(A_n\), or its exact value.

Their [Theorem 3.2 and final-page uniform-bound question](https://mtchu.math.ncsu.edu/Research/Papers/penta06.pdf#page=15) separate the fixed-even-order obstruction from the unknown uniformity in order. Their odd-order [Theorem 3.6](https://mtchu.math.ncsu.edu/Research/Papers/penta06.pdf#page=12) studies the normalized branch with positive second band in its proof. The written statement and abstract omit that sign qualification; their negative conclusion does not hold without the sign restriction. Changing the sign of the whole matrix reverses spectral order, so the positive-band proof cannot give a negative-band top-three bound. The positive-band odd crossing was already proved as their Theorem 3.7. Their distinct question for three eigenvalues *without* prescribed positions has a [separate proof in the same package](chu-diele-ragni-pentadiagonal-arbitrary-three-eigenvalues.md); in even order that result genuinely differs from top-three. Relevant earlier work includes [Bünger’s 2014 characterization of Hermitian Toeplitz eigenpolynomials](https://www.tuhh.de/ti3/paper/buenger/zeros_of_eigpols_2013.pdf#page=3) and [Elouafi’s pentadiagonal spectral localization formulas](https://doi.org/10.1016/j.laa.2011.05.025); focused checks did not locate the binomial-divisor equivalence, the maximal-multiplicity inertia classification, or these extremal three-value conclusions. No assertion is made for arbitrary prescribed \(m+1\) entries when \(m>2\).

## 1. Polynomial boundary spaces and the exact equality condition

Let \(\mathcal V\) be the polynomials of degree less than \(m\) and work in \(\mathbb R[z]/(P_\lambda)\), of dimension \(2m\). Represent a vector \(v=(v_1,\ldots,v_n)\) by the polynomial \(\sum_{j=1}^n v_j z^{j-1}\). The coefficient of \(z^{m+i-1}\) in \(P_\lambda v\) is the \(i\)-th entry of \((T-\lambda I)v/a_m\). Therefore the eigenvectors are precisely the polynomials of degree less than \(n\) with
\[
                 P_\lambda v=A+z^N B,\qquad A,B\in\mathcal V .
\]
Conversely, any such divisible right-hand side gives a quotient of degree less than \(n\), since the right side has degree at most \(N+m-1\). Modulo \(P_\lambda\), the map \(B\mapsto z^N B\) is injective because \(P_\lambda(0)=1\), and the map on \(A\)'s is injective by degree. Thus the eigenspace is linearly isomorphic to \(\mathcal V\cap z^N\mathcal V\) in the quotient. Its dimension equals \(m\) exactly when those spaces coincide.

In that case the canonical remainder \(F\) of \(z^N\) has degree less than \(m\), and \(z^{m-1}F\) also represents an element of \(\mathcal V\). It has degree at most \(2m-2\), so no reduction is possible and \(F\) is constant. The constant \(\sigma\) is nonzero. Roots of the reciprocal polynomial occur in inverse pairs, so from \(z^N=\sigma\) at each root we get \(\sigma=\sigma^{-1}\). Conversely a constant remainder \(\sigma=\pm1\) clearly gives identical spaces. Real symmetry turns the eigenspace dimension into algebraic multiplicity, proving the equivalence.

The binomial has simple roots. The polynomial \(P_\lambda\) has real coefficients, even degree, and constant term one, so it uses no real roots: using one makes the degree odd, and using both \(1,-1\) makes the constant term negative. Thus exactly \(m\) nonreal conjugate pairs from one of the two grids are chosen. Conversely every such choice gives a real monic reciprocal \(P\) of degree \(2m\) and hence a \(T\) with any chosen \(a_m\ne0,a_0\) by reading its symmetric coefficients; the central coefficient specifies \(\lambda\). If \(a_m=1\) and \(a_0=0\), there are exactly
\[
 \binom{\lfloor(N-1)/2\rfloor}{m}+\binom{\lfloor N/2\rfloor}{m}
\]
pairs \((T,\lambda)\), counted as pairs even if the same matrix occurs at two eigenvalues.

## 2. Inertia, and every position of the \(m\)-fold value

Let \(U\) be the real cyclic shift of order \(N\) with a single wrap sign \(\sigma\). Its eigenvalues are the distinct \(N\)-th roots of \(\sigma\). The real symmetric matrix
\[
 \mathcal C=(a_0-\lambda)I+\sum_{j=1}^m a_j(U^j+U^{-j})
\]
has \(T-\lambda I\) as its leading \(n\times n\) principal block, because for indices in that block any wrap-around displacement has length at least \(N-(n-1)=m+1\). By Fourier diagonalization its full eigenvalues are \(a_m z^{-m}P_\lambda(z)\) on that grid. Exactly \(2m\) vanish, so \(\mathcal C\) and its principal block have the same rank \(n-m\). Positive and negative inertia cannot increase under principal compression, so the two positive counts and the two negative counts agree. This gives an explicit inertia test for each pair.

For clarity, sort the \(K\) nonreal conjugate pairs by their angles in \((0,\pi)\) and select \(m\). The sign at angle zero is \(\operatorname{sign}(a_m)\), the sign at \(\pi\) is \((-1)^m\operatorname{sign}(a_m)\); the sign on unselected nonreal samples changes whenever a selected angle is crossed. With \(a_m>0\), to have precisely \(r\) positive unselected pairs, place \(r\) unselected angles before the first selected angle, all the other unselected angles between the first and second selected angles (or after the first if \(m=1\)), and then the remaining selected angles. This realizes every \(0\le r\le K-m\).
* If \(N\) is odd, use \(\sigma=+1\), with just the real angle zero. The positive counts are all odd numbers \(1,\ldots,n-m\) by this construction, and negation gives all even counts.
* If \(N\) is even, use \(\sigma=-1\) to get all even counts (no real samples). If \(m\) is odd, the \(\sigma=+1\) grid has two real samples of opposite signs, yielding all odd counts as well. If \(m\) is even, its two real samples have the same sign, so no odd counts are possible in either grid or sign.

## 3. The unrestricted odd-order top-three range and the fixed even-order obstruction

For a nonzero pair \((b,c)\), use \(T=bS_1+cS_2\), where \(S_j\) has ones precisely at offsets \(\pm j\). The normalized top gap
\[
 u(b,c)=\frac{\lambda_{n-1}(T)-\lambda_{n-2}(T)}
                  {\lambda_n(T)-\lambda_{n-2}(T)}
\]
is continuous on the unit coefficient circle. The denominator is positive: when \(c\ne0\), §1 excludes a triple eigenvalue, and when \(c=0\) the nonzero tridiagonal matrix has simple spectrum. For odd \(n\), §2 gives both a double eigenvalue with exactly one value above it and a double largest eigenvalue, hence \(u=0\) and \(u=1\). In completely explicit terms, with \(N=n+2\) take the two selected angles \(2\pi/N\) and \((N-1)\pi/N\) in the periodic grid for \(u=0\); take any two adjacent nonreal angles in that grid and negate the positive-band matrix for \(u=1\). For the first choice all remaining nonreal samples lie between the selected ones and are negative, while the sole real sample at angle zero is positive. For the second, the unselected samples all have the same positive sign before negation. Connectedness of the circle gives every ratio. A shift and positive scale then give any top triple whose span is positive; a scalar matrix gives a constant triple.

For even \(n\), the parity restriction of §2 forbids \(u=0\), and a double largest eigenvalue still yields \(u=1\) (also immediate at \(b=0,c=1\)). Thus compact connectedness gives an interval \([\delta_n,1]\) with \(\delta_n>0\). This proves the claimed finite interval for \(\alpha=1/u\) over the whole coefficient circle, without a separate assertion about each fixed sign.

## 4. Linear growth along an explicit even-order family

Write \(n=2d\), \(h=1/(d+1)\), and let \(J=S_1\) and \(L\) be the one-step lower shift on \(\mathbb R^d\), so \(J=L+L^T\). Reordering odd and even indices rewrites \(bS_1+S_2\) as
\[
 \begin{pmatrix}J&b(I+L)\\ b(I+L^T)&J\end{pmatrix}.
\]
Write \(j_r=2\cos(r\pi h)\) and \(v_r(j)=\sqrt{2h}\sin(r\pi jh)\) for the cosine eigenvalues and normalized sine eigenvectors of \(J\). Choose \(b=(j_1-j_2)/4=\Theta(h^2)\). The model with \(I+L\) replaced by \(2I\) has eigenvalues \(j_r\pm 2b\), with \(j_1-2b=j_2+2b=:x\) and top value \(x+4b\).

Let \(P\) project onto the first two sine modes in each arm, \(Q=I-P\), and let \(A\) denote the actual two-arm matrix. The unit sine modes with \(r\le2\) have \(\|(L-I)v_r\|+\|(L^T-I)v_r\|=O(h)\), directly from the sine difference, including the zero endpoint extension. Thus \(\|PAQ\|=O(bh)=O(h^3)\), and the actual compression \(PAP\) differs from its model by \(O(h^3)\). On \(Q\), the top eigenvalue of \(QAQ\) is at most \(j_3+2b\), by the norm bound \(\|I+L\|\le2\). It stays \(\Theta(h^2)\) below \(x\). This already proves \(\alpha\gtrsim h^{-1}\) by Weyl comparison with \(PAP\oplus QAQ\), settling the uniform-bound question.

For the displayed leading coefficient, in the symmetric/antisymmetric arm basis the same-sign blocks on \(P\) are
\[
 J\pm b(I+J/2),
\]
compressed to the first two modes, and the mixed block is \(\tfrac b2(L^T-L)\) up to transpose. The mixed entries at equal mode index vanish by skew-symmetry. Hence the central two model modes \((r=1,-),(r=2,+)\) give an exact \(2\times2\) block of \(PAP\), with diagonal \(x+O(h^4)\) and off-diagonal magnitude
\[
 \frac b2\, |v_2^T(L^T-L)v_1|
       =\frac{8bh}{3}+O(bh^2).
\]
Indeed \(v_2^T(L^T-L)v_1
 =4h\sin(\pi h)\sum_{j=1}^d\sin(2\pi jh)\cos(\pi jh)
 =16h/3+O(h^2)\), since the integral of the product on \([0,1]\) is \(4/(3\pi)\). The other two modes make the other exact \(2\times2\) block and its top eigenvalue is \(x+4b+O(h^3)\). For spectral parameters within \(O(h^3)\) of the three upper model levels the compression \(QAQ\) is at least \(c h^2\) below; Schur complementation adds the positive matrix \(PAQ(\lambda-QAQ)^{-1}QAP\) of norm \(O(h^4)\) to the \(PAP\) block. Inertia (or comparison with \(PAP\) and \(PAP+Ch^4I\) at each such \(\lambda\)) then shows that each of those three eigenvalues differs from its \(PAP\) counterpart by \(O(h^4)\). The lower gap of the top triple is \(16bh/3+O(h^4)\), and the full span is \(4b+O(h^3)\). Consequently
\[
             \alpha=\frac{3}{4h}+O(1)=\frac38 n+O(1).
\]