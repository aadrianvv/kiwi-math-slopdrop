# Sharp scalar nearest-neighbor log-determinant classification in every dimension

Proof draft, 17 December 2026. The new exact input is control of **zero** eigenvalues across prime sizes by cyclotomic tensor independence. The estimate for sufficiently small **nonzero** eigenvalues is directly due to Habegger's theorem on weighted sums of roots of unity, as cited below.

Let \(d\ge1\) and let
\[
 a(\theta_1,\ldots,\theta_d)
 =c+\sum_{i=1}^d\big(u_i e^{i\theta_i}+\overline{u_i}e^{-i\theta_i}\big),
 \quad c\in\mathbb R,\quad u_i\in\mathbb C .
\]
Let \(T_n(a)\) be its scalar Toeplitz section on \(\{1,\ldots,n\}^d\). Write \(I=\{i:u_i\ne0\}\), \(s=|I|\), and \(A_i=2|u_i|\) for \(i\in I\). Call the symbol balanced if
\[
      c=0\qquad\text{and}\qquad
      \sum_{i\in I}\epsilon_i A_i=0
      \quad\text{for some }\epsilon_i\in\{-1,1\}.
      \tag{1}
\]
The empty sum is allowed if \(I=\varnothing\).

**Theorem.** If \(a\) is balanced, then \(T_n(a)\) is singular for every \(n\). Otherwise only finitely many \(p\) prime have \(T_{p-1}(a)\) singular, with a bound on their number depending on \(s\) alone. Moreover, for every \(\varepsilon>0\) there is \(L=L(a,\varepsilon)>0\) such that
\[
 \#\{p\le T:p\text{ prime and }\min_{\lambda\in\sigma(T_{p-1}(a))}|\lambda|<p^{-L}\}
      =O_{a,\varepsilon}(T^\varepsilon).
      \tag{2}
\]
For every positive integer \(\ell\), a relative-density-one set of primes \(p\equiv1\pmod\ell\) gives nonsingular sizes \(n=p-1\) with
\[
  \frac1{n^d}\log|\det T_n(a)|
   \longrightarrow \int_{\mathbb T^d}\log|a(\theta)|\,d\theta ,
   \tag{3}
\]
with normalized Haar measure. In particular for \(d=2\) the **scalar** case of [Böttcher–Grudsky–Schwartz (2008), Problem 4.3 and symbol (20), pp. 91–92](https://www.ece.mcmaster.ca/~schwam10/publications/MSjrnl8.pdf#page=11) holds in every progression except precisely for the structurally singular symbols \(c=0,\ |u_1|=|u_2|\). The \(2\times2\) everywhere-nonsingular counterexample is separate.

## 1. Path eigenvalues and the singular family

A diagonal unitary given by the product of coordinate phase factors removes the phases of \(u_i\) on the box. The resulting operator is the sum of a scalar and commuting path tridiagonal operators in the separate coordinates. Taking products of the one-dimensional sine eigenvectors gives the complete list of \(n^d\) eigenvalues, with multiplicity:
\[
 c+\sum_{i\in I}A_i\cos \frac{\pi j_i}{n+1},\qquad 1\le j_1,\ldots,j_d\le n.
 \tag{4}
\]
In the balanced case choose \(j_i=j\) if \(\epsilon_i=1\) and \(j_i=n+1-j\) if \(\epsilon_i=-1\), for any \(1\le j\le n\). The cosine reverses sign under this reflection, so (4) is zero. The empty active set just gives the constant cases: the zero symbol is balanced, and a nonzero constant satisfies the theorem immediately. Henceforth \(s\ge 1\).

## 2. Exact zero exclusion at all but boundedly many primes

Let \(p>2s+1\) be prime, \(\zeta_p=e^{2\pi i/p}\), and \(h_p=(p+1)/2\). Then
\[
 \cos(\pi j/p)=\frac{(-1)^j}{2}
       \big(\zeta_p^{h_pj}+\zeta_p^{-h_pj}\big).
 \tag{5}
\]
For a potentially zero eigenvalue at \(n=p-1\), replace every sample \(j_i\in\{1,\ldots,p-1\}\) by the representative \(b_i=\min(j_i,p-j_i)\in[1,(p-1)/2]\) and choose a sign \(\sigma_i\in\{-1,1\}\) such that
\(\cos(\pi j_i/p)=\sigma_i\cos(\pi b_i/p)\). Group the active coordinates by equality of \(b_i\), taking the groups in order of their first coordinate index. The resulting signed partition pattern \((S_1,\ldots,S_g;\sigma_i)\) depends on the sample but belongs to a fixed finite list with at most \(2^s\operatorname{Bell}(s)\) possibilities. For any fixed pattern the claimed zero has the form
\[
 c+\sum_{r=1}^g C_r x_{p,r}=0,\qquad C_r=\sum_{i\in S_r}\sigma_i A_i ,
 \tag{6}
\]
where \(x_{p,r}=\cos(\pi b_r/p)\) for distinct representatives \(b_r\in[1,(p-1)/2]\). The coefficients \(c,C_r\) are the same whenever that pattern is used.

For each such prime the \(g+1\) entries \(1,x_{p,1},\ldots,x_{p,g}\) are linearly independent over \(\mathbb Q\) in \(\mathbb Q(\zeta_p)\). Indeed their expressions (5) use only the constant and \(2g\) pairwise distinct nonzero exponents modulo \(p\): multiplication by \(h_p\) is invertible modulo \(p\), and distinct \(b_r\) in the indicated half-range are distinct modulo sign. A rational linear relation would give a polynomial of degree at most \(p-1\) with fewer than \(p\) terms vanishing at \(\zeta_p\). The minimal polynomial \(1+z+\dots+z^{p-1}\) shows that this polynomial is identically zero, after which each isolated pair of exponents forces its coefficient to be zero.

Suppose (6) holds for \(g+1\) distinct primes with this same pattern. Form the square matrix with rows \((1,x_{p,1},\ldots,x_{p,g})\) at these primes. The fields \(\mathbb Q(\zeta_p)\) over distinct primes are jointly linearly disjoint: their compositum is \(\mathbb Q(\zeta_{\prod p})\), of degree \(\varphi(\prod p)=\prod(p-1)\), and multiplication of the tensor product of these fields into the compositum is onto and has equal dimensions. In each factor choose a \(\mathbb Q\)-basis containing its indicated row entries. The \( (g+1)!\) distinct determinant terms are then distinct basis tensors in the multiplication isomorphism, with coefficients \(+1\) or \(-1\). They cannot cancel. The real matrix is consequently invertible. Equations (6) force \(c=C_1=\cdots=C_g=0\), which implies the signed balance in (1) by summing the \(C_r\).

Thus for a nonbalanced symbol each pattern contributes at most \(g\le s\) primes \(p>2s+1\) at which it certifies a zero. Choosing one pattern for each prime with a zero shows that the number of singular prime sizes is at most
\[
 (2s+1)+s\,2^s\operatorname{Bell}(s).
 \tag{7}
\]
No algebraicity of the input coefficients \(c,A_i\) was assumed. The determinant nonvanishing is an assertion about the matrix of sample angles, not a rational linear-independence hypothesis on those coefficients.

## 3. Nonzero small eigenvalues: exact Habegger import

[Habegger, *Diophantine approximations on definable sets*, Theorem 7](https://arxiv.org/pdf/1608.04547#page=7), *Selecta Math.* 24 (2018), DOI [10.1007/s00029-017-0378-7](https://doi.org/10.1007/s00029-017-0378-7), states that for fixed nonzero complex coefficients \(a_0,\ldots,a_m\) with \(m\ge1\) and any \(\varepsilon>0\), there are \(C,\lambda>0\) such that at most \(CT^\varepsilon\) primes \(p\le T\) admit any \(p\)-th roots \(\xi_1,\ldots,\xi_m\) with
\[
      0<|a_0+a_1\xi_1+\cdots+a_m\xi_m|<C^{-1}p^{-\lambda}.
\]
This is a bound on the exceptional *primes*, not just on the number of bad samples for one prime. The theorem allows arbitrary fixed complex coefficients and does not bound exact zeros.

Apply (5) to (4) at each odd prime. For each of the finitely many parity sign patterns \(\tau_i=(-1)^{j_i}\), the eigenvalue is
\[
  c+\sum_{i\in I} \frac{\tau_i A_i}{2}(\xi_i+\xi_i^{-1}),
  \qquad \xi_i=\zeta_p^{h_pj_i}.
\]
If \(c\ne0\), apply Habegger's theorem directly, allowing the \(2s\) roots to range independently, which only enlarges the exceptional event. If \(c=0\), multiply the entire sum by the inverse of one of its \(p\)-th-root terms, making that term's nonzero coefficient the constant term. The other \(2s-1\) terms still have fixed nonzero coefficients and \(p\)-th-root factors. Multiplication does not affect the absolute value. Take \(L\) larger than the finitely many resulting \(\lambda\)'s, absorbing constants by excluding finitely many small primes, including 2. Together with (7) this proves (2).

## 4. From polynomial lower bounds to the logarithmic integral

Set \(F(x)=c+\sum_{i\in I}A_i\cos(\pi x_i)\) on \([0,1]^d\). After removing the phases and using reflection in each angle, the Haar integral of \(\log|a|\) is \(\int_{[0,1]^d}\log|F|\). Since some amplitude is positive, fixing all other coordinates gives the uniform sublevel bound
\[
 |\{x: |F(x)|\le\delta\}|=O_a(\sqrt{\delta})\qquad (0<\delta<1).
\]
Indeed the inverse of \(x\mapsto\cos(\pi x)\) on \([0,1]\) is \(1/2\)-Hölder, from
\(|\cos s-\cos t|=2\sin((s+t)/2)\sin(|s-t|/2)\ge 2\sin^2(|s-t|/2)\) on \([0,\pi]\). Thus the logarithm is integrable.

On a prime size good in (2), partition the square or cube into \(n^d\) equal cells using the intervals \([(j-1)/n,j/n]\), each with its sample \(j/(n+1)\) inside. For \(h=n^{-1/2}\), the function \(z\mapsto\log\max(|z|,h)\) is \(1/h\)-Lipschitz. The cell quadrature error of the truncated logarithm is \(O_a(1/(nh))\), and the integral cutoff error is \(O_a(\sqrt h)\) by integrating the sublevel bound in \(d\delta/\delta\). The fraction of sample values with \(|F|\le h\) is \(O_a(\sqrt{h+C_a/n})\), since their cells are contained in that enlarged sublevel. Each of their finite cutoff errors is at most \(O_{a,L}(\log n)\) by (2), and none is zero. In particular the normalized error in (3) is \(O_{a,L}(n^{-1/4}\log n)\) on these prime sizes. For fixed \(\ell\), take \(\varepsilon<1\) and use the prime number theorem in the class \(1\bmod\ell\): the \(O(T^\varepsilon)\) bad primes are a vanishing fraction of \(\sim T/(\varphi(\ell)\log T)\).

## 5. Prior and exact boundary

The one-variable antecedent is [BGS, Proposition 3.3](https://www.ece.mcmaster.ca/~schwam10/publications/MSjrnl8.pdf#page=9), for the tridiagonal progression problem. The two-variable statement here addresses the scalar portion of their Problem 4.3, and the same result for scalar separable nearest neighbors in any fixed number of axes. The small-nonzero-root-sum theorem is not new; the extra force is excluding every sufficiently large prime *exact* zero when no signed balance exists, and the deduction of the determinant limit. An independent two-dimensional proof through Habegger's Corollary 3 and the nonalgebraicity of the cosine zero curve yields the same result for \(d=2\); it is not needed here. Targeted searches did not find an exact matching classification for the BGS question. This is not certification of novelty.

No claim is made for longer-range Toeplitz symbols or for matrix-valued nearest-neighbor symbols; the latter can have the aforementioned nonsingular counterexample. The exact condition (1) concerns scalar symbols in the displayed form, not general multidimensional determinant polynomials with mixed Fourier shifts.
