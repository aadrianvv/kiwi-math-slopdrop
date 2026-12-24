# Every characteristic in the strong Lefschetz classification

This companion completes the strong half of [Fröberg–Lundqvist–Oneto–Shapiro's Problem H](https://amj.math.stonybrook.edu/pdf-Springer-final/018-0088.pdf#page=12) over arbitrary fields. Set \(T_{n,d,k}=K[x_1,\ldots,x_n]/(x_1^d,\ldots,x_n^d)^k\). The [characteristic-zero classification](strong-lefschetz-powers-uniform-monomial-complete-intersections.md) proves that all triples outside its positive list fail in every characteristic. Here are all surviving cases when \(\operatorname{char}K=p>0\):

| Parameters | Exactly when the strong property holds |
|---|---|
| \(n=1\) or \(d=1\) | Every \(p\) |
| \(n=2,\ d\ge2\) | For every \(0\le r\le d-2\), the explicit integer \(\Delta_r\) in (1) is not divisible by \(p\); for \(d=2\) this says exactly \(p\ne2\), for every \(k\) |
| \(n\ge3,\ d\ge2,\ k=1\) | \(p>n(d-1)\) |
| \(n\ge3,\ (d,k)=(2,2)\) | \(p>n+2\), or \(p=3\) and \(n=3\) |
| \((n,d,k)=(3,2,3)\) | \(p\notin\{2,5,7\}\) |
| \((n,d,k)=(3,3,2)\) | \(p\notin\{2,3,5,7\}\) |

In each positive case \(x_1+\cdots+x_n\) is a strong Lefschetz element even over the prime field. The binary determinant criterion below is a direct specialization of Cook's codimension-two theory, credited as such. The two sporadic rows have an exact finite verification that covers all primes, not merely a bounded search. This note does not classify the weak property in the complementary cases.

## 1. Binary criterion

Let \(n=2\) and \(d\ge2\). The top degree is \(N=d(k+1)-2\). Through degree \(dk-1\) the quotient is the full polynomial space, and in degree \(J=N-r\), \(0\le r\le d-2\), the surviving monomials have \(x\)-exponent
\[
 b=d-1+dq-a,\qquad 0\le q\le k-1,\quad 0\le a\le r.
\]
Write these \(m=k(r+1)\) exponents in increasing order as \(b_0,\ldots,b_{m-1}\), and define
\[
 \Delta_r=
 \left(\prod_{\ell=0}^{m-1}
       \frac{(J-\ell)!}{b_\ell!\,(J-b_\ell)!}\right)
        \prod_{0\le \ell<j<m}(b_j-b_\ell).                    \tag{1}
\]
The expression is a positive integer; compute its prime valuations using the factorial formula or simply evaluate its exact rational product before reducing. In particular it is an explicit test in \(d,k,p\) with no matrix rank computation.

For completeness, set \(i=m-1\) and \(t=J-i\). Then \(i<dk\le J\), and both the \(i\)-th and \(J\)-th homogeneous spaces have dimension \(m\). The matrix for the power of \(x+y\) between them has entries \(\binom{t}{b_\ell-a}\) for \(a=0,\ldots,i\). For any actual field, maximal rank for every degree pair is equivalent to invertibility of these particular square maps (see also [Cook, Lemma 3.2](https://arxiv.org/pdf/1301.7614#page=6)): for a fixed target \(J\), all lower source degrees than \(i\) map injectively into degree \(i\) in the unrestricted ring, and higher source degrees map onto degree \(J\) by factorization of the invertible map. Targets below \(dk\) are unrestricted polynomial maps. The sum-of-variables criterion holds even over finite fields by diagonal rescaling on the nonempty intersection of a maximal-rank open set and the coordinate torus over the algebraic closure.

To evaluate the determinant over the integers, first work over \(\mathbb Q\) and write
\[
 \binom t{b-a}=\frac{t!}{b!(J-b)!}\;(b)_{\underline a}
                                    (J-b)_{\underline {i-a}}.
\]
The expression after the factor is a polynomial of degree at most \(i\) in \(b\). Its evaluation determinant is a constant times the Vandermonde. At \(b_\ell=\ell\) the original binomial matrix is lower triangular with diagonal one. Taking the ratio of the two Vandermonde evaluations gives exactly (1); see [Cook, Lemma 3.4](https://arxiv.org/pdf/1301.7614#page=7) for the general arbitrary-binary-monomial-ideal version, and [Nicklasson](https://link.springer.com/article/10.1007/s13348-017-0209-3) for the prior \(k=1\) classification.

When \(d=2\) there is just \(r=0\), \(b_\ell=2\ell+1\) and \(J=2k\). The Vandermonde factor is \(2^{k(k-1)/2}\prod_{\ell=0}^{k-1}\ell!\). Multiplying the factorial ratio in (1) by \(\prod_{\ell=0}^{k-1}\ell!\) gives
\[
   \frac{\prod_{j=k+1}^{2k}j!\prod_{j=0}^{k-1}j!}
        {\big(\prod_{j=1}^{k}(2j-1)!\big)^2}=2^k.
\]
The last equality follows by taking the ratio at consecutive \(k\), which is \((2k+2)/(k+1)=2\). Thus \(\Delta_0=2^{k(k+1)/2}\).

## 2. Higher variables and all sporadic primes

The \(k=1,\ n\ge3\) row follows from [Lundqvist–Nicklasson, Theorem 3.8](https://arxiv.org/pdf/1604.06820#page=10); their alternative with a unique degree exceeding \(p\) is impossible for equal degrees. The quadratic square row is [the Boolean-layer classification](strong-lefschetz-squares-of-quadratic-monomial-complete-intersections.md). The first row is direct (one variable or the polynomial ring truncated by total degree).

For the two sporadic rows, the [integer all-prime certificate](strong-lefschetz-powers-uniform-monomial-ci-all-prime-sporadic.js) takes the exact multinomial matrices for every degree pair and uses fraction-free elimination to produce one nonzero maximal minor per matrix. Any prime that can cause failure must divide at least one of the selected minors. Factoring these integers yields the candidate set \(\{2,3,5,7\}\) for each row. Ordinary elimination modulo those primes, with no factorial inversion modulo \(p\), gives:
\[
\begin{array}{c|c|c|c}
(d,k)&\text{number of maps}&
  \max |\text{selected minor}|&\text{bad primes}\\\hline
(2,3)&28&57\,344\,000&2,5,7\\
(3,2)&45&52\,081\,218\,000&2,3,5,7.
\end{array}
\]
The selected minors here are the pivot-position minors, up to sign, by the Bareiss elimination identity. The bounded trial divisions in the certificate are exact. As a spot check, characteristic three is genuinely positive for \((3,2,3)\), rather than excluded by its small size. This completes the list; all modular tests are on the original integer multiplication matrices.
