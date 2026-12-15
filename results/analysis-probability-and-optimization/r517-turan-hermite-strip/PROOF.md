# Escaping every fixed strip with prescribed low Hermite coefficients

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r517.md). This is not peer review or formal verification.

## The historical questions

Write
\[
 H_j(z)=(-1)^je^{z^2}\frac{d^j}{dz^j}e^{-z^2},
 \qquad f=\sum_{j=0}^{\deg f} b_j H_j,\qquad
 R(f)=\min_{f(\zeta)=0}|\operatorname{Im}\zeta|
\]
for nonconstant \(f\). In particular \(H_1=2z\).

* In [Turán, *To the analytical theory of algebraic equations*, 1959, §9, p. 132](https://www.math.bas.bg/izvestia_im/1959/1959-123-137.pdf#page=10), the proposed \(\varrho_1\) depends only on \(b_0,\ldots,b_p\), possibly assuming \(b_p\ne0\), and would secure at least \(p\) zeros in a horizontal strip for arbitrary higher coefficients and degree. We do not mean his separate \(\varrho_2\) allowed to depend also on the degree.
* [Turán, *Research Problems*, 1961, no. 10, p. 419](https://real.mtak.hu/201201/1/cut_MATKUTINT_6_3_1961_pp417_-_423.pdf#page=3) asks about bounded imaginary parts of \(p\) zeros on fixing positive integers \(p,h\) with \(p+h\le\deg f\) and fixing \(b_0,\ldots,b_{p-1},b_{p+h}\), while the other coefficients and degree vary. The normalization is given in no. 9 on the same page.

**Both answers are negative.** For every fixed \(m\ge1\), and every sufficiently large degree cap \(n\), there is a real polynomial \(f\) of degree \(n-O_m(1)\) at most \(n\) with
\[
 b_j=1/j!\quad(0\le j\le m),\qquad
 b_j>0\quad(0\le j\le\deg f),\qquad R(f)\ge c_m n
 \tag{1}
\]
for a constant \(c_m>0\). All zeros can be taken simple. Use \(m=p\) or \(m=p+h\), respectively. There is thus no issue of counting conventions for zeros, or of needing complex coefficients. We use a cap since a real polynomial of odd degree must have a real root.

Moreover, for \(m=1,2\), the sharp first-order answer is
\[
 \sup_{\substack{\deg f\le n\\ b_j=1/j!\ (0\le j\le m)}}R(f)
 =n/4+O(1).
 \tag{2}
\]
This holds for either real or complex coefficients; the lower bound can still require all the positivity and simplicity in (1).

The questions here do **not** restrict the number of nonzero Hermite terms. Contrast [Makai–Turán (1963), Theorem I](https://real.mtak.hu/201433/1/cut_MATKUTINT_8_1_-_2_1963_pp157_-_163.pdf#page=1), for \(1+2z+aH_k\), and [Schmeisser's sharp trinomial constant (1971), pp. 147–148](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0246/LOG_0011.pdf), and the later four-term question in Hayman's 1967 collection, for \(1+2z+aH_k+bH_\ell\), treated in [Goel's posted proof](https://hexagonmath.org/pdf/2611.01106v2#page=1). Neither sparse case is contradicted or used here. The five-term question in [Goel's expanded discussion](https://hexagonmath.org/pdf/2611.01105v2#page=20) is distinct as well. [Bonciocat–Cipu (2010)](https://files.ele-math.com/articles/mia-13-22.pdf) give zero enclosures involving higher or leading coefficients, and [Bleecker–Csordas (2001)](https://acta.hu/download.phtml?id=2601) study Hermite transforms under global restrictions on the input. These are different types of hypotheses from fixing only a finite initial list.

## 1. Fixing the coefficients exactly

The coefficient functional extends to the exponentials used below by
\[
 B_j(g)=\frac{1}{\sqrt\pi\,2^j j!}\int_{\mathbb R} g(x)H_j(x)e^{-x^2}\,dx
 =\frac{1}{\sqrt\pi\,2^j j!}\int_{\mathbb R} g^{(j)}(x)e^{-x^2}\,dx.
\]
The second identity follows by integration by parts. Orthogonality and the leading coefficient \(2^j\) give \(B_j(f)=b_j\); equivalently these facts follow by the same integrations by parts. In particular
\[
 B_j(e^{2x-1})=1/j!.
\]

Choose \(d\) to be the smallest even integer at least \(m\), put \(N=\lfloor n/d\rfloor\), and set
\[
 T_d(w)=\sum_{k=0}^d \frac{w^k}{k!},\qquad
 U(x)=\sum_{k=0}^d u_k x^k,\qquad
 P_{N,u}(x)=T_d(2x/N)+N^{-d-1}U(x),\qquad
 F_{N,u}(x)=e^{-1}P_{N,u}(x)^N.
\]
Here \(u\in\mathbb R^{d+1}\). With \(u\) in any fixed bounded set, uniformly for \(x\) in compact sets,
\[
 \begin{split}
 N^d(F_{N,u}(x)-e^{2x-1})&\longrightarrow
 e^{2x-1}\left(U(x)-\frac{(2x)^{d+1}}{(d+1)!}\right),\\
 N^d\partial_{u_k}F_{N,u}(x)&\longrightarrow x^k e^{2x-1}.
 \end{split}
 \tag{3}
\]
Indeed \(N^{d+1}(P_{N,u}-e^{2x/N})\) tends to the polynomial in parentheses. The difference of \(N\)-th powers divided by the difference of the bases is the usual sum of \(N\) products. Each tends uniformly to \(e^{2x}\), including uniformly in the split index \(0\le\ell<N\), since \(P_{N,u}/e^{2x/N}=1+O(N^{-d-1})\) on compact sets. The rescaled derivative is exactly \(e^{-1}x^kP_{N,u}^{N-1}\).

These limits pass through every fixed \(B_j\), uniformly on the given bounded set of parameters. For all real \(x\),
\[
 |P_{N,u}(x)|\le e^{C(1+|x|)/N},\qquad
 N^{d+1}|P_{N,u}(x)-e^{2x/N}|
 \le C(1+|x|)^{d+1}e^{2|x|/N}.
\]
For the first bound compare absolute coefficients to the series of \(e^{C/N}e^{C|x|/N}\); the second follows by Taylor's formula. Thus the same sum of products and derivative formula bound both left sides of (3) by \(C'(1+|x|)^{d+1}e^{C'(1+|x|)}\), harmless against a polynomial times the Gaussian.

Consequently the maps
\[
 G_N(u)=N^d\left(B_j(F_{N,u})-\frac1{j!}\right)_{j=0}^d
\]
converge in \(C^1\) on compacta to an affine map with matrix
\[
 M_{jk}=B_j(x^k e^{2x-1}),\qquad 0\le j,k\le d.
\]
If \(Mu=0\), the polynomial \(U\) is orthogonal to every polynomial of degree at most \(d\) against \(e^{-(x-1)^2}dx\); taking \(U\) itself shows \(u=0\). Thus the limit has a unique zero \(u_*\). On the closed unit ball about \(u_*\), \(u\mapsto u-M^{-1}G_N(u)\) converges in \(C^1\) to the constant \(u_*\), so is eventually a contraction into that ball. Its fixed point \(u_N\) gives the **exact** coefficients through \(d\).

## 2. Height, positivity and simplicity

All monomial coefficients of \(P_{N,u_N}\) are positive for large \(N\): in degree \(k\le d\) the positive main term is \(2^k/(k!N^k)\), whereas each correction is \(O(N^{-d-1})\). The power \(F_{N,u_N}\) consequently has all monomial coefficients positive through its degree \(dN\). Integrating each derivative against the centered Gaussian gives strictly positive \(B_j\) for \(j\le dN\), because all even terms are nonnegative and the constant term is positive.

Coefficientwise,
\[
 P_{N,u_N}(Nw)=T_d(2w)+O(N^{-1}).
\]
The even truncation \(T_d\) is strictly positive on the real line: this is immediate for nonnegative arguments, and for negative arguments the exponential Taylor remainder of order \(d\) is negative. Root continuity thus puts every zero of the scaled polynomial a fixed positive distance from the real axis for all large \(N\). Undoing the scaling proves the height in (1). When \(d=2\), \(T_2(2w)=1+2w+2w^2\) has simple zeros \((-1\pm i)/2\); the perturbation displaces them by \(O(1/N)\). Hence the height is \(N/2+O(1)=n/4+O(1)\).

To remove multiple roots, perturb \(F=F_{N,u_N}\) by \(\epsilon H_{d+1}\), without changing the prescribed coefficients. The two polynomials are coprime since the Hermite polynomial has only real roots and \(F\) has none. Any multiple zero of the perturbed polynomial must be a zero of \(F'H_{d+1}-FH'_{d+1}\), a nonzero polynomial since the degrees differ for large \(N\); each such zero gives at most one bad \(\epsilon\). Arbitrarily small positive real perturbations avoiding those values preserve positivity and leave the height at least \(R(F)-1\), by continuity for each fixed \(N\).

## 3. Sharp upper bound for the first two coefficients

Let \(f\) have degree \(D\le n\), complex coefficients allowed, and \(B_0(f)=B_1(f)=1\). Denote its roots with multiplicities by \(r_i\), and write \(R=R(f)\). We may assume \(R\ge n/8\). Then
\[
 \alpha=\frac{f'(0)}{f(0)}=-\sum_i\frac1{r_i},\qquad
 |\alpha|\le8,\qquad \operatorname{Re}\alpha\le\frac{n}{2R},
\]
since \(|\operatorname{Re}(1/r_i)|\le1/(2|\operatorname{Im}r_i|)\).

For real \(x\), replacing each factor \(1-x/r_i\) by \(e^{-x/r_i}\) in turn gives
\[
 \left|\frac{f(x)}{f(0)}-e^{\alpha x}\right|
 \le \tfrac12 |x|^2 e^{8|x|}\sum_i |r_i|^{-2}
 \ll n^{-1}|x|^2 e^{8|x|}.
\]
Here the linear and exponential factors are bounded by \(e^{|x/r_i|}\), and the error in one factor by \(\tfrac12 |x/r_i|^2e^{|x/r_i|}\). The first two Gaussian functionals of the normalized polynomial are therefore
\[
 B_0(f/f(0))=e^{\alpha^2/4}+O(1/n),\qquad
 B_1(f/f(0))=(\alpha/2)e^{\alpha^2/4}+O(1/n).
\]
The Gaussian identities extend to complex \(\alpha\) by analyticity. These functionals are equal, and \(|e^{\alpha^2/4}|\ge e^{-16}\), whence \(\alpha=2+O(1/n)\). Combining with the real-part bound yields \(R\le n/4+O(1)\), proving (2).
