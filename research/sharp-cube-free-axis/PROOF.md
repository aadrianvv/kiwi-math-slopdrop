# Sharp symmetric slicing with a free axis

Research draft. Proposed proof, pending independent review.

For a convex body \(K\subset\mathbb R^n\) of positive volume \(V\), write
\[
             L_K=\frac{(\det\operatorname{Cov}(X))^{1/(2n)}}{V^{1/n}},
                        \qquad X\sim{\rm Unif}(K).
\]
This is affine invariant. Call a body **1-symmetric** if it is invariant under all coordinate sign changes and permutations.

**Theorem.** Let \(n\ge3\), \(K=-K\), and suppose \(K\) is invariant under the signed permutations of the **last \(n-1\)** coordinates. Then
\[
                             L_K\le\frac1{\sqrt{12}}.               \tag{1}
\]
Equality holds exactly for parallelepipeds within the class. In fact equality requires a product of an interval in the first coordinate with a 1-symmetric parallelepiped in the others. For \(n\ge4\) this second factor must be a coordinate cube. In particular, among bodies with the full signed permutation group, the coordinate cube, up to scale, is the unique extremizer for every \(n\ge3\).

This is a restricted sharp result on the **centrally symmetric** strong slicing conjecture; see [Kipp, (1.2)](https://arxiv.org/pdf/2407.01353#page=2) and [Klartag–Lehec, introduction](https://arxiv.org/pdf/2412.15044#page=3). It does not require uniform curvature, a polytope, or a fixed shape of the sections. We do not prove the conjecture for all unconditional or centrally symmetric bodies. The separate strong simplex assertion for unrestricted bodies, the subject of [*A sharp entropy bound and the simplex inequality for isotropic constants*](https://github.com/openai/math/blob/main/preprints/A-sharp-entropy-bound-and-the-simplex-inequality-for-isotropic-constants-October-5-2026/isotropic-simplex.pdf), gives a different, larger constant in these dimensions and is not used here.

The mechanism is a section induction. The entropy order it requires is fixed by the section dimension. The seven small section dimensions not covered by the general log-concave entropy bound are addressed in §2 by power-concavity and a finite coefficient calculation.

## 1. Induction from an entropy bound

For a density \(p\) and \(\alpha>1\) set
\[
                  H_\alpha(p)=\frac{\log\int p^\alpha}{1-\alpha}.
\]
We use the following statement.

**Lemma.** For every integer \(k\ge2\), suppose \(p\) is an even probability density on a bounded interval centered at zero, positive in its interior, and \(p^{1/k}\) is concave on that interval. If \(\sigma^2=\int t^2p(t)\,dt\), then
\[
                   \exp H_{1+2/k}(p)\ \ge\ \sqrt{12}\,\sigma .       \tag{2}
\]
Equality holds only for a uniform density, up to null sets.

For the two-dimensional induction base, the planar centrally symmetric inequality is [Meckes, Corollary 2.10 in the preprint](https://arxiv.org/pdf/math/0305411#page=5); the equality assertion is also classical, by [Saroglou, §3, Theorem 3.1 and its application to the planar power moments](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/characterizations-of-extremals-for-some-functionals-on-convex-bodies/E4A1908B28E5B5FA2616CC5B533C8FE7). Indeed for independent uniform points \(X,Y\) of an origin-symmetric planar body, \(\mathbb E\det(X,Y)^2=2\det\operatorname{Cov}(X)\). Thus the area-squared moment of the triangle with those points and zero, normalized by squared body area, is \(L_K^4/2\).

Now put \(k=n-1\). For interior heights \(t\) on the first axis, let \(K_t\) be the section in the other coordinates, and \(p(t)=|K_t|/V\). This is the density of \(X_1\); the Brunn–Minkowski inequality gives concavity of \(p^{1/k}\). The hypotheses give \(K_{-t}=K_t\), and each \(K_t\) is 1-symmetric. The conditional mean of the other coordinates is zero, and their conditional covariance is \(s(t)^2 I_k\) for some scalar \(s(t)>0\). By the planar base or the induction hypothesis,
\[
                       12s(t)^2\le |K_t|^{2/k}.
\]
With \(\sigma^2=\mathbb E X_1^2\) and \(\tau^2=\mathbb E X_2^2\), integrate to get
\[
      12\tau^2\le V^{2/k}\int p^{1+2/k}
            =\big(V e^{-H_{1+2/k}(p)}\big)^{2/k}.
\]
Hence \(V\ge(\sqrt{12}\tau)^k\sqrt{12}\sigma\) by (2), precisely (1) since the covariance is diagonal.

For equality, \(p\) is uniform. The sections are nested in decreasing order for \(t\ge0\) by convexity and \(K_{-t}=K_t\). Equal volumes at all interior heights (by continuity there) imply equal bodies. Taking the closure gives the product, since the interior is dense in \(K\). The common section is an equality case in the preceding dimension. If the original body is itself 1-symmetric then the product property holds on **each** coordinate axis, giving a coordinate cube: the coordinates of any point can be replaced one at a time by any allowed value. Applying this observation also to the common section of dimension at least three proves all equality claims. Conversely every parallelepiped has the cube constant.

The scalar covariance along the sections matters. Averaging the same determinant inequality for general sections would not upper-bound the determinant of their averaged covariance.

## 2. The one-dimensional estimate

For \(k\ge9\) the lemma is a direct consequence of [Białobrzeski–Nayar, Theorem 1](https://arxiv.org/pdf/2108.10100#page=2), since \(p\) is log-concave. Their uniform range has strict uniqueness at \(\alpha>1\) with \(\alpha^{2/(\alpha-1)}>6\). Here \((1+2/k)^k\ge (11/9)^9>6\). For \(2\le k\le8\), the log-concave theorem alone does **not** supply the desired constant. We use a variation in the spirit of the degrees-of-freedom reductions for log-concave densities in that work, but with the concave power as the parameter.

On the positive half-interval \([0,b]\), let \(a\) be nonnegative, nonincreasing, concave and not identically zero, positive in the interior. Use its limiting values at the ends. Define
\[
              A=\int a^k,\qquad B=3\int x^2a^k,\qquad C=\int a^{k+2}
\]
over this interval. For \(p(t)=a(|t|)^k/(2A)\) on \([-b,b]\), (2) is exactly
\[
                            B C^k\ \le\ A^{k+3}.                    \tag{3}
\]
Indeed \(\sigma^2=B/(3A)\), and the squared exponential on the left in (2) is \(4A^{k+2}/C^k\).

### Reduction to one drop of the slope

The ratio in (3) is invariant under independent positive rescalings of the two axes. Its maximum is attained: set \(b=a(0)=1\) and use \(1-x\le a(x)\le1\), local compactness for concave functions in the interior, and dominated convergence in all three integrals. Restore the limiting values at the endpoints.

For a maximizer, the nonnegative measure of slope drops, including the initial drop from zero slope at \(0\), can be written \(\mu\) on \([0,b)\), so
\[
                  a(x)=a(0)-\int_{[0,b)}(x-y)_+\,d\mu(y)
                       \qquad(0\le x<b).
\]
This follows by integrating the nonincreasing right derivative, whose initial value is finite since \(a\) is nonincreasing and concave. The measure is locally finite; no finite total bound at \(b\) is needed.

If \(\mu\) has at least two support points, take two disjoint relatively compact Borel sets of positive measure near them. The constant function and the two functions obtained by integrating \((x-y)_+\) against the respective restrictions of \(\mu\) are bounded, continuous and linearly independent (compare slope-drop measures, including the initial atom). For any linear combination \(h\), \(a+uh\) remains concave and nonincreasing for all sufficiently small \(u\) of either sign, because the two restricted measures are dominated by \(\mu\). Choose a nonzero combination with
\[
                  \int a^{k-1}h=\int x^2a^{k-1}h=0.
\]
Use the competitor
\[
                a_u=\left(a^{k-1}(a+uh)_+\right)^{1/k}
\]
on the closure of its positive interval, which starts at 0. It is nonincreasing and concave there by concavity and coordinate monotonicity of the weighted geometric mean; the endpoint of the interval may move. Where clipping occurs, \(a\le |u|\|h\|_\infty\), on a set of length \(O(|u|)\) by the lower chord \(a(x)\ge a(0)(1-x/b)\). Hence both \(A_u=A+O(|u|^{k+1})\) and \(B_u=B+O(|u|^{k+1})\).

For \(C_u\), apply convexity of \(z\mapsto (z_+)^{1+2/k}\) to \(z=a^k+ua^{k-1}h\) over the original interval. Its tangent lower bound has a strictly positive quadratic improvement on a fixed interior subinterval where \(a\) and \(|h|\) are bounded below. Thus \(C_u\ge C+u\ell+c_0 u^2\) for some real \(\ell\), \(c_0>0\), for all small \(u\). Choose the sign with \(u\ell\ge0\). Since \(k+1>2\), this strictly increases \(BC^k/A^{k+3}\), impossible.

Consequently a maximizer is either constant or, after rescaling, of the form
\[
             a(s)=1-(s-c)_+,\quad 0\le s\le c+d,
                      \qquad c\ge0,\quad 0<d\le1.                 \tag{4}
\]
The remaining check excludes every nonconstant profile (4) from equality.

### Exact polynomial certificate

For \(d<1\) put \(t=d/(1-d)>0,\ x=(1+t)c\ge0\). Multiply both axes in (4) by \(1+t\). This gives a plateau of height \(1+t\) and length \(x\), followed by a tail of height \(1+t-y\) over \(0\le y\le t\), where \(y\) is measured from the end of the plateau. Define the polynomials
\[
 M_{j,r}=\int_0^t y^r(1+t-y)^j\,dy
     =\sum_{i=0}^j\binom ji\frac{t^{i+r+1}}{(i+r+1)\binom{i+r}r}.
\]
Expand \(1+(t-y)\) and integrate the beta monomials to obtain this formula. For the rescaled profile,
\[
 \begin{aligned}
    A&=x(1+t)^k+M_{k,0},\\
    B&=x^3(1+t)^k+3x^2M_{k,0}+6xM_{k,1}+3M_{k,2},\\
    C&=x(1+t)^{k+2}+M_{k+2,0}.
 \end{aligned}
\]
Let \(D=\operatorname{lcm}(1,\ldots,k+3)\) and \(N=(k+1)(k+3)\). The exact expansion
\[
                P=(DA)^{k+3}-D^2(DB)(DC)^k
                 =D^{k+3}(A^{k+3}-BC^k)
\]
has only nonnegative coefficients, and a **positive** coefficient of \(t^N\), in each of the seven cases. The following is the complete size check (zero terms removed):

| \(k\) | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(N\) | 15 | 24 | 35 | 48 | 63 | 80 | 99 |
| positive terms | 50 | 108 | 196 | 320 | 486 | 700 | 968 |

For reproducibility, [check_coefficients.py](check_coefficients.py) performs the full check with integer arithmetic only. Run it with Python 3.9+; it verifies all divisions exactly, forms products by adding exponent pairs and summing coefficient products, checks all signs, the degree bound \(N\), and the pure leading term. The finite check is part of the proof, not a sample of the continuous parameters.

For \(t>0\) this proves strict positivity. At the omitted endpoint \(d=1\), keep \(c\) fixed, put \(x=(1+t)c\) and divide \(P\) by \(D^{k+3}(1+t)^N\). This undoes the rescaling in \(A^{k+3}-BC^k\) since \(A\) scales by \((1+t)^{k+1}\) and \(B,C\) by \((1+t)^{k+3}\). The pure term \(t^N\) alone gives a strictly positive lower bound in the limit \(t\to\infty\). By continuity strictness holds also there. Constant profiles do give equality, proving (3), the lemma and the theorem.
