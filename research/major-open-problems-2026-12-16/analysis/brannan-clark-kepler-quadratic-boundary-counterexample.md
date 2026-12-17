# The minimal-degree matrix-preserver cone need not have a quadratic boundary

17 December 2026. Research note, independently proof-checked. This concerns ordinary polynomial evaluation on entrywise nonnegative matrices. It is not a claim about Schur powers or quadratic matrix positivity.

[Brannan–Clark–Kepler, Conjecture 6.1 and the sentence immediately following it](https://arxiv.org/pdf/2402.04508#page=9) propose a description of the boundary of \(\mathcal P_{n,2n}\) by finitely many quadratic forms. We disprove precisely that quadratic-boundary assertion at \(n=2\), in the strong sense that the boundary of \(\mathcal P_{2,4}\) is **not even contained in the union of finitely many zero sets of nonzero (not necessarily homogeneous) polynomials of degree at most two** in coefficient space. In particular no finite system or Boolean combination of quadratic sign tests describes the cone.

The displayed sentence in the source is not a well-defined equivalence by itself: read literally as just a one-way implication from some polynomial inequalities, it is trivially met by the nonnegative-coefficient orthant. The statement here concerns the authors' explicit quadratic-boundary gloss, not a claim that arbitrary-degree semialgebraic descriptions are impossible (real quantifier elimination gives those), or the separate volume conjectures 5.7–5.8.

## 1. An open boundary patch

Write
\[
 p(x)=a_0+a_1x+a_2x^2+a_3x^3+a_4x^4
\]
on the open coefficient region
\[
 a_0,a_1,a_3,a_4>0,\qquad -2\sqrt{a_0a_4}<a_2<0.
\]
We use the exact [Bharali–Holtz, Theorem 13](https://arxiv.org/pdf/math/0511325#page=10) criterion, reproduced for polynomials by [Clark–Paparella, p. 1 equations (1), (3)](https://arxiv.org/pdf/2109.13365#page=1): an ordinary real polynomial preserves entrywise nonnegative \(2\)-by-\(2\) matrices iff
\[
 p(x+y)\ge p(x-y)\quad(x,y\ge0),\qquad
 A p(-d)+d p(A)\ge0\quad(A\ge d\ge0).
\]
The first condition means exactly that \(p\) is increasing in the non-strict sense on \([0,\infty)\) and \(p(u)\ge p(-u)\) for \(u\ge0\). Indeed \(A=x+y\ge |x-y|\), and all pairs \(A\ge |x-y|\) of arguments occur. The comparison with \(p(-u)\) is automatic from \(a_1,a_3>0\). For the second condition \(d=0\) is immediate and otherwise division by \(A d(A+d)\) gives
\[
 \frac{a_0}{Ad}+a_2+a_3(A-d)
             +a_4\big[Ad+(A-d)^2\big] >0,
\]
using the strict lower bound on \(a_2\) and arithmetic–geometric mean for the first and fourth-power product terms. Thus in the open region, membership is exactly \(p'(x)\ge0\) for \(x\ge0\).

Since \(p''(x)=2a_2+6a_3x+12a_4x^2\) is strictly increasing on \([0,\infty)\) and starts negative, \(p'\) has a unique minimizer \(t>0\). A relatively open part of the actual coefficient-space boundary now has the four-parameter form
\[
 \begin{split}
 a_0&=u,\qquad a_3=v,\qquad a_4=w,\\
 a_2&=-3vt-6wt^2,\qquad a_1=3vt^2+8wt^3,\\
 t,v,w&>0,\qquad u>(3vt+6wt^2)^2/(4w).
 \end{split} \tag{1}
\]
Indeed \(p''(t)=p'(t)=0\), and altering \(a_1\) by arbitrarily small positive or negative amounts keeps the strict background conditions while moving into or out of the cone. The domain of the four parameters in (1) is a nonempty open set in \(\mathbb R^4\).

## 2. No nonzero quadratic polynomial vanishes on this patch

Suppose such a polynomial \(Q(a_0,a_1,a_2,a_3,a_4)\) vanishes on (1). After substituting its parameterization, it is identically zero as a polynomial in \(u,v,w,t\), since it vanishes on an open set. The following substitutions into the identity are consequently entitled even though \(v=0\) or \(w=0\) fall outside the original open parameter domain.

- Set \(v=0\). Then \(a_1=8wt^3,\ a_2=-6wt^2,\ a_4=w\). In the quadratic part independent of \(u\) the six monomials in \(a_1,a_2,a_4\) give the six distinct powers \(t^6,t^5,t^4,t^3,t^2,1\) times \(w^2\). Linear terms in these three variables, and their multiples by \(u\), likewise give distinct powers in their respective \(u,w\) degrees. Hence \(Q\) is identically zero on the hyperplane \(a_3=0\), and in particular has no \(a_2^2\) term.
- Set \(w=0\). Then \(a_1=3vt^2,\ a_2=-3vt,\ a_3=v\). The only possible cancellation among the six monomials of degree two in \(a_1,a_2,a_3\) is at \(v^2t^2\), between \(a_2^2\) and \(a_1a_3\). Since the former coefficient is already zero, all six coefficients vanish. The linear and \(u\)-dependent coefficients again vanish by distinct powers. Thus \(Q\) vanishes identically on \(a_4=0\).

It follows that \(Q\) is a constant multiple of \(a_3a_4\), and (1) forces that constant to be zero. Finally, if finitely many nonzero quadratics covered the boundary by their zero sets, the product of their pullbacks to (1) would vanish on the open parameter domain and so be identically zero. Since the polynomial ring has no zero divisors, one pullback would vanish identically, the contradiction just proved. The same reasoning applies to affine-linear tests. At any point where none of a finite set of sign polynomials is zero, its strict sign pattern is locally constant, so no Boolean combination of those tests can have other boundary points.

A bounded search on the exact conjecture number and its quadratic-boundary wording identified the original source and no prior refutation. The order-two functional criterion itself, the essential input, is prior as cited. This is a short obstruction, not a new characterization of all \(\mathcal P_{n,2n}\).
