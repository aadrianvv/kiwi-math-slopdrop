# The triangle also minimizes planar seven-point convex position

Let \(p_n(K)\) be the probability that all \(n\) independent uniform points from a planar convex body \(K\) are vertices of their convex hull.

**Theorem.** For every planar convex body \(K\), \(p_7(K)\ge 17/675\), and equality holds exactly for triangles.

We use the general conditional identities (1)–(5) and the compactness argument of the [six-point manuscript](sylvester-six-shaking.md). Here the number \(m\) of interior abscissae is **five**, and the final index is \(f=6\). The proof of the conditional identities did not use \(m=4\).

For every pair of nonempty multisets \(P,Q\) of interior labels and endpoint degrees \(a,b\) satisfying \(|P|+|Q|+a+b=5\), the sign needed is
\[
  D(P,Q,a,b)-D(PQ,\varnothing,a,b)>0.
\]
Use the common denominator \(\Delta_{0f}\prod_{j-i\ge2}\Delta_{ij}\), exactly as for six points, with the six independent positive gaps \(x_{i+1}-x_i\). For each comparison, the [integer certificate](sylvester-shaking-certificate.py) additionally computes the intersection of the factor multisets of its surviving interval products. Removing that common factor preserves the sign, because every interval length is positive. After removal, every surviving term is expanded into a polynomial in the gaps. The packing radix is a power of two greater than the maximum polynomial degree \(m+\deg(\Delta_{0f}\prod_{j-i\ge2}\Delta_{ij})\); each factor can add only one to a single exponent. Exponent additions therefore cannot carry between the packed digits. For each comparison the resulting polynomial has only nonnegative coefficients and at least one nonzero coefficient.

Multisets are sorted since derivatives commute. Exchanging colors preserves \(D\) and its aligned comparison, and reflection of the abscissae exchanges \(a,b\), reverses the order of the gaps and sends every interior label \(k\) to \(f-k\). Thus the certificate needs only \(P\le Q\) lexicographically and \(a\le b\). Running it with [the command below](#replay) verifies:

| \(a\) | \(b\) | Comparisons | Nonzero coefficients | Sum of coefficients | Smallest nonzero | Largest |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 875 | 643833 | 242773862 | 1 | 65761 |
| 0 | 1 | 295 | 306300 | 160559572 | 1 | 60632 |
| 0 | 2 | 75 | 80510 | 87382410 | 1 | 67208 |
| 0 | 3 | 15 | 5309 | 595218 | 1 | 2908 |
| 1 | 1 | 75 | 117761 | 105447216 | 2 | 57576 |
| 1 | 2 | 15 | 23220 | 30954444 | 2 | 77418 |

The pure-color coefficients are unchanged by shaking. The mixed coefficients are all strictly improved before shaking, so the conditional \(p_7\) strictly decreases whenever both boundary profiles have a positive interior slope drop. To see the strictness in a single monomial, take one positive slope drop from each side and \(a=3,b=0\); the left endpoint width is positive. Four cyclic extreme points of a nontriangle supply a diagonal fibre whose two endpoints are extreme, and a positive-measure set of abscissa samples exhibits both strict drops. The same compactness argument then shows that any minimizer must be a triangle. Valtr's known value is \(2^7(18)!/((6!)^3(14)!)=17/675\).

### Replay

```sh
python3 sylvester-shaking-certificate.py 5
```

The argument uses the shaking program proposed by [Marckert–Rahmani](https://doi.org/10.1112/mtk.12110) as the setting. The new comparison is for arbitrary planar convex bodies at seven points, not just evaluation at a triangle. It does not settle the upper extremum or the all-sample-size problem.
