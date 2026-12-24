# The exact complex Littlewood \(4/3\) constant for two rows

Research manuscript. The proof and equality cases passed an independent adversarial audit; literature priority remains provisional. This is the entire \(2\times n\) strip, with sharp equality; the general complex Littlewood constant is not determined here.

For a complex matrix \(A=(a_{ij})\), put
\[
  \|A\|_{p,{\rm ent}}=\Big(\sum_{ij}|a_{ij}|^p\Big)^{1/p},
  \qquad
  \|A\|_{\infty\to1}=\max_{|x_i|,|y_j|\le1}\Big|\sum_{ij}a_{ij}x_i y_j\Big|.
\]
**Theorem.** For every complex \(2\times n\) matrix, \(n\ge1\),
\[
                 \|A\|_{4/3,{\rm ent}}\le \|A\|_{\infty\to1}.
\]
Thus the optimal constant \(L_{\mathbb C}(2,n)\) is 1. Apart from the zero matrix, equality occurs precisely for a matrix with one nonzero entry, or a zero-padded constant-modulus \(2\times2\) Hadamard matrix (two nonzero columns, all four entries of equal positive modulus, with orthogonal columns). The same holds by transposition for \(n\times2\).

## 1. A weighted segment inequality in the plane

For any finite list of nonnegative \(r_j\) and angles \(\phi_j\),
\[
  \max_\theta\sum_j r_j|\cos(\theta+\phi_j)|
       \ \ge\ 2^{-1/4}\left(\sum_j r_j^{4/3}\right)^{3/4}.             \tag{1}
\]
If the list is not all zero, equality requires exactly two nonzero \(r_j\), equal to each other, with directions perpendicular modulo \(\pi\).

Indeed the left side is the circumradius about zero of the planar zonogon
\(Z=\sum_j[-v_j,v_j]\), where \(v_j=r_j(\cos\phi_j,-\sin\phi_j)\). If the nonzero generators are not all parallel, a direction represented several times gives two opposite edges of \(Z\) of length twice the sum of those generator lengths; directions represented once give length \(2r_j\). Hence for \(p=4/3\),
\[
       2^{p+1}\sum_j r_j^p\ \le\ \sum_{e\subset\partial Z}|e|^p ,
\]
with strict inequality if positive generator lengths in the same unoriented direction were merged. In the parallel case (1) is strict because the left side is \(\sum r_j\).

For completeness, among centrally symmetric convex polygons in a disk of radius \(R\) centered at zero with at most any fixed even number of vertices, the \(p\)-perimeter \(\sum |e|^p\) for \(p=4/3\) is at most \(4(\sqrt2 R)^p\), with equality only at a square. A maximum exists in the following elementary sense. Take a maximizing sequence with a fixed number of vertices, label antipodal vertices in cyclic order, and pass to coordinatewise limits. If the limiting hull has interior, the limiting vertices lie on its boundary in the same cyclic order; deleting repetitions and merging collinear consecutive edges can only increase the \(p\)-perimeter. If the limiting hull is a segment of length \(L\le2R\), the sum of lengths of the limiting edges is \(2L\): project on the segment direction, use that the total projected variation along any convex polygon is twice its width, and pass to the limit. Each limiting edge has length at most \(L\), so its total \(p\)-perimeter is at most \(2L^p\), strictly below the square bound when \(R>0\). The single-point case is trivial. Thus it suffices to consider a genuine maximizing polygon with strictly convex vertices. If one vertex lies inside the disk, perturb it and its antipode together in a small ball, keeping convexity. The variable part of the objective is strictly convex in that vertex because \(p>1\), so it cannot attain a maximum in the interior of that ball. All vertices must then be on the circle.

For an inscribed centrally symmetric polygon, use the half arcs \(\theta_1,\dots,\theta_m\) subtended by its first half of edges, each \(\theta_i\ge0\), \(\sum_i\theta_i=\pi\), and put \(t_i=\theta_i/2\). The assertion reduces to
\[
              \sum_i f(t_i)\le 2^{1/3},\qquad
              f(t)=\sin^{4/3}t,\quad
              t_i\ge0,\quad\sum_i t_i=\pi/2.
\]
At a maximizer at most one positive \(t_i\) is below \(\pi/6\), since \(f\) is strictly convex there and two such coordinates admit a small joint variation at fixed sum. On \([\pi/6,\pi/2]\) it is concave. If there are three coordinates at least \(\pi/6\), they must all equal \(\pi/6\), giving \(3/2^{4/3}<2^{1/3}\). If there are at most two nonzero coordinates, concavity of \(x^{2/3}\) applied to their squared sines (which sum to 1) gives the bound, with two equal angles only. The remaining case has two large coordinates and one small \(s\in(0,\pi/6)\). By concavity of \(f\) on the large range their contribution is at most \(2f(t)\) with \(t=(\pi/2-s)/2\). The derivative of \(f(s)+2f(t)\) in \(s\) is \(f'(s)-f'(t)<0\) on this interval: since \(f'(u)^3=(4/3)^3\sin u\cos^3 u\), the ratio \(f'(s)^3/f'(t)^3=8z(1-2z)<1\), \(z=\sin^2 t\in(1/4,1/2)\). The value at \(s=0\) is \(2^{1/3}\). This proves the \(p\)-perimeter bound with its equality case. Applying it to \(Z\), taking \(p\)-th roots and tracking equality proves (1).

## 2. Ellipses reduce to segments without losing the exact constant

In column \(j\), let \(a_j,b_j\ge0\) be the moduli of the two entries. Set \(\delta_j=|a_j-b_j|\) and \(r_j=2\sqrt{a_jb_j}\). Maximizing first over the column phases and then over the relative row phase gives
\[
   \|A\|_{\infty\to1}
     =\max_\theta\sum_j \sqrt{\delta_j^2+r_j^2
                                    \cos^2(\theta+\phi_j)}             \tag{2}
\]
for suitable \(\phi_j\) (choose arbitrarily if \(a_jb_j=0\)). The angle \(\theta\) here is half the relative row phase; the summands are \(\pi\)-periodic.

Let \(c_0=2^{-1/4}\) be the segment constant in (1). For any independent choices \(0\le \alpha_j\le1\), Cauchy–Schwarz bounds the right side of (2) from below by
\[
     \sum_j \delta_j\sqrt{1-\alpha_j^2}
               + c_0\|(\alpha_jr_j)_j\|_{4/3},
\]
using (1) for the cosine parts. Dualize the last norm by \(z_j\ge0,\ \sum z_j^4\le1\), and optimize \(\alpha_j\) independently. This gives
\[
 \|A\|_{\infty\to1}
    \ \ge\ \sup_{\substack{z\ge0\\\|z\|_4\le1}}
                      \sum_j\sqrt{\delta_j^2+c_0^2r_j^2z_j^2}
    \ \ge\ \big\|(\sqrt{\delta_j^2+c_0^2r_j^2})_j\big\|_{4/3}.        \tag{3}
\]
For the last inequality, \(0\le z_j\le1\), so each square root is at least \(z_j\sqrt{\delta_j^2+c_0^2r_j^2}\), and then use the same duality again.

It remains to compare column norms by the exact scalar inequality
\[
          (a^{4/3}+b^{4/3})^{3/2}
                        \le (a-b)^2+2\sqrt2 ab .
\]
This is immediate when \(ab=0\). Otherwise divide by \(ab\) and set \(t=(a/b)^{1/3}\), \(s=t+t^{-1}\ge2\). It becomes
\[
                    (s^2-2)^{3/2}-s^3+3s\le2\sqrt2-2 .
\]
The left side equals the right side at \(s=2\) and is strictly decreasing, since its derivative is \(3(s\sqrt{s^2-2}-s^2+1)<0\). As \(\delta_j^2+c_0^2r_j^2=(a_j-b_j)^2+2\sqrt2 a_jb_j\), (3) gives the desired bound.

For equality, one nonzero column has operator norm \(a+b\) and gives equality only for one nonzero entry. With at least two nonzero columns, a norming vector \(z\) in the last step of (3) has \(0<z_j<1\) on each nonzero column, by the explicit Hölder equality vector. At any such column with \(\delta_j>0\), the pointwise inequality used there is strict. Hence equality forces \(\delta_j=0\) for every nonzero column. In that case (2) is exactly the segment expression (1), and the column coefficient norm is \(c_0\|r\|_{4/3}\). The equality case of (1) now gives two balanced columns of equal modulus and perpendicular segment directions. Their original relative row phases differ by \(\pi\), so the columns are orthogonal. Conversely such a scaled zero-padded Hadamard attains the inequality, as does a single entry.

## Prior and scope

This treats the complex form of [Littlewood's 1930 \(4/3\) inequality](https://doi.org/10.1093/qmath/os-1.1.164) in a complete rectangular regime. The general known upper constant is \(2/\sqrt\pi\) from Steinhaus Khintchine bounds; see [Núñez-Alarcón, Pellegrino and Seoane-Sepúlveda, *On the Bohnenblust–Hille inequality and a variant of Littlewood's \(4/3\) inequality*](https://doi.org/10.1016/j.jfa.2012.10.013). Recent [Eriksson, *Sharp Quantitative Stability of the Steinhaus \(L_1\)–\(L_2\) Khintchine Inequality, Finite-Dimensional Complex Littlewood \(4/3\) Bounds, and the Biunimodular Projective Geometry of \(U(n)\)*](https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/), Theorem 1.3, gives the exact \(2\times2\) constant and the constant-one inequality for unitaries, as well as a quantitative upper bound for general finite dimensions. Here the exact square two-by-two case is **not** new; the sought claim is arbitrary column count with two rows and the explicit equality classification. The method is a planar zonogon extremum and dual ellipse comparison, not a continuation of its Steinhaus stability estimates. Targeted exact searches for \(L_{\mathbb C}(2,n)=1\) and these extremizers did not yield the same statement; final priority remains provisional. No claim is made for every algebraic rank-two matrix (rank-two and two-row are different conditions) or for the unrestricted complex constant.
