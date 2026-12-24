# Sharp rectangular sandwiches for centrally symmetric bodies

Research proof, December 2026. [Lassak, *Approximation of convex bodies by rectangles*, Geom. Dedicata 47 (1993), 111–117, last paragraph on p. 117](https://www.researchgate.net/publication/226343790_Approximation_of_convex_bodies_by_rectangles), DOI [10.1007/BF01263495](https://doi.org/10.1007/BF01263495), conjectured that the worst homothetic rectangular sandwich ratio for centrally symmetric convex bodies in \(\mathbb R^n\) is \(n\), and specifically proposed a coordinate cross-polytope with axis length ratio two between consecutive axes. We prove the value \(n\) and give an attained extremal family with larger axis separations. The exact powers-of-two example is not asserted here. The [Lassak–Szarek survey, Problem 29, p. 51](https://arxiv.org/pdf/2611.21947#page=51) asks for the upper bound \(n\) for *all* convex bodies, which is a different unrestricted question; its reported Makeev result allows relative rotations of the two boxes, not only homotheties.

Write \(r(K)\) for the infimum of ratios \(\lambda\) of orthogonal rectangular boxes \(P\subset K\subset h_\lambda P\) related by a homothety, and \(r'(K)\) for the version with the two centers equal. If \(K=-K\), the boxes can both be centered by averaging each inclusion with its negative, so \(r=r'\).

**Theorem.** For every \(n\ge2\),
\[
                    \sup_{K=-K}r(K)=\sup_{K=-K}r'(K)=n.
\]
Indeed let \(a_{j+1}\ge16n^2 a_j>0\) for \(j<n\) and \(K=\{x:\sum_j|x_j|/a_j\le1\}\). Then \(r(K)=n\), and only its coordinate axes, up to permutation and sign, give an optimal rectangular orientation.

**Proof.** John's ellipsoid theorem gives \(E\subset K\subset\sqrt n E\) for symmetric \(K\). In the principal-axis frame of \(E\), the box with half-side lengths equal to its semiaxes divided by \(\sqrt n\) lies in \(E\); its \(n\)-dilate contains \(\sqrt n E\). Thus \(r(K)\le n\).

For the displayed cross-polytope put \(D=\operatorname{diag}(a_j)\). Let \(U=(u_{ji})\) be the orthogonal matrix whose columns are a rectangular frame. The minimal circumscribed centered box in that frame has half-length \(h_i=\max_j a_j|u_{ji}|\) along column \(i\). Any sandwich of ratio \(\lambda\) in this orientation must fit its \(1/\lambda\)-dilate in \(K\), and that condition is also sufficient. Hence the exact best ratio in the orientation is
\[
            \lambda(U)=\|D^{-1}U\operatorname{diag}(h_i)\|_{\infty\to1}.
                                                                            \tag{1}
\]
In particular the coordinate frame gives \(n\).

Assume \(\lambda(U)\le n\), and write \(L=16n^2\). Each individual entry of the matrix in (1) is bounded by \(n\). For any \(j<k\) and column \(i\), using \(h_i\ge a_k |u_{ki}|\) gives
\[
                         |u_{ji}u_{ki}|\le n a_j/a_k\le n/L.             \tag{2}
\]
A largest-magnitude entry in each column has magnitude at least \(1/\sqrt n\), so the others have magnitudes at most \(n^{3/2}/L\). Consequently the largest magnitude is greater than \(3/4\), indeed greater than \(1/\sqrt 2\), by the unit column norm. The dominant rows are distinct, by the unit row norm. Permute and change signs of columns so that \(u_{ii}>3/4\) in each column. Using (2) again gives
\[
            \delta:=\max_{i\ne j}|u_{ij}|\le 2n/L\le1/(8n).
\]
If \(\delta=0\) we are in the coordinate frame. Otherwise some *upper*-triangular entry \(u_{ij}\), \(i<j\), has magnitude at least \(\delta/2\). If a lower entry \(u_{ji}\) realizes the maximum, the identity from orthogonality of columns \(i,j\),
\[
             u_{ii}u_{ij}+u_{jj}u_{ji}=-\sum_{k\ne i,j}u_{ki}u_{kj},
\]
gives this conclusion, since \(u_{jj}>3/4,\ u_{ii}\le1,\ (n-2)\delta\le1/8\).

Shrink the half-lengths in (1) from \(h_i\) to \(a_i u_{ii}\) and put \(M=D^{-1}U\operatorname{diag}(a_i u_{ii})\). This only shrinks the image of the input box, so \(\lambda(U)\ge\|M\|_{\infty\to1}\). With the pair \(i<j\) just found,
\[
     |M_{ij}+M_{ji}|\ \ge\ (3L/8-1/L)\delta\ \ge\ L\delta/4.
\]
For any real matrix \(M\), and any pair \(i<j\),
\[
            \|M\|_{\infty\to1}\ge \max_{s\in\{\pm1\}^n}s^{\mathsf T}Ms
                            \ge \operatorname{tr} M+|M_{ij}+M_{ji}|.
\]
The last inequality averages independent uniform signs except for conditioning \(s_i s_j\) to give the positive sign of \(M_{ij}+M_{ji}\), killing every other off-diagonal term. Finally \(\operatorname{tr} M=\sum_i u_{ii}^2\ge n-n(n-1)\delta^2\). Since \(n(n-1)\delta < L/4\), the inequalities give \(\lambda(U)>n\), a contradiction. Thus every frame with \(\lambda(U)\le n\) is a signed coordinate permutation, completing the proof. \(\square\)

Prior scope: the 1993 source proves the upper bound by John's theorem and explicitly asks whether it is sharp in the symmetric class. The argument here derives attained equality in every dimension without claiming the source's more precise axis-ratio-two example. Searches for the specific homothetic rectangular symmetric extremal problem found only the original conjecture and neighboring work on arbitrary affine boxes or independently rotated boxes.