# A dimension-free planar projection bound for Euclidean reduced bodies

**Theorem.** Every reduced Euclidean convex body \(K\subset\mathbb R^d\), \(d\ge2\), has an orthogonal two-dimensional projection of diameter at most \(\varphi\Delta(K)\), where \(\Delta(K)\) is its minimum width and \(\varphi=(1+\sqrt5)/2\). Moreover the factor is at most \(\sqrt2\) if one can choose two maximally separated minimum-width normal lines and consistently orient all minimum normals to have nonnegative inner product with both selected unit normals. In particular this holds if the projective angular diameter of the minimum normals is \(<\pi/3\), or is \(\pi/2\).

[Lassak, *On the smallest disk containing a planar reduced convex body*, Arch. Math. 80 (2003), printed p.559](https://www.researchgate.net/publication/227326714_On_the_smallest_disk_containing_a_planar_reduced_convex_body) ([publisher DOI](https://doi.org/10.1007/s00013-003-4618-z)) suggests the sharper universal projection bound \(\sqrt2\) after disproving the corresponding whole-body diameter bound in higher dimensions. This is a dimension-free partial toward that projection question, not a proof of \(\sqrt2\) in the remaining cases, and not a sharpness claim for \(\varphi\). The planar case is already known from Lassak's whole-body sharp theorem.

## 1. Minimum-direction chords and the consistent case

Scale so \(\Delta(K)=1\). The minimum normal lines form a compact subset of projective space, with distance between lines the smaller angle. Every extreme point of \(K\) is an endpoint of a unit chord parallel to a minimum normal, by [Lassak–Martini, *Reduced Convex Bodies in Finite Dimensional Normed Spaces*, Theorem 1](https://doi.org/10.1007/s00025-014-0384-4) ([author full text](https://www.researchgate.net/publication/271736741_Reduced_Convex_Bodies_in_Finite_Dimensional_Normed_Spaces_A_Survey)); this is the only use of reducedness beyond the next observation. The normal-line set is not a singleton. Otherwise all extreme points occur in paired opposite ends of parallel unit vertical chords, so \(K=A\times[0,1]\) for a full-dimensional \(A\subset\mathbb R^{d-1}\), by taking the closed convex hull. If \(\Delta(A)=1\) there is another minimum normal; if \(\Delta(A)>1\), one can shrink \(A\) slightly and leave \(\Delta(A\times[0,1])=1\), contradicting reducedness. The case \(\Delta(A)<1\) is excluded by a horizontal width.

Choose a maximally separated pair of minimum normal lines, represented by unit \(u,v\) with \(u\cdot v=c=\cos\theta\in[0,1)\). Every unit minimum normal \(w\) satisfies \(|u\cdot w|,|v\cdot w|\ge c\). In the plane of \(u,v\), use the two oblique coordinates \(u\cdot x,v\cdot x\), translated so the unit supporting strips have coordinate intervals \([-1/2,1/2]\). A coordinate displacement \((X,Y)\) has squared length
\[
             \frac{(X+Y)^2}{2(1+c)}+\frac{(X-Y)^2}{2(1-c)} .
 \tag{1}
\]
The two strips alone consequently give a projection diameter at most \(\sqrt{2/(1-c)}\).

If every \(w\) can be oriented so both scalar products are \(\ge c\), every projected extreme point is in one of the opposite corner squares \([c-1/2,1/2]^2\) and \([-1/2,1/2-c]^2\). Indeed, its counterpart on a unit thickness chord is a point of \(K\), so a positive endpoint is at least \(c-1/2\) in each coordinate, and a negative endpoint is at most \(1/2-c\). For two points in the same square, (1) is at most \(2(1-c)\); for opposite squares evaluate (1) on the four vertices of the displacement rectangle \([2c-1,1]^2\), giving at most \(2/(1+c)\). By convexity the same diameter bound holds on the convex hull of the projected extreme points. Thus the diameter is at most \(\sqrt{2/(1+c)}\le\sqrt2\). Consistent orientation is automatic for \(\theta<\pi/3\): orient \(w\) within \(\theta\) of \(u\); if \(w\) were within \(\theta\) of \(-v\), their separation \(\pi-\theta\) would be at most \(2\theta\). The endpoint \(\theta=\pi/2\) is handled directly by the two perpendicular unit strips.

## 2. A third strip in the inconsistent case

Now \(c>0\). Failure of consistent orientation gives a third minimum line whose representatives together with those of the selected pair can be signed to obtain three vectors \(a_1,a_2,a_3\) with \(a_i\cdot a_j\le-c\) for \(i\ne j\): orient \(w\) so \(u\cdot w\ge c\), then use \(-u,v,w\). If the three vectors are independent let \(H=\operatorname{span}(a_i)\), define \(T:H\to\mathbb R^3\) by \(Tx=(a_i\cdot x)_i\), and set \(z_i=T^{-1}e_i\), \(g=\sum_i z_i\). The projection of the difference body \(K-K\) to \(H\) is inside \(T^{-1}[-1,1]^3\). On further orthogonally projecting onto \(E=H\cap g^\perp\), the parallelepiped vertices give \(0\) and \(\pm2P_E z_i\).

The triangle with vertices \(a_i\) lies in a plane parallel to \(E\), since \(a_i\cdot g=1\). If its altitude from \(a_i\) is \(h_i\), then \(|P_E z_i|=1/h_i\): the scalar products of \(P_Ez_i\) with its edge differences \(a_j-a_k\) are \(\delta_{ij}-\delta_{ik}\), so it is the gradient of its \(i\)-th affine barycentric coordinate. To bound the altitudes, put \(-a_i\cdot a_j=b_{ij}\ge c\). Gram nonnegativity gives, for any pair \(i,j\),
\[
  0\le 1-b_{ij}^2-b_{ik}^2-b_{jk}^2-2b_{ij}b_{ik}b_{jk}
     \le (1+b_{ij})(1-b_{ij}-2c^2),
\]
so the triangle's squared side lengths belong to \([2+2c,4-4c^2]\). For fixed base of length \(L\) and adjacent side lengths \(B,C\), an altitude squared is
\[
 h^2=B^2-\left(\frac{L^2+B^2-C^2}{2L}\right)^2 .
\]
It is nondecreasing in each adjacent squared length on the given box: the foot coordinate in parentheses lies in \([0,L]\) because \(|B^2-C^2|\le (4-4c^2)-(2+2c)\le L^2\). Substituting \(B^2=C^2=2+2c\) and \(L^2\le4-4c^2\) gives \(h^2\ge(1+c)^2\). Hence \(\operatorname{diam}(P_EK)=\max_{x\in K-K}|P_E x|\le 2/(1+c)\).

If the triple has rank two and \(d\ge3\), perturb one of its vectors toward an orthogonal direction and normalize, retaining pairwise obtuseness. For the fixed compact \(K-K\) the perturbed strip bounds are at most \(1+o(1)\), and the smallest absolute dot product tends to \(c\); apply the independent estimate to this rescaled difference body. Compactness of the planar Grassmannian and continuity of projected diameter give the same bound in the limit. No generalized chord property for the perturbed normals is used.

Combining this with the two-strip bound yields
\[
 \operatorname{diam}(P_EK)
 \le \min\left\{ \sqrt{\frac{2}{1-c}},\,\frac{2}{1+c}\right\}
 \le \frac{1+\sqrt5}{2}
\]
for a suitable plane (choose the better of the two constructed planes). The first bound is increasing and the second decreasing and they meet at \(c=\sqrt5-2\). This proves the claimed result after scaling. A focused search found no matching universal constant in the primary literature; the sharp planar theorem, the minimum-direction chord lemma, and the original projection question are all prior.

## 3. The lower benchmark is sharp in every dimension

The positive-orthant sector \(K_0=B_d\cap\mathbb R^d_+\) of the Euclidean unit ball is a known reduced body ([Lassak, *Area of reduced polygons*, p.349](https://publi.math.unideb.hu/paper/1046/download/10_5486_PMD_2005_3159.pdf#page=1)). For each unit vector \(u\), let \(u_+,u_-\) be its coordinatewise positive and negative parts, both nonnegative. Then \(h_{K_0}(u)=|u_+|\) and
\[
  w_{K_0}(u)=|u_+|+|u_-|\in[1,\sqrt2].
\]
The lower endpoint is attained on a coordinate direction, so \(\Delta(K_0)=1\). On the unit circle of every two-dimensional subspace \(E\), the continuous odd function \(u\mapsto |u_+|^2-|u_-|^2\) has a zero. There the width equals \(\sqrt2\); orthogonal projection to \(E\) preserves the widths along \(E\), and diameter is their maximum. Thus **every** planar projection of \(K_0\) has diameter \(\sqrt2\). The best universal factor is therefore in \([\sqrt2,\varphi]\) in every dimension \(d\ge3\), and equals \(\sqrt2\) in the plane.
