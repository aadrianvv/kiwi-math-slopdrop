# A negative answer to general subgroup Hadwiger completeness, already for two parallelograms

Research draft, 16 December 2026. The proof has been independently checked; research priority remains provisional. This concerns **finite dissections by polytopal pieces only**. No nonexistence claim for arbitrary measurable pieces is made.

## 1. Question and result

For a subgroup \(\Gamma\subset\mathbb R^d\), Grepstad–Lev define \(H_\Phi(P,\Gamma)\) by summing the ordinary signed face-chain weight \(\omega_\Psi(P)\) over all *distinct* flags \(\Psi=\Phi+\gamma\), \(\gamma\in\Gamma\). At rank \(k\), a matching chain contributes its final \(k\)-face volume times all adjoining-side signs; vertex weight uses volume 1. Their [§5.2](https://arxiv.org/pdf/1404.0165#page=26) and [§7.1](https://arxiv.org/pdf/1404.0165#page=36) ask, in particular, whether agreement on all these invariants for equal-volume polytopes suffices for equidecomposition by translations from an arbitrary subgroup. They single out \(\mathbb Z^d+\mathbb Z\alpha\) for one totally irrational rotation. [Lev–Liu, §1](https://arxiv.org/pdf/1804.09920#page=5) establish the lattice case and recall the broader question. The companion positive result for a single totally irrational rotation does not extend to arbitrary subgroups.

**Theorem.** In the plane, put \(t=\sqrt[5]{2}\) and
\[
 u=(1,0),\quad v=(0,1),\quad
 w=(t,t^2),\quad z=(t^3,\tfrac32 t^4),\qquad
 \Gamma=\mathbb Zu+\mathbb Zv+\mathbb Zw+\mathbb Zz.
\]
For \(a,b\in\mathbb R^2\), let \(P(a,b)=\{sa+rb:0\le s,r\le1\}\). The two convex parallelograms
\[
 P(u,v),\qquad P(w,z)
\]
both have area one, and **every** proper \(\Gamma\)-Hadwiger invariant vanishes on both. Nevertheless there is no finite polytopal equidecomposition of one with the other by translations from \(\Gamma\).

Both determinants are 1, since \((3/2)t^5-t^5=1\). For either parallelogram, opposite edges correspond by a translation in \(\Gamma\). Their contributions to each translated flag orbit cancel with opposite top sign: the relative adjoining signs at the corresponding endpoints are unchanged. This covers both ranks 1 and 0. Alternatively pair the contributing face chains within a flag orbit by this edge translation; multiplicities are counted by chains, not by the number of translations realizing a flag.

## 2. Every line stabilizer is cyclic or trivial

The four generators are independent over \(\mathbb Q\). Indeed \(1,t,t^2,t^3,t^4\) are independent by Eisenstein's criterion applied to \(X^5-2\), and one may read first coordinates, then second coordinates. The group is therefore free abelian of rank four; it is also dense, since already \(1,t,t^2\) are rationally independent and \(\mathbb Z^2+\mathbb Zw\) is dense by Kronecker's theorem.

Write \(g_1=u,g_2=v,g_3=w,g_4=z\). For any two elements \(x=\sum x_i g_i,\ y=\sum y_i g_i\) of \(\Gamma\), let \(M_{ij}=x_i y_j-x_j y_i\). If \(x,y\) are collinear in the real plane, then
\[
 0=\det(x,y)=M_{12}+M_{34}+t^2 M_{13}
     +\tfrac32t^4 M_{14}-t M_{23}-t^3 M_{24}.
\]
Thus \(M_{13}=M_{14}=M_{23}=M_{24}=0\) and \(M_{12}=-M_{34}\). But the two-row minor identity
\[
 M_{12}M_{34}-M_{13}M_{24}+M_{14}M_{23}=0
\]
then gives \(M_{12}=M_{34}=0\) too. Hence the two integer coordinate vectors are rationally dependent. In particular the stabilizer \(H_L=\Gamma\cap\operatorname{dir}L\) of every affine line \(L\) is trivial or lies in a rational one-dimensional subspace of \(\mathbb Q^4\), and is therefore cyclic if nontrivial. The fact needed below is simply that **any alternating biadditive form on \(\Gamma\) vanishes on \(H_L\times H_L\)**.

## 3. A further additive invariant

Define the integer-valued alternating form
\[
 \omega(x,y)=x_1y_2-x_2y_1\qquad (x,y\in\Gamma),
\]
using generator coordinates, not ambient coordinates. Choose representatives of the point orbits of \(\Gamma\) in \(\mathbb R^2\) and let \(F(p)\in\Gamma\) be the displacement of \(p\) from its representative. Then
\[
 F(p+\gamma)=F(p)+\gamma\qquad(\gamma\in\Gamma).
\]
We construct a function \(c(p,q)\) on directed segments, additive under subdivision on a line, with
\[
 c(p+\gamma,q+\gamma)-c(p,q)
   =\omega(\gamma,F(q)-F(p)).
 \tag{1}
\]
No regularity of the auxiliary choices is needed.

For each orbit of affine lines choose a representative line \(L\). On \(L\) choose representatives of the \(H_L\)-orbits of points, and for such a representative \(p_0\) define
\[
 f_L(p_0+h)=\omega(h,F(p_0)),\qquad h\in H_L.
\]
It follows that \(f_L(p+h)-f_L(p)=\omega(h,F(p))\) on \(L\): the possible extra term vanishes by \(\omega(H_L,H_L)=0\). For any distinct points \(p,q\) on \(L\) and any \(\gamma\in\Gamma\), set
\[
 c(p+\gamma,q+\gamma)
  = f_L(q)-f_L(p)+\omega(\gamma,F(q)-F(p)).
 \tag{2}
\]
Every nondegenerate segment is represented this way since its supporting line is unique. Replacing \(\gamma\) by \(\gamma+h\) for \(h\in H_L\) replaces \(p,q\) by \(p-h,q-h\); the \(f_L\)-difference changes by \(-\omega(h,F(q)-F(p))\), while the last term changes by its negative. This verifies well-definedness. Put \(c(p,p)=0\). Equation (2) immediately gives (1), antisymmetry and
\[
 c(p,q)+c(q,r)=c(p,r)
\]
for collinear points, in particular across any subdivision.

For a triangle oriented counterclockwise define \(I\) as the sum of \(c\) around its boundary. Extend by summing over triangulations of planar polytopes, which may have holes, multiple components, or arbitrary real vertices. This is well defined and additive on finite polytopal subdivisions: refine the edges of any two triangulations at all intersections and endpoints of overlaps, and triangulate their common planar refinement. On each original triangle, subdivision does not change its boundary sum, since internal subedges cancel in opposite orientations and boundary subedges telescope. Thus both original sums equal the refined one. The same argument compares a dissection into general polytopal pieces after triangulating them. Interiors and boundaries are treated in the standard dissection convention: seams do not count as two-dimensional pieces. Equivalently the functional is defined on polytopal indicators modulo null sets, since the open two-dimensional cells of a finite arrangement determine such an indicator.

By (1) a \(\Gamma\)-translation of a triangle changes its boundary sum by the telescoping sum of \(\omega(\gamma,F(q)-F(p))\) around the cycle, which is zero. Therefore \(I\) is invariant under translations in \(\Gamma\) on every piece, and two \(\Gamma\)-equidecomposable polytopes must have the same \(I\).

If \(a,b\in\Gamma\) and \(\det(a,b)>0\), the positively oriented parallelogram based at \(p\) has successive vertices
\(p,p+a,p+a+b,p+b\). Comparing opposite directed edges by (1) gives
\[
 \begin{aligned}
 I(p+P(a,b))
 &=c(p,p+a)+c(p+a,p+a+b)\\
 &\hspace{8mm}-c(p+b,p+a+b)-c(p,p+b)\\
 &=\omega(a,b)-\omega(b,a)=2\omega(a,b).
 \end{aligned}
\]
Hence \(I(P(u,v))=2\) but \(I(P(w,z))=0\). This proves the theorem. \(\square\)

The obstruction is the difference of two independent exterior area symbols with the same real determinant. It has no conflict with the one-rotation case: here there are two additional generators beyond \(\mathbb Z^2\). It also does not apply automatically to dissections by arbitrary measurable pieces, for which the finite polygonal boundary construction is not defined.
