# Inscribed d-polytopes with d+3 vertices: the cyclic maximum and exclusion in every even dimension d≥4

Let \(d=2q-2\) be even and \(m=d+3=2q+1\). In the class of combinatorially cyclic \(d\)-polytopes with precisely \(m\) vertices on the unit sphere, the unique volume maximizer up to orthogonal maps is the full-circle trigonometric cyclic polytope
\[
 {\cal C}_{d,m}=\operatorname{conv}\left\{
 \sqrt{2/d}\,(\cos(2\pi h i/m),\sin(2\pi h i/m))_{h=1}^{q-1}
 : i=0,\ldots,m-1\right\}.
\]
Its exact volume is
\[
 V_{\rm cyc}(d)
 =\frac{\sqrt m}{d!\,2\sin(\pi/m)}\,\left(\frac md\right)^{d/2}.
                                                               \tag{1}
\]
For every even \(d\ge4\), this is strictly smaller than the volume of the free sum of three unit-circumradius regular simplices with dimensions as equal as possible in mutually orthogonal subspaces. Combined with Horváth–Lángi's Theorem 3, those free sums are the only unrestricted maximizers for \(d+3\) inscribed vertices in every \(d\ge3\); their odd-dimensional case was already known. When \(d=2\) all pentagons are combinatorially cyclic and the maximum is the usual regular pentagon.

**Exact scope and credit.** [Horváth–Lángi, Monatsh. Math. 181 (2016), 341–354, author preprint §5](https://arxiv.org/pdf/1402.6496#page=9) ask in Problem 1 for the cyclic maximum, explicitly including \(d=4\), and separately ask if every cyclic realization satisfying their one-vertex local Property Z must be congruent to the symmetric model. We answer the global part, **not** that stronger local clause. Their Problem 2 asks whether a global maximizer is noncyclic in even dimension; we answer yes in every nontrivial even \(d\ge4\) and note the literal exceptional \(d=2\). [Csaba Medgyes, arXiv:2610.26886v1](https://arxiv.org/abs/2610.26886) already answered Problem 2 and found the unrestricted maximum at \(d=4\) by a sum-of-squares cyclic upper bound \(2/5\), not an exact cyclic maximum.

The normalized Gale volume expression is classical in exterior-algebra form, e.g. [Filliman 1990, §§2–3](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Filliman3.pdf#page=11). [Lluis Eriksson, AIRR ARR-2026-69NAJGNZV58SM8MH v1, Theorems 1.2, 1.3, 1.6(b) and §6](https://airr.science/papers/ARR-2026-69NAJGNZV58SM8MH/ARR-2026-69NAJGNZV58SM8MH-v1.pdf) has the more general Gale skew formula for orthogonal projections of a regular simplex and exactly the scaled uniform odd-star matrix/spectrum in §2 below. We give a direct proof of just the cyclic identity by averaging directions in the Gale plane; the inscribed-sphere extremum and exclusion are separate from that preprint's projection conjecture. Its full text does not state the inscribed Horváth–Lángi consequence.

**Source-model normalization.** The intended dihedrally symmetric model is the full-circle sampling above, consistent with the author's stated symmetry and the usual trigonometric moment curve. The displayed coordinates in the available Horváth–Lángi Remark 5 (arXiv preprint, Remark 3 in the author-page copy) have \(i\pi/m\) where this model requires \(2\pi i/m\). If read literally, that half-circle formula is not the extremal model: its barycenter has strictly positive first sine coordinate, whereas ours has zero barycenter, and any congruence would preserve the unique circumcenter 0. Formula (1) agrees with the \(d=4\) cyclic volume in their Remark 7; at \(d=6\) it is \(9/(1280\sin(\pi/9))=0.0205579996886\ldots\), rather than their printed value. The full-circle value can also be checked by summing the volumes of the 30 origin-cones to the six-vertex facets, indexed by Gale evenness.

## 1. All cyclic Gale configurations have the same antipodal interleaving

Write the vertices as \(p_i\in S^{d-1}\), their centroid as \(\bar p\), and
\[
 X=[p_i-\bar p]_i,\qquad
 U=\begin{bmatrix}X\\ {\bf1}^{\mathsf T}\end{bmatrix},\qquad
 \Gamma=XX^{\mathsf T}.
\]
An orthonormal pair \(x,y\in\mathbb R^m\) spanning the two-dimensional nullspace of \(U\) gives Gale plane vectors \(g_i=(x_i,y_i)\). The Gale face criterion says that a proper subset of vertices is exactly the vertex set of a face iff the relative interior of the convex hull of the complementary Gale vectors contains zero. One verification is to take positive coefficients summing the complementary vectors to zero: padded by zeros on the proposed face they form a vector in \((\ker U)^\perp\), hence are evaluations of an affine supporting function, with sign chosen nonnegative. Conversely such a supporting function gives positive coefficients on the complement and zero on the face.

Cyclic polytopes here are simplicial and \((q-1)\)-neighborly. No \(g_i\) is zero, since its complement would be a facet or a lower-dimensional face with \(m-1>d\) vertices by the criterion. Likewise no two nonzero \(g_i\) are opposite in direction, since their complement of size \(m-2=d+1\) would be a proper face. For any generic line through zero, each open half-plane must contain at least \(q\) Gale vectors. Otherwise, its set of indices of cardinality at most \(q-1\) would be a face by neighborliness, but the complementary vectors would be strictly in the other half-plane, impossible. Thus the two counts are \(q,q+1\). Coincident rays would make the count jump by at least two through that direction, because there are no opposite rays; hence none coincide.

Now label rays counterclockwise. Immediately before and immediately after the initial boundary of a semicircle crosses ray \(i\), the count decreases by one, while the other boundary does not cross any ray. Therefore exactly \(q\) rays occur strictly between \(g_i\) and \(-g_i\) counterclockwise. The opposite ray of \(g_i\) lies between \(g_{i+q}\) and \(g_{i+q+1}\) (indices modulo \(m\)). Thus every consecutive ray gap contains exactly one opposite ray and their union cuts the direction circle into \(2m\) open sectors.

## 2. Averaging a regular triangulation yields a circulant form

Choose a direction \(\xi\) not on any Gale ray or its opposite. Choose a lifting \(w\in\mathbb R^m\) with \(\sum_iw_i g_i=\xi\) (for instance \(w=\xi_1 x+\xi_2 y\)). For a potential full simplex \(I\) of size \(d+1\), write \(\{i,j\}\) for its complement. The complementary-minor identity for an orthogonal matrix extending an orthonormal row basis of \(U\) gives
\[
 |\det U_I|=\sqrt{\det(UU^\mathsf T)}\,|\det(g_i,g_j)|
           =\sqrt{m\det\Gamma}\,|\det(g_i,g_j)|.                \tag{2}
\]
In particular every candidate is affinely independent by §1. Interpolate the lifted heights by an affine function on \(I\); the two residual heights off \(I\) express \(\xi\) uniquely as a linear combination of \(g_i,g_j\). A lower facet occurs exactly when both residual heights are positive, i.e. \(\xi\) lies in the interior of their positive cone. There are no zero residuals for a lower facet by genericity. These lower simplices project to the usual regular triangulation of \(P\): the lower envelope over \(P\) is a graph and its facet interiors project disjointly and cover up to lower-dimensional boundaries. Therefore
\[
 T:=\frac{d!|P|}{\sqrt{m\det\Gamma}}
 =\sum_{\{i,j\}:\,\xi\in\operatorname{pos}^{\circ}(g_i,g_j)}
          |\det(g_i,g_j)|                                   \tag{3}
\]
does not depend on the chosen generic direction.

For a directed short arc from \(i\) to \(i+\ell\), \(1\le\ell\le q\), the cone consists of \(2\ell\) of the \(2m\) sectors and has \(\det(g_i,g_{i+\ell})>0\). Averaging (3) with equal weight on one direction per sector (not by angular size), each pair is listed once and gives
\[
 T=\sum_{i=0}^{m-1}\sum_{\ell=1}^{q}\frac{\ell}{m}
           \det(g_i,g_{i+\ell})=x^{\mathsf T}Ay,\qquad
 A_{i,i+\ell}=\ell/m,\quad A_{i+\ell,i}=-\ell/m.              \tag{4}
\]
This is \(m\) times the uniform odd-star matrix of Eriksson's normalization. On Fourier frequency \(h\) its eigenvalue is
\[
 \frac{2i}m\sum_{\ell=1}^{q}\ell\sin(2\pi h\ell/m)
   =\frac{i(-1)^{h+1}}{2\sin(\pi h/m)}\quad(1\le h<m).
\]
Indeed the derivative of \(1+2\sum_{\ell=1}^{q}\cos(\ell t)=\sin(mt/2)/\sin(t/2)\) at \(t=2\pi h/m\) gives the identity. Frequency zero has eigenvalue zero. Thus, since \(x,y\) are orthonormal,
\[
 T\le \|A\|_{\rm op}=1/(2\sin(\pi/m)).
\]
Equality forces \(\operatorname{span}(x,y)\) to be the real first Fourier plane (the top singular plane has precisely the conjugate frequencies \(1,m-1\)), with the orientation making (4) positive.

## 3. The sphere bound and its equality case

We have
\[
 \operatorname{tr}\Gamma=m(1-\|\bar p\|^2)\le m,\qquad
 \det\Gamma\le (m/d)^d.
\]
Combining this with (3)–(4) gives (1). Equality requires \(\bar p=0\), \(\Gamma=(m/d)I_d\), and the real first Fourier Gale plane in the above ray order. The matrix \(X^{\mathsf T}X\) is therefore exactly \(m/d\) times the projector on the orthogonal complement of the constants and that first Fourier plane. This Gram matrix determines the point configuration up to an orthogonal map.

Conversely, those projected coordinate vectors, scaled by \(\sqrt{m/d}\), are unit vectors because the projector's diagonal is \(1-3/m=d/m\). They have centroid zero, the claimed scatter matrix, and regular Gale rays, so both bounds are attained. More explicitly they use all positive real Fourier pairs \(2,\ldots,q\); relabel indices by multiplication by \(q\) modulo \(m\) (a permutation because \(m=2q+1\)). The missing frequency 1 then becomes the missing frequency \(q\), so the resulting standard model uses precisely the pairs \(1,\ldots,q-1\), as in \({\cal C}_{d,m}\). This trigonometric realization is cyclic: after avoiding one parameter value by rotation, the tangent-half-angle substitution multiplies the augmented trigonometric coordinate vector by the positive denominator \((1+t^2)^{d/2}\), producing a basis of the polynomials of degrees \(\le d\), hence the same order type as the moment curve. This also verifies the existence claim within the required cyclic class.

## 4. Strictly better free sums and the unrestricted result

Let \(e_1,e_2,e_3\ge1\) sum to \(d\) and differ by at most one. For the orthogonal free sum \(F\) of three centered regular unit-circumradius simplices of these dimensions,
\[
 d!|F|=\prod_{i=1}^{3}
        \frac{(e_i+1)^{(e_i+1)/2}}{e_i^{e_i/2}}.              \tag{5}
\]
For instance split \(F\) into cones from the origin over products of simplex facet choices and sum determinants in the orthogonal blocks, or integrate gauges; see also Horváth–Lángi Theorem 3. Write \(u(t)=\tfrac12[(t+1)\log(t+1)-t\log t]\). On \(t\ge1\), \(|u''(t)|=1/[2t(t+1)]\le1/4\), and \(\sum_i(e_i-d/3)^2\le2/3\). Taylor's lower bound gives
\[
 \log(d!|F|)\ge3u(d/3)-1/12,\qquad
 \frac{d!|F|}{m^{m/2}/d^{d/2}}\ge\frac{e^{-1/12}}{3^{3/2}}>1/6.
\]
The last inequality follows from \(e^{-1/12}\ge11/12\) and \(11>6\sqrt3\). The cyclic volume normalized by the same factor is \(1/[2m\sin(\pi/m)]<1/6\) for \(m\ge7\). For example, \(m\sin(\pi/m)\ge\pi(1-\pi^2/(6m^2))>3\), using \(3.14<\pi<\sqrt{10}\).

Hence no global maximizer is cyclic for even \(d\ge4\). The maximum over \(m\) sphere points is attained by compactness and uses all \(m\) distinct points: a full-dimensional hull with fewer points increases its volume when another distinct sphere point, necessarily outside the old hull, is added. It satisfies Property Z by global optimality. Horváth–Lángi Theorem 3 now applies to give the three centered orthogonal regular simplex factors and their balanced dimensions. There is only one such configuration up to isometry, since the balanced dimension multiset is fixed.
