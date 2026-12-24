# Maximal Hausdorff length of sharply nested convex arcs

Let \(A_0,A_1\) be compact convex sets in \(\mathbb R^d\), \(d\ge2\), such that \(A_1=A_0+D\), where \(D\) is a smooth convex body and \(0\in\operatorname{int}D\). Smooth here means a unique supporting hyperplane at every boundary point. Consider continuous arcs \(A_t\), \(0\le t\le1\), with these endpoints and with \(A_t=A_s+D_{s,t}\) for each \(s<t\), where \(D_{s,t}\) is a smooth convex body containing \(0\) in its interior. Length is metric length for the Hausdorff distance.

We determine the **sharp universal length-to-chord factor**
\[
 \frac{2}{b_d}=\frac{d\,\omega_d}{\omega_{d-1}},\qquad
 b_d=\frac{2\omega_{d-1}}{d\,\omega_d},
\]
where \(\omega_j\) is the volume of the unit \(j\)-ball. The factor is attained, precisely for endpoint differences that are balls centered at zero. More generally, for fixed endpoints, a maximal-length arc exists and the mean-width upper bound \(b(D)/b_d\) is attained if and only if \(D\) is a (possibly translated) zonoid. For every other smooth \(D\) the upper bound is strictly larger than the actual maximum. The exact maximum has the support-function variational representation below; in the plane its dual tests use just triangles and segments with a vertex at the origin.

This answers [Dawson (2009), Observation 4.6, printed p. 98](https://www.impan.pl/shop/en/publication/transaction/download/product/86578#page=10) for the placements used in his Theorem 2: all increments contain the origin. Dawson's Theorem 2 already proves the mean-width estimate with the unit-segment mean width, and his Observation 4.5 observes its sharpness for eccentric endpoint differences. Observation 4.6 asks for the sharp bound in endpoint Hausdorff distance, and for fixed endpoints. The formula in his Example 4.7 uses \(b_2=1/\pi\); with the mean-width definition on his p. 97, a unit segment instead has \(b_2=2/\pi\), and the sharp Hausdorff-length factor in the plane is \(\pi\). This dimensional factor comes from integrating \(|u\cdot e|\) over the probability sphere. [Dawson’s Definition 3.11, printed p. 95](https://www.impan.pl/shop/en/publication/transaction/download/product/86578#page=7) defines sharp nesting by smooth Minkowski differences and then adopts interior-zero placements for the strongly nested normalization used in the length proof. If one omits that placement condition entirely, there is instead no finite length bound even for fixed endpoints: for a continuous path of translations \(x(t)\) of infinite variation with \(x(0)=x(1)=0\), take \(A_t=A_0+tD+x(t)\). Each difference is smooth, strict increase of mean width makes this arc injective, and the reverse triangle inequality bounds its length below by the variation of \(x\) minus \(R(D)\).

## 1. Fixed-endpoint maximum and its dual

Write \(b(C)=2\int_{S^{d-1}}h_C(u)\,d\sigma(u)\) for mean width, where \(\sigma\) is the uniform probability, and \(R(C)=\max|x|\) for \(x\in C\). The segment \([0,x]\) has mean width \(b_d|x|\), with the constant above by the cosine integral (or projection of hemispherical area onto the equatorial disk). Let
\[
 {\cal C}_1=\{C:\ C\text{ compact convex},\ 0\in C,\ b(C)=1\}
\]
allowing lower-dimensional sets. This is compact in Hausdorff distance: since \([0,x]\subset C\) for all \(x\in C\), \(R(C)\le1/b_d\), and the defining conditions are closed under Blaschke selection. Identify these sets with their support functions, so Hausdorff distance is the sup norm. Put \(h_*=h_D/b(D)\). The maximal possible length is
\[
 \boxed{\quad {\cal L}(D)=b(D)\max_{\mu\in{\cal P}({\cal C}_1)}
     \left\{\int R(C)\,d\mu(C):\ \int h_C\,d\mu(C)=h_*\right\}.\quad}
\tag{1}
\]
The constraint is not empty, since it allows the point mass at \(D/b(D)\). Its solution set is compact: all support functions are uniformly bounded and equicontinuous, so weak measure convergence implies uniform barycenter convergence. Thus the maximum exists.

For any admissible arc, take a partition including its endpoints and write \(D=\sum_j D_j\), where each \(D_j\) is a partition increment. Then
\[
 \sum_j d_H(A_{t_{j-1}},A_{t_j})=\sum_j R(D_j)
   =b(D)\sum_j \frac{b(D_j)}{b(D)}R\!\left(\frac{D_j}{b(D_j)}\right).
\]
The normalized weighted sum is feasible for (1). Hence the right-hand side bounds the length.

For a useful explicit dual, extend \(b(f)=2\int f\,d\sigma\) linearly to \(C(S^{d-1})\). Then
\[
 {\cal L}(D)=\inf\left\{\Lambda(h_D):\ \Lambda\in C(S^{d-1})^*,\
      \Lambda(h_C)\ge R(C)\quad(C\in{\cal C}_1)\right\}.
\tag{2}
\]
Indeed every such functional upper bounds (1). The set of all pairs of barycenters \((\int h_C\,d\mu,\int R(C)\,d\mu)\) is compact convex. Separate it strictly from \((h_*,{\cal L}(D)/b(D)+\epsilon)\). The coefficient of the last coordinate in the separating functional is strictly positive because the set contains the maximizer at first coordinate \(h_*\). Dividing by it and absorbing an additive constant into \(b(f)\), which equals \(1\) on the support slice, yields a feasible \(\Lambda\) attaining value \({\cal L}(D)+\epsilon b(D)\) at \(h_D\).

In dimension two the constraints in (2) only need be tested on normalized triangles and segments with a vertex at zero. To see this, the extreme points of the compact convex slice \({\cal C}_1\) are exactly these. If zero is not extreme in \(C\), split zero as \(az+(1-a)w\) with distinct \(z,w\in C\), \(0<a<1\), and average the two translated copies \(C-z\), \(C-w\). If \(C\) is Minkowski decomposable into nonhomothetic pieces, translate the summands to both contain zero using a decomposition of zero in their sum, and normalize each by its mean width to exhibit a nontrivial convex decomposition. The planar Minkowski indecomposables are exactly triangles and segments [Goodey (2009), open problem session, p. 217](https://www.impan.pl/shop/media/volume_intro/bc84-0-003.pdf#page=1). For such a normalized \(C\) with zero a vertex, every decomposition within the slice uses translations of \(C\) (by homothety and width normalization), and extremality of zero forces both translations to vanish. Finally the set of \(h_C\) satisfying \(\Lambda(h_C)\ge\|h_C\|_\infty\) is closed convex, so Krein–Milman gives the sufficiency of those tests.

## 2. An admissible arc realizing any representing measure exactly

The key point is to refine in time without violating smoothness of *any* positive-time increment. Let \(\mu\) be any feasible measure from (1). There is a measurable map \(t\mapsto C_t\) on \([0,1]\) with pushforward law \(\mu\), such that on every nonempty open time interval the pushforward of restricted Lebesgue measure has full support \(\operatorname{supp}\mu\). Here and below we can define the map into that support everywhere, changing null sets if needed.

For completeness, enumerate all pairs \((I_i,U_i)\) of rational open time intervals and relative basic open sets in \(\operatorname{supp}\mu\). For pair \(i\), choose a compact nowhere dense subset \(E_i\subset I_i\), disjoint from the finitely many earlier subsets, with
\[
 0<|E_i|<2^{-i-2}\mu(U_i).
\]
This is possible by taking a small fat Cantor set in a remaining subinterval. On \(E_i\), send normalized Lebesgue measure to \(\mu|_{U_i}/\mu(U_i)\). The total assigned marginal is bounded above by \(\tfrac12\mu\), so on the remaining positive-measure time set realize the remaining marginal after normalization. The required realizations are elementary: normalized Lebesgue measure on a positive-measure measurable subset is sent to uniform measure by its continuous distribution function, and any probability on a compact metric space is the image of uniform measure using nested finite Borel partitions of vanishing mesh and matching intervals. For the latter construction choose a representative in each nested part: representatives converge outside the countably many interval endpoints, and integrals of continuous functions recover the target law by uniform continuity. Every pair \((I_i,U_i)\) now receives positive time mass, as claimed.

Define the arc by its support
\[
 h_{A_t}=h_{A_0}+b(D)\int_0^t h_{C_r}\,dr .
\]
This integral of nonnegative support functions is a support function, by sublinearity and boundedness of the homogeneous extensions, and the resulting arc is Lipschitz. Its difference over any \((s,t)\) is the Minkowski integral \(D_{s,t}=b(D)\int_s^t C_r\,dr\). For any unit \(u\), \(h_D(u)>0\) because \(0\) is interior. The nonnegative integrand \(h_C(u)\) is positive on a relative open set in \(\operatorname{supp}\mu\), hence its integral over \((s,t)\) is positive. Compactness of the unit sphere then gives \(0\in\operatorname{int}D_{s,t}\). For distinct unit normals \(u,v\) strict smoothness is encoded by
\[
 h_D(u)+h_D(v)-h_D(u+v)>0:
\]
equality would mean that a maximizer of \(u+v\) supports both \(u\) and \(v\), and the converse is immediate. The analogous nonnegative integrand in \(C\) is again continuous and positive on a relative open set in the representing support. Its restricted-time integral is strictly positive. Thus \(D_{s,t}\) is smooth for every \(s<t\), even if individual \(C_r\) are segments.

The length of this path is \(b(D)\int_0^1\|h_{C_r}\|_\infty\,dr=b(D)\int R(C)\,d\mu(C)\). For a direct proof, the upper bound is the integral triangle inequality. For the lower bound, the sums on dyadic partitions equal the integrals of the norms of the dyadic interval averages of \(h_{C_r}\), multiplied by \(b(D)\). The averages converge in Bochner \(L^1\) (first for continuous functions of time, then by density and contraction on \(L^1\)). This proves equality of length and realizes a maximizing measure. The two endpoints are exact by the barycenter constraint.

## 3. Zonoids and the exact factor

For \(C\in{\cal C}_1\), take a farthest point \(x\). Because \([0,x]\subset C\), \(R(C)\le1/b_d\), with equality only for \(C=[0,x]\): equality of mean widths under inclusion is equality of the support functions, since their continuous difference is nonnegative. Thus equality in the upper bound \({\cal L}(D)\le b(D)/b_d\) forces a maximizing measure in (1) to be carried by unit-width segments starting at zero. Its Minkowski barycenter is a translated zonoid, since it is uniformly approximable by finite Minkowski sums of segments.

Conversely, any translated zonoid \(D\) containing zero admits just such a measure representation after normalizing the width. Indeed write \(D=Z+c\) where \(Z\) is a centered zonoid. Its support has the form \(\tfrac12\int |u\cdot v|\,d\nu(v)\) with a finite measure \(\nu\) on the unit sphere. This is immediate first for centered zonotopes and then in the Hausdorff limit by weak compactness of the segment measures, whose mass equals \(b(Z)/b_d\). The set of vectors \(\tfrac12\int a(v)v\,d\nu\) with measurable \(|a|\le1\) is compact convex by weak-star compactness, and has support exactly \(h_Z\), so it equals \(Z\). Since \(-c\in Z=-Z\), choose \(a\) giving the vector \(c\). Replace each contribution in direction \(v\) by a mixture of directed segments \([0,v]\), \([0,-v]\) with weights \((1+a(v))/2\), \((1-a(v))/2\). Their Minkowski integral has support \(h_Z(u)+c\cdot u=h_D(u)\). Normalizing direction segments by \(b_d\) and total mass by \(b(D)/b_d\) gives a feasible measure in (1) supported entirely on unit-width directed segments. The attaining arc from §2 therefore has length \(b(D)/b_d\).

Finally \(d_H(A_0,A_1)=R(D)\) and \(b(D)\le2R(D)\), with equality exactly when \(h_D\) is constant by integration of the pointwise bound. Thus the universal factor is \(2/b_d\), and equality in it requires \(D\) to be a ball centered at zero. Such a ball is a zonoid by the uniform segment measure on the sphere, so §2 gives actual admissible maximizing arcs, not merely a limit of nearly maximizing arcs.