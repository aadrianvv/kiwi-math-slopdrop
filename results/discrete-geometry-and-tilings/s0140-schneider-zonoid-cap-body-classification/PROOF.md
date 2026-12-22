# Classification of zonoid cap-body pairs

Rolf Schneider asks for a classification of pairs of zonoids with one a cap body of the other in [*Verification of Polytopes by Brightness Functions*, Proc. AMS 137 (2009), 3899–3903](https://doi.org/10.1090/S0002-9939-09-10041-2), [author copy, last page](https://home.mathematik.uni-freiburg.de/rschnei/Verification.pdf#page=4). The paper works in \(d\ge3\) and gives the rhombic dodecahedron over a cube as an example. Here \(K\) is the **outer** cap body and \(L\) the inner body: \(K\) is the convex hull of \(L\) with outside apices, any two of whose joining segments meet \(L\). The convention allowing closed convex hull gives the same results. All bodies in the classification are full-dimensional.

**Theorem.** In dimension \(d\ge3\), the two centers agree, and any proper zonoid cap pair \(L\subsetneq K\) consists of two **zonotopes**. Furthermore, for every outer zonotope all its cap partners are parametrized by the following explicit finite linear system. Thus nonpolytopal outer zonoids have no proper zonoid partner.

Translate the common center to zero and write
\[
 h_K(x)=\sum_{i=1}^m a_i|\langle x,v_i\rangle|,\qquad
 a_i>0,\quad |v_i|=1,
\]
with distinct projective directions \(E=\{[v_i]\}\). Form the finite candidate set
\[
 {\cal D}(E)=\bigcap_{i=1}^m\ \bigcup_{j\ne i}
                   \mathbb P(\operatorname{span}(v_i,v_j)).
\tag{1}
\]
Choose unit representatives \(w\) for its axes. The complete list is
\[
 h_L(x)=\sum_{[w]\in{\cal D}(E)} b_w|\langle x,w\rangle|,\qquad b_w\ge0,
\]
with positive-weight directions spanning \(\mathbb R^d\), where, for every \(i\) and every nonzero projected line \(\ell\subset v_i^\perp\),
\[
 \sum_{[P_iw]=\ell} b_w |P_iw|=\sum_{[P_iv_j]=\ell}a_j |P_iv_j|,
 \qquad P_i=\operatorname{proj}_{v_i^\perp}.
\tag{2}
\]
A zero projection is omitted. Only the finitely many projected lines of the candidate set need be considered. These are linear equations and inequalities in generator lengths; no additional convex-containment or cap tests are needed. In a proper pair the old weights can only decrease. Whether a proper partner exists depends only on \(E\), not the positive outer weights: scale any nonzero transfer in (2) small enough to preserve positive old weights. For \(d=2\) there is a separate exact geometric rule (§5), and the zonotope conclusion indeed fails.

The geometric cap-body facts and the generating-measure cosine transform are classical. In particular Schneider's proof at the same linked page already uses the finite exposed rays of the cone from a cap apex; §2 spells out that mechanism in this setting. The new steps are the finite subdivision inside every active chamber, the diffuse-generator cancellation, and the finite support deduction from the projected mass budgets. A focused search found no earlier classification or polytopality theorem for proper zonoid cap pairs.

## 1. Cap geometry and projection data

Use projective generating measures \(\mu_K,\mu_L\), i.e. fold the usual even measures on the sphere and write \(h_K(x)=c_K\cdot x+\int|\langle x,v\rangle|\,d\mu_K([v])\), with unit representatives. This representation is unique (the cosine transform on even finite measures is injective; e.g. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, §3.5). Projection onto \(e^\perp\) pushes \([v]\) to \([P_ev]\) with weight \(|P_ev|\), omitting zero projections. This follows by restricting the support formula to \(e^\perp\).

Let \(E=\operatorname{supp}\mu_K\), a compact projective set spanning the ambient space, and \(G=\bigcup_{[v]\in E}v^\perp\). We claim
\[
 K\text{ is a cap body of }L
 \quad\Longleftrightarrow\quad
 h_K=h_L\text{ on }G
 \quad\Longleftrightarrow\quad
 K|e^\perp=L|e^\perp\text{ for every }[e]\in E. \tag{3}
\]
For necessity, outside apices at distance at least \(\delta>0\) from \(L\) are pairwise \(\delta\)-separated, hence finite. If \(h_K(x)>h_L(x)\), the support maximum near \(x\) uses only finitely many such apices (take half the positive gap and a common bound for nearby \(|x|\)). The maximizing apex at \(x\) is unique, since a segment of two tied apices in that strictly separated support plane could not meet \(L\). It stays uniquely maximizing on a neighborhood, so \(h_K\) is linear there. No \(v\in E\) can be orthogonal to \(x\): if one were, take \(x\pm\epsilon v\) in that neighborhood. On a projective neighborhood of \([v]\) the two scalar products have opposite signs, giving a strict midpoint inequality for the absolute value on positive generating mass. This contradicts linearity. Therefore \(x\notin G\).

For sufficiency, \(G\) is closed. Each component \(C\) of its complement is an open convex cone: all generator signs are fixed, and the intersection of the chosen strict halfspaces is open by compactness of \(E\) and convex by construction. The outer support is linear on \(C\), say \(x\mapsto p_C\cdot x\). Its extension to \(\overline C\) is the same. Every such cone lies inside a pointed simplicial cone specified by the signs of \(d\) independent outer directions. Hence \(\overline C\) has a bounded hyperplane section of full relative dimension. In that section any interior point lies on a chord with endpoints on the boundary. Since \(h_L=h_K\) at the endpoints and \(h_L\) is convex, \(h_L\le h_K\) throughout \(C\). Thus \(L\subset K\). The nonnegative gap \(D=h_K-h_L\) is concave on \(C\), and is either identically zero or strictly positive throughout \(C\) (if zero at an interior point, extend a segment past that point in the opposite direction from any chosen positive point). Call the latter chambers active. On each active \(C\), \(p_C\) is the supporting point of \(K\) for each interior direction, and is outside \(L\).

For each such apex, the strict separation cone \(\{x:x\cdot p_C>h_L(x)\}\) is open and convex. It contains \(C\) and avoids \(G\), so equals \(C\). Thus different active chambers give distinct apices, and no direction strictly separates the segment of two apices from \(L\); the joining segment must meet \(L\). There are at most countably many open chambers. Their apices together with \(L\) form a compact set: local finiteness away from \(L\) follows from the segment property as above. Its convex hull has the same support function as \(K\) on all of \(\mathbb R^d\), proving (3). Finally the projections in (3) have equal centers, so \(c_K-c_L\) is parallel to each \(e\in E\); two distinct directions suffice for equality. Assume henceforth that the centers are zero.

## 2. Finite local cuts on each active chamber

Fix an active \(C\), apex \(p\), and \(x_0\in C\). Orient every generator by \(\langle x_0,v\rangle>0\), obtaining a compact oriented set \(W\). The cone \(P=\operatorname{pos}W\) is closed, pointed and full-dimensional (the section \(\langle x_0,v\rangle=1\) is the convex hull of a compact set); \(\overline C=P^\ast\) in the nonnegative-dual convention. Indeed a point of \(P^\ast\) is approached from \(C\) by adding small positive multiples of \(x_0\).

Choose an exposed ray of \(P\), generated by a unit \(v\in W\). That \(v\) occurs in \(W\) follows by extremality in the indicated compact convex section. A nonzero dual direction \(u\in\partial C\) annihilates that ray and is strictly positive on all other rays (subtract the exposing functional's supporting level times \(x_0\) in the section). The exposed face of \(K\) at \(u\), which contains \(p\), is a segment of length \(2\mu_K(\{[v]\})\), allowing length zero. To see it, split off the atom at \([v]\); the remaining absolute-value integral is differentiable at \(u\), by dominated convergence since no remaining generator has zero scalar product except on a null set. All its signs agree with the chamber's signs. The atom contributes its full segment. By (3) the face must meet \(L\), and therefore its length is at least \({\rm dist}(p,L)>0\). There are only finitely many such atom directions, since their masses are bounded below. Exposed points are dense in the extreme points of a compact convex set, so the section of \(P\) is a polytope. In particular \(C\) is polyhedral. This is the exposed-ray mechanism of Schneider's verification argument.

Take a compact affine section \(S_C\) of \(\overline C\) transverse to its rays. Each facet of \(S_C\) lies in \(\partial C\), where \(h_L=h_K=p\cdot x\). For any generator \([w]\in\operatorname{supp}\mu_L\), the scalar product with \(w\) cannot take both positive and negative values on one facet: otherwise on a positive-mass neighborhood of \([w]\) midpoint convexity for \(h_L\) would be strict there. Suppose \(w^\perp\) meets \(C\), so it cuts the interior of \(S_C\). Since \(d-1\ge2\), each edge of \(S_C\) lies in a facet and thus is not crossed in its relative interior by \(w^\perp\) with opposite signs at the two ends. All vertices of the section \(S_C\cap w^\perp\) are consequently old vertices of \(S_C\): an intersection vertex in the relative interior of any minimal face of dimension at least two lies on a segment of that face in the cutting hyperplane, and an interior edge point would require the excluded sign change. The section has dimension \(d-2\), so its hyperplane in the affine slice is determined by \(d-1\) affinely independent old vertices. Only finitely many transverse generator axes \(w\) are possible. Generators of \(L\) that do not cut \(C\) contribute a single linear function there (their signs are fixed on \(C\)). Hence \(D\) is finite piecewise linear on every active \(C\).

## 3. No diffuse generator changes, then no infinite support

Extend \(D|_C\) by zero outside each active cone, calling it \(D_C\). It is continuous, nonnegative and finite piecewise linear. Its distributional Laplacian is \(\beta_C-\alpha_C\) with \(\beta_C\ge0\) supported on the boundary faces and \(\alpha_C\ge0\) supported on the interior walls. In fact integration by parts on the finite linear pieces gives a normal derivative jump on each codimension-one wall (no lower-face contributions); inside \(C\) the jump is nonpositive by concavity, and across the boundary it is nonnegative since a nonnegative piece meets the exterior zero piece continuously. Each measure is carried by finitely many hyperplanes. Moreover \(\alpha_C=-\Delta D\) in \(C\).

For a compact \(Q\), take a nonnegative smooth compactly supported \(\zeta\) equal to 1 near \(Q\). Summing
\[
 \beta_C(Q)\le\int\zeta\,d\alpha_C+\int D_C|\Delta\zeta|
\]
over the active chambers gives a finite bound: their interiors are disjoint, \(\Delta D\) is locally a finite signed measure (difference of convex support functions), and \(\sum_C D_C=D\). The negative parts are summable on compacts for the same disjointness reason. Thus \(\Delta D=\sum_C(\beta_C-\alpha_C)\) as locally finite measures, by dominated convergence against test Laplacians. In particular it is carried by a countable union of hyperplanes.

Let \(\lambda=\mu_K-\mu_L\). On the other hand
\[
 \Delta D=2\int \mathcal H^{d-1}|_{v^\perp}\,d\lambda([v]), \tag{4}
\]
since \(\Delta|\langle x,v\rangle|=2\mathcal H^{d-1}|_{v^\perp}\) for unit \(v\). The locally bounded hyperplane volumes justify testing and integration. The atomless part of (4) gives zero mass in total variation to every fixed hyperplane, since all distinct hyperplanes have intersection of codimension at least two. The atomic part already lives on countably many such planes. As the sum is carried by countably many planes, the atomless part of (4) must be zero. Its absolute-value potential is even, degree-one homogeneous and harmonic on all of \(\mathbb R^d\); harmonic regularity at zero and homogeneity make it linear, and evenness makes it zero. Uniqueness of the cosine transform gives \(\lambda_{\rm diff}=0\).

At an outer support direction \([v]\in E\) we have \(D=0\) on \(v^\perp\) and \(D\ge0\) everywhere. At \(x\in v^\perp\), the difference between right and left derivatives of \(t\mapsto D(x+t v)\) at zero is
\[
 2\int_{\langle x,w\rangle=0}|\langle w,v\rangle|\,d\lambda([w])\ge0.
\]
The formula follows by dominated convergence for the one-sided derivatives; the inequality follows from a minimum at zero. For almost every \(x\in v^\perp\), the integral sees only \([w]=[v]\), by Fubini against \(|\lambda|\) and the codimension-one null slices for distinct axes. Therefore \(\mu_L(\{[v]\})\le\mu_K(\{[v]\})\). The signed difference now has the form \(\lambda=A-B\), where \(A,B\) are nonnegative discrete measures, \(A\) carried by \(E\) (decreased old atoms) and \(B\) carried outside \(E\) (added atoms). By (3) and uniqueness of the projected cosine representation, their weighted projected measures agree along every \(e\in E\).

Assume the pair proper. Both \(A\) and \(B\) are nonzero: a nonzero one-sided atom must be visible in some projection since \(E\) spans. Fix \([w]\) an atom of \(B\) of mass \(b>0\). Compactness of \(E\) and \([w]\notin E\) imply \(c=\inf_{[e]\in E}|P_ew|>0\). In projection along \(e\), the fiber \([P_ew]\) must receive at least \(bc\) from \(A\). Choose finitely many atoms of \(A\) so the remaining total mass is \(<bc\); projected weight never increases. Some retained atom \([a]\) therefore has \([P_ea]=[P_ew]\) with both projections nonzero. This gives
\[
 E\ \subseteq\ \bigcup_{\text{finitely many retained }a}
                \mathbb P(\operatorname{span}(w,a)). \tag{5}
\]
There are at least two distinct added axes: if \(B\) were carried on \([w]\) only, the same projection identity would force all of \(A\) into \(\mathbb P(\operatorname{span}(e,w))\) for every \(e\in E\), including the invisible axis \(e\). Two directions of \(E\) independent modulo \(w\) exist since \(E\) spans and \(d\ge3\). The intersection of their two planes is just \(\mathbb Rw\), impossible because \(A\) is carried on \(E\).

Take two added axes \([w_1],[w_2]\) and set \(M=\operatorname{span}(w_1,w_2)\). The intersections of the two finite families in (5) leave only finitely many possibilities outside \(\mathbb P(M)\): the only projective line that can be common to the two families is \(\mathbb P(M)\). If another added axis lies outside \(M\), its finite family in (5) also leaves only finitely many points on \(\mathbb P(M)\). Otherwise \(B\) is carried on \(\mathbb P(M)\). In that case \(E\) cannot contain an axis \(e\in M\): projection along it would force \(A\) also to be carried on \(\mathbb P(M)\), since the projected \(B\) is carried on the projected \(M\) and the inverse image of that space is \(M\). But some \(e'\in E\) is outside \(M\) (full dimension), and projection along \(e'\) is then injective on \(M\), including projective directions and with strictly positive projection weights. Equality of the projected measures would imply \(A=B\), impossible. Thus in either case \(E\) is finite. The outer body is a zonotope.

## 4. Finite classification and a worked family

For finite \(E\), the projection identities force the support of \(\mu_L\) into (1): in each projection every nonzero inner projected line belongs to the finite projected outer support. The inverse images of those lines, together with the invisible axis \(v_i\), are exactly the finite union of planes used there. The set (1) is finite: use any three independent outer directions; an intersection of three of their chosen planes has dimension at most one, since a common two-plane would contain the three independent directions. There are finitely many choices of planes. Hence \(L\) too is a zonotope, and the projection identities are precisely (2). Conversely (2) implies (3), so proves the classification. The solution set of (2) with the nonnegativity constraints is a compact polytope in coefficient space: each candidate has nonzero projection along some outer axis, which bounds that coefficient in its equation. Retain the full-dimensional decodings. If there is a nontrivial solution, reduce the corresponding decreases/increases by a common small positive factor; the same transfer works for any positive assignment of the outer weights. This also follows directly by subtracting (2) for the identity solution.

For example, consider any four generator directions in \(d=3\) with every three independent. Rescale and orient their representatives to satisfy \(v_1+v_2+v_3+v_4=0\); use these possibly nonunit representatives and the corresponding weights \(a_i\). A new direction must pair every outer direction with another on a projective line through it. Since no three outer directions are collinear, the groups are pairs, so the only candidates are the three pair-partition diagonals \([v_i+v_j]\) (a pair and its complement give the same axis). Along \(v_i\), the diagonal matching it with \(v_j\) projects to precisely \(P_iv_j\) up to sign. If its weight is \(c_{ij}=c_{ji}=c_{\overline{ij}}\), (2) reads \(b_j+c_{ij}=a_j\). Therefore all decreases and all three added weights are one common number \(t\in[0,\min_i a_i]\). This is the full one-parameter family. The three diagonal directions span, so all these decodings have interior. Equal outer weights at the maximal \(t\) give the old rhombic-dodecahedron/parallelotope pair. Conversely a generic finite outer direction set in \(d\ge4\) has no proper partner: if every four are independent, a prospective new direction would belong to both spans of two disjoint pairs, impossible. The pairs can be chosen in different collinearity groups through the new point, since a single such group would put all outer directions in one plane. With no new directions and each triple independent, (2) fixes all old weights.

## 5. The planar case

In \(d=2\), centered zonoids are exactly the centrally symmetric planar convex bodies. Formula (3) still holds, with the same proof (the bounded chamber section has dimension one). Thus, for any fixed outer \(K\), choose a point in each exposed face \(F_K(u)\), \(u\in G\cap S^1\), with antipodal choices. Any centrally symmetric full-dimensional convex body inside \(K\) and containing the closed convex hull of those points is an admissible inner partner, and every partner is obtained by taking those points in its face intersections. A singleton exposed face at a tested normal is forced in the inner body. In the polygonal case this is simply the requirement to meet every edge. A square is a cap body of its inscribed disk; this also follows from the segment condition on the four corners. This explains the necessity of \(d\ge3\) in the polytopality theorem: a cutting line in the one-dimensional chamber section can cross the interior of the section itself rather than an edge contained in a facet.
