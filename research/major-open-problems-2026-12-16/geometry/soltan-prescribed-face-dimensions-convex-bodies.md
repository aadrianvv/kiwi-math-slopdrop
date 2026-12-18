# Soltan's prescribed-face Carathéodory conjecture from mixed area measures

18 December 2026. This note records a short application of **van Handel–Wang's 2025 theorem**, which is the substantive mixed-area input. It does not prove a new case of Schneider's support conjecture.

**Source and result.** In [Bezdek–Deza–Ye, *Selected Open Problems in Discrete Geometry and Optimization*, §1.10, Conjecture 2, p. 326](https://www.cas.mcmaster.ca/~deza/fic2013b.pdf#page=6) (posed at the Fields Institute in September 2011; [published 2013](https://doi.org/10.1007/978-3-319-00200-2_18)), Valeriu Soltan asks whether, for any compact convex \(K\subset\mathbb R^n\), every \(z\in K\) belongs to the convex hull of nonempty faces \(F_1,\ldots,F_s\) with \(\dim F_i\le n_i-1\), whenever the positive integers \(n_i\) sum to \(n+1\). The source credits the case of polytopes. **The answer is yes for all compact convex sets.** More precisely, in affine dimension \(m\) the same assertion holds for any nonnegative integer capacities \(d_i\) such that \(\sum_i(d_i+1)\ge m+1\), with \(\dim F_i\le d_i\). This threshold cannot be improved for arbitrary bodies.

## 1. Simultaneous radial intersections with prescribed skeleta

Let \(K_1,\ldots,K_s\) be convex bodies in \(\mathbb R^m\) with \(0\) in their interiors, and let \(0\le d_i\le m-1\). If
\[
 \sum_{i=1}^s (m-1-d_i)\le m-1,                           \tag{1}
\]
then there is a single ray from \(0\) whose endpoint on each \(K_i\) belongs to an exposed face of that body of dimension at most \(d_i\).

To prove it, put \(P_i=K_i^\circ\), \(k_i=m-1-d_i\), and take a tuple \(C_1,\ldots,C_{m-1}\) containing \(k_i\) copies of \(P_i\) for each \(i\), padded with unit balls if necessary. For \(m=1\) the assertion is immediate because each endpoint of an interval is a vertex; assume \(m\ge2\). Write \(E(P,u)=\{p\in P:\langle p,u\rangle=h_P(u)\}\) for the exposed face of \(P\) with nonzero normal \(u\), and write \(N(P,E)\) for the set of vectors which are normals at every point of \(E\). For \(I\subseteq[m-1]\), let \(C_I=\sum_{j\in I}C_j\) be the Minkowski sum. [van Handel–Wang, *On Minkowski's monotonicity problem*, Definition 1.7 and Theorem 1.8, arXiv:2507.20082, p. 4](https://arxiv.org/pdf/2507.20082#page=4) show that the mixed area measure \(S(C_1,\ldots,C_{m-1};\cdot)\) gives full measure to the directions \(u\) satisfying
\[
 \dim N(C_I,E(C_I,u))^\perp\ \ge\ |I|
 \qquad(\varnothing\ne I\subseteq[m-1]).                  \tag{2}
\]
Here the perpendicular is that of the linear span of the cone. This is the measure theorem about *exposed directions*: it is stronger than an assertion about the closure of a set of directions. The mixed area measure is nonzero, as its total mass is \(m V(B^m,C_1,\ldots,C_{m-1})>0\) by the mixed-volume integral formula and monotonicity (compare inscribed centered balls in all the \(C_j\)). Thus choose one actual direction satisfying (2). For \(k_i>0\), use just the \(k_i\) copies of \(P_i\) as \(I\); dilation leaves the normal cone to the corresponding face unchanged. We get
\[
 \dim N(P_i,E(P_i,u))\le m-k_i=d_i+1.                    \tag{3}
\]

The radial endpoint on \(K_i\) is \(x_i=u/h_{P_i}(u)\) because the support function of the polar is the gauge of \(K_i\). Choose \(p_i\) in the relative interior of \(E(P_i,u)\). Then \(\langle p_i,x_i\rangle=1\), and \(G_i=\{x\in K_i:\langle p_i,x\rangle=1\}\) is an exposed face containing \(x_i\). For any \(x\in G_i\), the inequality \(\langle p,x\rangle\le1\) holds on \(P_i\) and is an equality at \(p_i\). It must therefore hold with equality throughout \(E(P_i,u)\), by the relative-interior choice. Consequently \(G_i\subseteq N(P_i,E(P_i,u))\). Its linear span has dimension \(\dim G_i+1\), since its affine hull lies in the plane \(\langle p_i,\cdot\rangle=1\) omitting \(0\). Thus (3) gives \(\dim G_i\le d_i\). If \(k_i=0\), any proper supporting face at \(x_i\) has dimension at most \(m-1=d_i\), so no condition from (2) is needed. This is the usual face/normal-cone polarity also described in van Handel–Wang §2.2, made explicit here for the dimension estimate.

The budget (1) is sharp for arbitrary separate bodies: take centered simplices and put them in mutually generic rotations. For each choice of a face of dimension at most \(d_i\) in each simplex, the common rays lie in the intersection of linear spans of codimensions at least \(k_i\). Generic rotations put these finitely many tuples of spans in general position, so their intersection is \(\{0\}\) if \(\sum k_i\ge m\). No common ray exists in that case.

## 2. From a single chord to every prescribed partition

For a body \(K\) of affine dimension \(m\) and \(z\in\operatorname{relint}K\), identify its affine span with \(\mathbb R^m\) and translate \(z\) to zero. If \(a,b\ge0\), \(a+b=m-1\), apply §1 to \(K\) and \(-K\) with bounds \(a,b\). The endpoints on the common ray become opposite endpoints \(x,y\) of a chord of \(K\) through zero when we reflect the second point back. They belong respectively to faces of dimensions at most \(a,b\). The coefficients expressing \(z\) as their convex combination are not prescribed.

Now prove the stated capacity result by induction on \(m\), including dimension zero (repeat the singleton if necessary). A point on the relative boundary belongs to a proper supporting face and the capacities still suffice in its smaller affine dimension. Faces of a face are faces of the original set, so induction applies there. If any \(d_i\ge m\), take \(K\) itself in that slot and a singleton extreme face in each other slot. Otherwise \(z\in\operatorname{relint}K\), all \(d_i<m\), and there are at least two slots. Apply the chord result with \(a=d_1\), \(b=m-1-d_1\). Use the first endpoint's face for slot 1 and let \(H\) be a face containing the other endpoint \(y\) with \(\dim H\le b<m\). The remaining capacities obey
\[
 \sum_{i=2}^s(d_i+1)\ \ge\ m+1-(d_1+1)=b+1\ \ge\ \dim H+1.
\]
Apply induction inside \(H\) to place \(y\) in the convex hull of its remaining faces. Substituting that convex combination into the chord gives the assertion. All faces are nonempty; coefficients are allowed to vanish and faces may repeat. If some faces acquired by recursion are not exposed in the original \(K\), they are nevertheless faces, exactly as required by the conjecture. A simplex at an interior point proves sharpness: its unique vertex barycentric coordinates are all positive, but the \(i\)-th face contains at most \(d_i+1\) vertices.

## 3. Priority and scope

This is a direct, apparently unadvertised implication of the published-source question and the July 2025 van Handel–Wang preprint, not a new proof of their mixed-area theorem. The latter already states the polar face/touching-cone correspondence in §2.2.3 but does not state Soltan's application. Targeted searches for the exact compact-convex prescribed-capacity statement and for its connection to the 2025 result found no earlier explicit formulation of this implication. [Lawrence–Soltan (2013)](https://doi.org/10.1216/RMJ-2013-43-5-1675) study related face representations and aggregate dimension bounds. [Dobbins (2015), Theorem 1 and the discussion following it](https://www2.math.binghamton.edu/lib/exe/fetch.php/people/dobbins/a_point_in_a_nd-polytope_is_the_barycenter_of_n_points_in_its_d-faces.pdf#page=2) is distinct: it addresses fixed equal weights and polytopes. No extension of that fixed-weight theorem to arbitrary compact convex sets is asserted here.
