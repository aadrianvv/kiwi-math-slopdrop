# Every four-variable complete intersection with a quadratic generator is weak Lefschetz

**Theorem.** Over a field of characteristic zero, every standard graded Artinian complete intersection \(A=k[x_0,x_1,x_2,x_3]/(Q,F_1,F_2,F_3)\), where \(\deg Q=2\), has the weak Lefschetz property. There is no genericity requirement on the generators. In particular this covers all multidegrees \((2,a,b,c)\), and a quadric of any rank, including a double plane. If a generator is linear, elimination reduces to the known three-variable theorem.

This is a full degree-family case, not the general four-variable conjecture in [Migliore–Miró-Roig, 2002, Question 4.2 and ensuing paragraph](https://arxiv.org/pdf/math/0205133#page=15). Their Proposition 5.2 already handles a sufficiently large last degree. [Harima–Migliore–Nagel–Watanabe, 2003, §2](https://doi.org/10.1016/S0021-8693(03)00038-3) use the rank-two plane syzygy bundle and Grauert–Mülich for three variables. Here the bundle is instead on a quadric surface and its moving sections are conics, with separate nodal and nonreduced arguments. [Alzati–Re (2018)](https://arxiv.org/abs/1802.06253) previously covers the all-quadrics subcase (even in five variables). [Boij–Migliore–Miró-Roig–Nagel, Proposition 7.5](https://arxiv.org/pdf/2212.09890#page=28), restated in the [Migliore–Favacchio 2024 notes, Theorem 11.9](https://uniwersalizm.uken.krakow.pl/wp-content/uploads/sites/122/2024/05/Lefschetz-Preparatory-School-Notes-by-Migliore-and-Favacchio-v2.pdf#page=38), gives an early injectivity range for unequal degrees, not the entire middle map for the degree family here. Their separate [Non-Lefschetz locus paper, §4](https://arxiv.org/pdf/1609.00952#page=10) treats a *general* complete intersection in the relevant four-variable theorem. [Kuzmanovski, 2026, §1.8](https://arxiv.org/html/2608.17281v1#S1.SS8) concerns large initial degree in bounded windows. Targeted searches and the project index did not turn up the present all-generator degree-two statement. No strong Lefschetz claim is made.

## 1. The central map

By extending to an algebraic closure, we may assume the field algebraically closed: after the proof, a nonzero maximal minor of a multiplication matrix in the linear-form coefficients stays a nonzero polynomial over the original infinite field. Write \(a=\deg F_1\le b=\deg F_2\le c=\deg F_3\) and \(s=a+b+c\). Assume \(a\ge2\). The socle degree is \(e=s-2\). It suffices to find a linear form \(L\) with injective multiplication into degree
\[
 t=\lfloor(e+1)/2\rfloor=\lfloor(s-1)/2\rfloor .
\]
Indeed the perfect Gorenstein pairing gives the dual surjective map; surjectivity propagates through all subsequent degrees because \(A/LA\) is standard graded, and duality then gives injectivity in the earlier degrees. The even and odd central indices agree with that assertion, including the self-dual middle map when \(e\) is odd.

If \(c\ge a+b\), then \(t<c\). In those degrees the algebra agrees with \(S/(Q,F_1,F_2)\), a one-dimensional Cohen–Macaulay complete intersection, so general \(L\) is injective. This is the old large-degree mechanism. We henceforth assume \(c<a+b\), so \(t<a+b\). Let \(C=V(Q,L)\) be the plane conic, which can be smooth, nodal, or doubled. At degree \(t\),
\[
 \Delta h_A(t)=\dim (S/(Q,L))_t-\sum_{i=1}^3 \dim (S/(Q,L))_{t-\deg F_i}.
 \tag{1}
\]
This follows from the complete-intersection Hilbert series after multiplication by \(1-z\); no product of two \(F_i\)-degrees is yet visible. As usual negative degrees have dimension zero. Thus injectivity of \(L\) into degree \(t\) is equivalent to *no degree-\(t\) syzygy* among the three restrictions on the conic. For any plane conic, the graded pieces of its homogeneous coordinate ring are \(H^0(C,\mathcal O_C(j))\), also for negative \(j\) with both sides zero, by its elementary plane ideal sequence. On \(X=V(Q)\), and on each of its sections or reduced components, the \(F_i\) have no common point by the original complete-intersection assumption. The syzygy bundle on such a scheme \(Y\) is
\[
 E_Y=\ker\left(\bigoplus_i\mathcal O_Y(-\deg F_i)\xrightarrow{(F_i)}\mathcal O_Y\right).
\]
It is locally free of rank two and commutes with restriction: the exact sequence is locally split. We need \(H^0(C,E_C(t))=0\).

## 2. A moving-line or moving-conic splitting test

Here is the incidence argument, including a feature needed for the nonreduced case. Let \(X\) be a projective plane with its lines, or an integral quadric surface with its smooth hyperplane conics, and let \(E\) be a rank-two vector bundle. Use the incidence projections \(p:(x,D)\mapsto x\) and \(q:(x,D)\mapsto D\). In the cone case take the general hyperplanes avoiding its vertex. On a nonempty open set of section parameters the generic splitting type of \(E|_D\) is constant. Write it as \(\mathcal O_{\mathbf P^1}(-b_1)\oplus\mathcal O_{\mathbf P^1}(-b_2)\), \(b_1\le b_2\). This notation uses degree-one twists on \(\mathbf P^1\), so an ambient hyperplane twist on a conic has degree two.

If \(b_1<b_2\), the first summand is the unique maximal subline and forms a genuine line subbundle \(U\subset p^*E\) over the entire incidence over that open parameter set. To see the family assertion, twist by a line bundle of degree \(b_1\) on each section and push forward by \(q\). The resulting rank-one bundle (cohomology and base change on the constant-splitting open set) evaluates fibrewise as the nowhere zero section of the \(\mathcal O(0)\) summand. For a smooth quadric use a ruling twist, and for the cone use the weighted twist on the vertex-free open set, described below. Untwist the evaluation.

Along the \(p\)-fibres the bundle \(p^*E\) is fixed, so the derivative of this subline is a bundle morphism \(T_p\to\operatorname{Hom}(U,p^*E/U)\). On the complete fibre over a fixed general \(D\),
\[
 T_p|_D=\ker\big((H^0(X,\mathcal O_X(1))/\langle L_D\rangle)\otimes\mathcal O_D
                      \longrightarrow\mathcal O_D(1)\big).
\]
Indeed a first-order change of the hyperplane with \(x\) fixed must vanish at \(x\), modulo its original equation. The evaluation is the complete linear series of \(\mathcal O_{\mathbf P^1}(1)\) on a line and \(\mathcal O_{\mathbf P^1}(2)\) on a smooth conic. The displayed kernel is \(\mathcal O(-1)\) or \(\mathcal O(-1)^2\) respectively (use, e.g., the linear adjacent syzygies of the binary monomial basis).

If \(b_2-b_1\ge2\), this derivative must vanish because its target has degree \(-(b_2-b_1)\). It follows that \(U\) descends rationally to \(X\). In characteristic zero this can be seen over the function field of \(X\): the generic \(p\)-fibre is an open subset of a projective space, and the coordinate ratio of the subline, with all relative derivatives zero, is a constant in that function field. The descended rational line extends as a saturated rank-one subsheaf of \(E\). On the smooth locus it is a line bundle outside finitely many points, as is its quotient; a general section avoids these points, so the degree on the section equals \(-b_1\). This contradicts semistability whenever \(-b_1\) is above the slope. This proves balanced generic splitting for the semistable bundles used below, without applying a restriction theorem to the singular cone.

For a **stable** bundle on a plane with odd first Chern class, the generic gap is exactly one, and the same derivative cannot vanish identically, since descent would destabilize. Its restriction to each general line is a map \(\mathcal O(-1)\to\mathcal O(-1)\), hence constant in this identification. Thus for a general line it is nonzero at *every* point of that line. This stronger pointwise nonvanishing will be used twice.

## 3. Integral quadrics

First let \(X\) be the smooth quadric \(\mathbf P^1\times\mathbf P^1\), with \(\mathcal O_X(1)=\mathcal O(1,1)\). Set \(E=E_X\). To show semistability (in fact stability) relative to \(\mathcal O_X(1)\), use the Koszul sequence
\[
 0\longrightarrow\mathcal O_X(-s)
   \longrightarrow\bigoplus_{i<j}\mathcal O_X(-\deg F_i-\deg F_j)
   \longrightarrow E\longrightarrow0.                                \tag{2}
\]
Here and below superscript-free twists in (2) refer to the ambient hyperplane class. For a rank-one subsheaf \(\mathcal O(-u,-v)\) of slope \(\ge -s\) after saturation and reflexive extension, \(u+v\le s\). A nonzero section of \(E(u,v)\) would require \(u,v\ge a\) by the defining inclusion into the three line bundles. Then \(u-s,v-s<0\), so \(H^1(\mathcal O(u-s,v-s))=0\) by the elementary product cohomology. The middle term of (2) in this twist has no sections, since having one would give \(u+v\ge2(a+b)>s\). This is a contradiction. A smooth conic has \(E\)-degree \(-2s\). By §2 its general restriction is \(\mathcal O(-s)^2\), so its twist by \(t\) has no sections since \(2t<s\).

For the rank-three quadric cone write \(X=\mathbf P(1,1,2)=\operatorname{Proj} k[u,v,w]\) with weights \(1,1,2\); the second Veronese gives \([u^2:uv:v^2:w]\) and its ordinary hyperplane line bundle is the weighted \(\mathcal O_X(2)\). The vertex-free open set has charts \(u\ne0,v\ne0\) isomorphic to \(\mathbb A^2\), and their intersection has units \(k^\times(v/u)^{\mathbb Z}\). Thus its line bundles are exactly weighted \(\mathcal O_X(j)\) there. Such a bundle has degree \(j\) on a general conic: after avoiding the vertex, the weighted hyperplane equation solves for \(w\) in terms of \(u,v\), so the conic is \(\mathbf P^1\) with these weight-one coordinates. The weighted sheaf \(\mathcal O_X(j)\) is the extension from this open set; on the \(w\ne0\) chart this follows by intersecting the two degree-\(j\) localizations at \(u,v\) in the \(w\)-localized ring. Weighted \(\mathcal O_X(j)\) has \(H^1=0\) for every \(j\) and its \(H^0\) is the degree-\(j\) weighted polynomial space. For example, on the three affine coordinate charts the Čech complex splits into individual Laurent monomials. Each monomial occurs precisely in the localizations whose index set contains all its negative-exponent variables. This complex is exact in middle degree; only a monomial negative in all three variables contributes to \(H^2\), and terms without negative exponents give \(H^0\).

A descended line of conic-degree \(-j\) with \(j\le s\) would give a nonzero section of \(E\otimes\mathcal O_X(j)\) in weighted notation. The section across the vertex follows from the just-described extension and local freeness of \(E\). Sequence (2), locally split since the \(F_i\) have no common point, remains exact after the weighted twist even at the vertex. Its middle sheaves now have weights \(j-2(\deg F_i+\deg F_k)<0\) and the first has vanishing \(H^1\), so there is no section. In particular the unbalanced conic splitting would contradict §2 by descent. The general smooth conic is again balanced \(\mathcal O(-s)^2\), giving the same required vanishing. This completes the integral quadric cases.

## 4. Reducible and doubled quadrics

We use the plane syzygy bundles \(E_{\Pi}\) on the reduced plane component(s). On each plane \(E_{\Pi}\) is stable, since (2) and \(H^1(\mathbf P^2,\mathcal O(d))=0\) imply that \(H^0(E_{\Pi}(d))=0\) for \(d<a+b\), while \(s/2<a+b\). The fibre splitting on a general line is therefore balanced by §2. If \(s\) is even, neither summand of \(E_{\Pi}|_D(t)\) has a section (\(t=s/2-1\)); if \(s\) is odd then \(t=(s-1)/2\), and \(E_{\Pi}|_D(t)=\mathcal O\oplus\mathcal O(-1)\). Its unique global-section line evaluates nonzero everywhere and has the nonzero derivative of §2 on the incidence.

**Two different planes.** Let their intersection line be \(B\). A general conic section is \(D_1\cup D_2\), joining a line in each plane at \(x\in B\). If \(s\) is even there is no section on either component. If \(s\) is odd, the two distinguished sublines at the node must match to give a section; the ambient fibres are identified by their common evaluation kernel at \(x\). If they matched for a general hyperplane, then for a general fixed \(x\in B\) the two values would match for independently chosen lines through \(x\) in the two planes: any such pair different from \(B\) spans exactly one hyperplane. Each value would be constant on the general line pencil through \(x\). Its relative derivative would consequently be zero at \(x\) on a general line \(D_i\) meeting \(B\), contrary to the pointwise nonvanishing on a general line in §2. Thus for the general hyperplane the sublines do not match, so \(H^0(E_C(t))=0\).

**Double plane.** Write \(Q=x^2\) and use coordinates \(y,z,w\) on the plane \(x=0\), with a general line \(D:w=0\) there. The plane sections \(w+u x=0\) give the plane doubled lines, all supported on \(D\). Put \(f_i=F_i(0,y,z,w)\) and \(f_i^0=f_i(y,z,0)\). If \(s\) is even, no syzygy survives modulo \(x\) at degree \(t\), and one divisible by \(x\) would give a degree-\((t-1)\) syzygy on \(D\), again none. Suppose \(s\) is odd. There is one nonzero syzygy line \(h=(h_i(y,z))_i\) in degree \(t\) among the \(f_i^0\), and none in degree \(t-1\). We claim
\[
   D_h=\sum_i h_i\,\partial_w f_i(y,z,0)\notin(f_1^0,f_2^0,f_3^0)_{t-1}.
   \tag{3}
\]
If instead \(D_h=\sum_i v_i f_i^0\), move \(D\) to \(w=\theta r(y,z)\), with \(r\) a linear form, and choose its unique syzygy vector rationally in \(\theta\) near zero, continuing \(h\) (constant-rank elimination). Its derivative at zero satisfies \(h_i'=-r v_i+\lambda h_i\), by differentiating the syzygy relation and the one-dimensional kernel at degree \(t\). At any point of \(D\), choose the nonzero \(r\) vanishing there. The varying lines then stay in the pencil through that point and give its nonzero pencil tangent. Evaluating the derivative, its class modulo \(h\) at that fixed point is zero. This contradicts §2, proving (3).

On \(w+u x=0\), reduction modulo \(x^2\) gives the coefficients
\[
 f_i^0+x\big(\partial_xF_i(0,y,z,0)-u\,\partial_w f_i(y,z,0)\big).
\]
A syzygy in degree \(t\) must reduce to a nonzero scalar multiple of \(h\) (otherwise divide by \(x\) to get the forbidden degree-\((t-1)\) syzygy). Normalize that scalar to one. The coefficient of \(x\) can be killed by choosing first-order corrections to the syzygy coefficients if and only if
\(\sum_i h_i(\partial_xF_i-u\,\partial_w f_i)\) lies in the same degree-\((t-1)\) ideal piece as in (3). By (3) this is possible for at most one \(u\). Choose another \(u\); then the doubled conic has no degree-\(t\) syzygy. All ranks are covered, and (1) gives the required Lefschetz map.