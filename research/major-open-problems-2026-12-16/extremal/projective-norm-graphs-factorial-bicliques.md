# Factorial bicliques and the common-neighbor law in projective norm graphs

Research manuscript candidate, 17 December 2026. All characteristic claims include characteristic two; the quadratic ramification there is handled using a transverse trait with separable generic fiber, not tame ramification.

Write \(N_{K/F}\) for the multiplicative norm. For a prime power \(q\) and \(t=d+1\), the vertices of \(\mathrm{NG}(q,t)\) are \((x,a)\in \mathbb F_{q^d}\times\mathbb F_q^\times\), with distinct vertices adjacent if \(N_{\mathbb F_{q^d}/\mathbb F_q}(x+y)=ab\). Put \(D=d!\).

**Theorem.** For each fixed \(t\ge4\) and every \(1\le s\le D\), the number of labeled embeddings of \(K_{t,s}\) in \(\mathrm{NG}(q,t)\) is
\[
 q^{t^2}+O_t(q^{t^2-1/2}),
\]
uniformly over prime powers \(q\). In particular the largest possible number \(s(t)\) of common neighbors attained by some \(t\) vertices for every sufficiently large prime power is exactly \((t-1)!\). For a uniformly random ordered tuple of \(t\) distinct vertices, its number of common neighbors converges to the number of fixed points of a uniformly random permutation of \(D\) letters. This includes probability \(1/D!+O_t(q^{-1/2})\) of attaining the maximum.

The proof establishes full symmetric geometric monodromy for a universal family of finite Segre projections with **decomposable** coordinate sections. It uses variable coefficients and variable target together; it does not assert full symmetric monodromy at every specialization of the coefficients.

## 1. Universal decomposable Segre projection

Work first over an algebraically closed field \(k\) of arbitrary characteristic. Let \(d\ge3\), \(i=0,\ldots,d\), \(j=1,\ldots,d\). Let \(A\) be the open parameter space of nonzero binary linear forms \(\ell_{ij}\), with distinct zeros for the \(d+1\) forms in each column \(j\). It is open in affine \(2d(d+1)\)-space. On \(X=(\mathbb P^1)^d\), put
\[
 F_i(u)=\prod_{j=1}^d\ell_{ij}(u_j),\qquad
 f_\ell(u)=[F_0(u):\cdots:F_d(u)]\in\mathbb P^d.
\]
The \(F_i\) are sections of \(\mathcal O(1,\ldots,1)\). At any \(u\) each column can make at most one of them vanish, so they have no common zero. The map is finite: it is proper and no fiber can contain a curve, since its pullback of \(\mathcal O(1)\) is ample and would have degree zero on a contracted curve. It is surjective as a finite morphism of equal dimensions, and its degree is the top intersection of \(\mathcal O(1,\ldots,1)\), namely \(D=d!\).

Use the target torus where all \(F_i\) coordinates are nonzero, with representative \(\alpha_0=1\). Let \(B=A\times(\mathbb G_m)^d\), of dimension \(M=2d(d+1)+d\). The universal incidence \(\mathcal X=\{(\ell,u): f_\ell(u)\text{ in the torus}\}\) maps to \(B\) by \((\ell,u)\mapsto(\ell,f_\ell(u))\). It is finite flat of degree \(D\) by finiteness and miracle flatness (smooth source and target of the same dimension), and \(\mathcal X\) is smooth and irreducible as an open in \(A\times X\). For a point \(u\) use local affine coordinates on each projective factor with \(u_j=0\), and put
\[
 c_{ij}=\ell_{ij}(u_j)\ne0,\qquad
 \ell_{ij}(u_j+s_j)/c_{ij}=1+x_{ij}s_j.
\]
The \(c_{ij}\) are arbitrary nonzero scales, and the \(x_{ij}\) are arbitrary with distinct values within each column. At \(u\) the normalized derivative of \(F_i/F_0\) has row \(x_i-x_0\), where \(x_i=(x_{i1},\ldots,x_{id})\). By varying these rows, the derivative has full rank somewhere, so the cover is generically separable and is finite étale over a nonempty open \(B^{\mathrm{et}}\).

## 2. Pair incidence and two-transitivity

Consider ordered distinct \(u,v\) in the same torus fiber. Choose projective coordinate charts with \(u_j=0\), and \(v_j=1\) if that coordinate differs and \(v_j=0\) otherwise. This can always be done; the binary linear form parameters transform invertibly. For fixed active-coordinate pattern \(J=\{j:u_j\ne v_j\}\), \(|J|=k_0\), the coordinate changes can also be made algebraically on open charts of the space of pairs of that pattern. The common ratio condition is
\[
   z_{ij}=1+x_{ij}\quad(j\in J),\qquad
   \prod_{j\in J}z_{ij}=\rho\in k^\times
          \quad\text{for every row }i.                         \tag{1}
\]
Here \(z_{ij}\ne0\), the original scales \(c_{ij}\) remain free, and \(x_{ij}\) for \(j\notin J\) are unrestricted except for columnwise distinctness. The ratio is the same across rows exactly when \(f_\ell(u)=f_\ell(v)\). The projective target is then already determined by \((\ell,u)\).

If \(k_0=1\), condition (1) repeats the sole active \(x\)-value in every row, so the pattern is forbidden in \(A\). Otherwise each row has \(d\) scale parameters and \(d-1\) ratio-or-inactive-slope parameters, the active torus of product \(\rho\) having dimension \(k_0-1\). The pair \(u,v\) varies in dimension \(d+k_0\); \(\rho\) adds one. Thus the stratum has dimension at most \(M-(d-k_0)\). For \(k_0=d\) it is irreducible of dimension \(M\): on a dense product of affine coordinate charts the ratio transformation uses the nonzero differences \(v_j-u_j\) and identifies the row constraints and common \(\rho\) with a product of tori. The remaining columnwise inequalities are open. Equivalently, over the irreducible space of pairs with every coordinate distinct, the charts give locally products with the same irreducible open fiber. These charts cover all pairs, including points at infinity; the product has a nonempty open satisfying distinctness, since no active coordinate of the product torus is constant for \(d\ge2\).

All other pair strata have dimension below \(M\), hence are absent over a nonempty open of \(B\). The off-diagonal fiber square over that open and the étale locus is irreducible. The monodromy is consequently transitive on ordered distinct pairs of sheets, by the usual equivalence between connected components of finite étale covers and orbits of the étale fundamental group. In particular it is two-transitive.

## 3. A single ramified point on a general branch value

**Claim.** Parameter-target pairs with two distinct non-étale points in their fiber lie in a subset of dimension at most \(M-2\).

For \(2\le k_0<d\), use (1). In the variables \(x_i\), the allowed row variety spans affine \(d\)-space: the active product torus has no affine-linear equation in its coordinates, since, after solving for one coordinate, \(1,z_1,\ldots,z_{k_0-1},\rho/(z_1\cdots z_{k_0-1})\) are distinct Laurent characters; the inactive directions are free. Thus affine dependence of the \(d+1\) rows \(x_i\), equivalent to singularity at \(u\), is a genuine divisor condition, not automatic. Distinctness of each column is an open condition and can be achieved simultaneously with affine independence. Adding this one condition to the stratum dimension bound \(M-(d-k_0)\) gives at most \(M-2\).

For \(k_0=d\), fix \(\rho\ne0\) and coordinates as in (1), and denote \(S_\rho=\{z\in(\mathbb G_m)^d:\prod_j z_j=\rho\}\). The singularity condition at \(u\) is precisely affine dependence of the \(d+1\) row points \(z_i\in S_\rho\). At \(v\) the normalized row slopes are \(x_{ij}/(1+x_{ij})=1-z_{ij}^{-1}\), so the second condition is affine dependence of \(z_i^{-1}\). We prove that these two determinant divisors on \(S_\rho^{d+1}\) are irreducible and distinct. It suffices to prove this before imposing columnwise distinctness.

Eliminate \(z_d=\rho/(z_1\cdots z_{d-1})\). A general affine hyperplane in the \(z\)-coordinates cuts \(S_\rho\) by a Laurent polynomial \(h=a_0+\sum_{j=1}^d a_j z_j\) with \(a_1,\ldots,a_d\ne0\). Its Newton polytope is the \((d-1)\)-simplex
\[
 P=\operatorname{conv}(e_1,\ldots,e_{d-1},-\mathbf 1),
\]
whose edges are primitive for \(d-1\ge2\). This simplex is Minkowski-indecomposable as a lattice polytope up to addition of a point. To see this, in a putative sum of two lattice polytopes each vertex decomposes into the two exposed vertices. The corresponding differences along a primitive edge force the entire edge vector into one summand and zero into the other: exposed summand edge faces are parallel and lattice length adds. Around any triangular face, each summand's increments must sum to zero, while no proper nonempty subset of the three edge vectors does so. Therefore the three edges are assigned to the same summand. All edges of a simplex link through such triangles, so one summand gets them all; the other has the same vertex at every normal cone of every vertex of \(P\). Every summand vertex occurs at a generic exposing functional for both summands, hence the other is a point. As Newton polytopes add under multiplication of nonzero Laurent polynomials over a field, \(h\) is irreducible in the Laurent ring. This also holds over any algebraic closure of a hyperplane parameter field.

The affine hyperplane section \(T=S_\rho\cap\{h=0\}\) is thus integral of dimension \(d-2\). It spans its hyperplane: if an additional affine-linear function vanishes on \(T\), then its Laurent polynomial is divisible by \(h\); its Newton polytope is contained in \(P\), so the quotient has a point Newton polytope and that point is zero. Indeed the sum of a full-dimensional polytope and a polytope containing a nontrivial segment strictly increases volume, and any translate of \(P\) contained in \(P\) has zero translation. Thus the new equation is a scalar multiple of \(h\).

Parameterize dependent row tuples by a hyperplane containing the tuple. The space of affine hyperplanes has dimension \(d\). For a generic hyperplane the row-tuple fiber \(T^{d+1}\) is geometrically integral of dimension \((d+1)(d-2)\) and a generic tuple spans that hyperplane, so the unique dominating component of the incidence has image of dimension \(d+(d+1)(d-2)=d^2-2\). For any special hyperplane the section has dimension at most \(d-2\), since \(S_\rho\) spans ambient affine space. The non-generic hyperplanes lie in a proper closed subset of hyperplane space (it suffices to exclude the ones with some \(a_j=0\)), so any incidence component not dominating that space has dimension at most \(d^2-3\). The affine-dependence locus is the zero set of a nonzero determinant in the smooth torus product of dimension \(d^2-1\); it is a pure divisor. It follows that it has only one irreducible component. Inversion is an automorphism from \(S_\rho\) to \(S_{\rho^{-1}}\), so the same statement holds for the inverse-row determinant.

The two divisors are not the same: for a hyperplane with the full Newton simplex above, the inverse of \(T\) is not contained in any affine hyperplane. Otherwise some nonzero Laurent expression \(g=b_0+\sum_j b_j z_j^{-1}\) vanishes on \(T\). The expression is indeed nonzero because its characters are distinct. It is divisible by \(h\), with Newton polytope contained in \(-P\). Since \(P\) and \(-P\) have the same volume, the quotient would again have point Newton polytope, making \(P\) a translate of \(-P\). This is impossible: a simplex of dimension at least two is not centrally symmetric. Hence choose \(d+1\) points of \(T\) whose inverses are affinely independent. Their coordinates can still be chosen columnwise distinct, if desired, since \(T\) spans a non-coordinate hyperplane and no coordinate is constant on it. Thus the two distinct irreducible divisors intersect in codimension at least two. The argument holds at every \(\rho\) and pair, with the free scales not involved. It proves the claim also in the full active pattern.

## 4. A quadratic local fiber gives a transposition in every characteristic

A source point ramifies when the \(d+1\) rows \(x_i\) at \(u\) lie in an affine hyperplane. In the single-root incidence these rows are otherwise arbitrary; their determinant locus is a divisor. On a nonempty open part the rank is \(d-1\), the null direction is \(h\), and the left kernel is given by an affine dependence \(\lambda_i\) satisfying \(\sum_i\lambda_i=0\), \(\sum_i\lambda_i x_i=0\). Along \(u+\tau h\), the normalized factors expand as
\[
 \prod_j(1+\tau h_j x_{ij})
    =1+\tau(h\cdot x_i)+\tau^2 Q_h(x_i)+O(\tau^3),\qquad
 Q_h(x)=\sum_{j<k}h_jh_k x_jx_k .
\]
The first coefficient is the same in all rows. In the normalized target-coordinate ratios it cancels; the second coefficient in the cokernel is exactly \(\sum_i\lambda_i Q_h(x_i)\). This is nonzero on a nonempty open in the ramification divisor. To exhibit this, take \(h=(1,1,0,\ldots,0)\) and choose \(d+1\) generic rows on \(x_1+x_2=c\). On that hyperplane \(Q_h=cx_1-x_1^2\) is not affine, even in characteristic two. Choose \(d\) rows affinely independent and the remaining row outside the affine interpolation of this quadratic; all column entries can still be made distinct. This gives the desired nonzero value and rank. In local coordinates on the divisor the condition is open; one may solve for the affine dependence on a minor of rank \(d-1\).

At such a point \(u\), the local scheme fiber has length exactly two. In formal coordinates eliminate \(d-1\) independent equations by the formal implicit-function theorem, leaving a one-dimensional parameter tangent to \(h\). The last equation has zero linear term and, after the cokernel combination, the nonzero quadratic term just computed. Transverse corrections of order two do not alter it because the cokernel equation has zero differential. The same calculation applies to the universal map, whose additional coefficient directions map by the identity.

The image of this open ramification locus has dimension \(M-1\) by finiteness. By §3 choose a closed geometric point \(b\) in the image with just one non-étale point in its fiber, the local length-two point described above. In local affine target coordinates, choose a line through \(b\) with tangent transverse to the image of the differential at that point and with generic point in \(B^{\mathrm{et}}\). Such a direction exists: the tangent image is a hyperplane, and avoiding containment in a proper closed set follows by requiring a nonzero initial homogeneous coefficient of a polynomial vanishing on that set. Complete the line at \(b\), with uniformizer \(s\). By formal implicit solution of the \(M-1\) independent transverse linear equations, the local pullback factor at the ramified point has ring \(k[[z]]\), and \(s=z^2\) times a unit, since the remaining quadratic coefficient is nonzero. The other fiber points are étale, giving trivial single-sheet factors over \(k[[s]]\) (residue field algebraically closed). The ramified factor is finite of degree two over \(k[[s]]\), and its generic extension is **separable** because the line's generic point lies in \(B^{\mathrm{et}}\). Its quadratic Galois action on the punctured trait swaps its two sheets, fixing every other sheet. This provides a transposition in the geometric monodromy by pullback of the finite étale cover. In characteristic two it is a wild quadratic, not a tame-inertia argument; generic étaleness is what excludes the inseparable possibility \(k((z))/k((z^2))\).

Two-transitivity from §2 and this one transposition imply full \(S_D\), by conjugating the transposition to every pair of letters.

## 5. Finite-field descent and the uniform count

Fix \(d\), and allow \(F=\mathbb F_q\), \(K=\mathbb F_{q^d}\) to vary. The natural base parameters over \(F\) are \(a_i,b_i\in K\) for \(i=0,\dots,d\) and \(\alpha_i\in F^\times\), \(\alpha_0=1\). The source coordinate of the cover is \(\operatorname{Res}_{K/F}\mathbb P^1\), and \(F_i\) descends as the norm of \(a_iY+b_iZ\). Indeed \(K\otimes_F\overline F\simeq\overline F^d\), giving all **independent** coefficient coordinates of §1 after base change; Frobenius permutes the \(d\) coefficient columns and the \(d\) source coordinates **together**, leaving the row target \(\alpha_i\) fixed. The products descend along with the common line bundle \(\mathcal O(1,\ldots,1)\). Restrict to \(a_i\ne0\) at all embeddings and distinct roots in each column. On rational points this is exactly \(a_i\in K^\times\) and distinct left first coordinates \(b_i/a_i\).

By §4 the cover over the finite étale open has full geometric \(S_D\) after this base change, so the cover of ordered \(s\)-tuples of distinct points of its fiber is geometrically irreducible, for every \(1\le s\le D\). This is transitivity of \(S_D\) on ordered \(s\)-tuples. Restrict further to finite \(y_m\) and, if desired, require every pair of right coordinates to differ **at every embedding**, and all right first coordinates to be distinct from the left first coordinates. These are open nonempty conditions: a coordinate-at-infinity or specified first-coordinate equality cuts out a proper closed condition in the single-root incidence (its image is proper by finiteness), and a coincident coordinate of two distinct sheets has lower dimension by §2. These sufficient generic inequalities need not be imposed in the total graph count.

To count exactly labeled bicliques, consider the explicit affine incidences with \(s\) finite \(y_m\in K\):
\[
 N(a_i y_m+b_i)=\alpha_i\, N(a_0 y_m+b_0)
      \quad(1\le i\le d,\ 1\le m\le s),\qquad
 N(a_0 y_m+b_0)\ne0.
 \tag{2}
\]
Require the indicated left normalization conditions and \(N(y_m-y_{m'})\ne0\) for \(m\ne m'\). Require that the left vertices \((b_i/a_i,\alpha_i/N(a_i))\) and the right vertices \((y_m,N(a_0 y_m+b_0))\) do not coincide. This last exclusion is the complement of the simultaneous equations \(a_i y_m-b_i=0\) and \(N(a_i)\,N(a_0 y_m+b_0)-\alpha_i=0\). The left and right vertices within each list are already distinct. All conditions are polynomial equalities or open conditions of bounded complexity in coordinates of any \(F\)-basis of \(K\), depending only on \(d,s\).

This incidence has a unique geometrically irreducible component of top dimension \(M\). In fact on the étale open (2) with its exclusions is a nonempty open of the geometrically irreducible ordered-sheet cover. Outside that base open, the projection is quasi-finite, by finite degree of the projective map at every base parameter, so any additional subset has dimension at most \(M-1\). This argument also proves uniqueness over \(\overline F\) and thus definition over \(F\) of the top component. Degrees of closures of the components are bounded uniformly, by Bézout from the displayed bounded-complexity description. The bounded-degree Lang–Weil estimate, as in [Lang–Weil, Theorem 1](https://doi.org/10.2307/2372655) or [Ghorpade–Lachaud §6](https://www.mathnet.ru/php/archive.phtml?jrnid=mmj&option_lang=eng&paperid=65&wshow=paper), now gives
\[
 \#\{\text{\(F\)-points of (2) with the exclusions}\}
          =q^M+O_d(q^{M-1/2}).
\]
This uses bounded ambient dimension and degrees, not a fixed chosen field, and the lower-dimensional components/open-boundary losses contribute \(O_d(q^{M-1})\). In particular no assumption about an arithmetic monodromy subgroup or which extensions split a fixed specialized polynomial is needed.

For each labeled biclique with ordered left side \((x_i,A_i)\) and right side \((y_m,B_m)\), the first coordinates of left vertices must all be distinct: if \(x_i=x_{i'}\) with \(A_i\ne A_{i'}\), a common neighbor would imply \(A_iB_m=A_{i'}B_m\) with \(B_m\ne0\). Right first coordinates are distinct for the same reason. Its exact number of lifts to (2) is
\[
 \frac{(q^d-1)^{d+1}}{q-1}.
 \tag{3}
\]
Indeed choose \(a_1,\ldots,a_d\) freely nonzero, choose \(a_0\) with \(N(a_0)=A_0^{-1}\) (there are \((q^d-1)/(q-1)\) such choices by surjectivity of norm), and set \(b_i=a_ix_i,\ \alpha_i=A_iN(a_i)\). Then \(\alpha_0=1\) and the right scalar is \(N(a_0y_m+b_0)=B_m\); conversely these are all lifts. Dividing the Lang–Weil count by (3) gives exponent \(M-d(d+1)+1=(d+1)^2=t^2\), with leading coefficient 1. This is the labeled random-graph asymptotic (edge density \((1+o(1))/q\), vertex count \((1+o(1))q^t\)).

## 6. Maximum, law, and priority

For distinct left first coordinates the projective map has degree \(D\) and, being finite flat, has at most \(D\) geometric points in any fiber. Thus at most \(D\) common neighbors; the fully split count proves the upper bound is attained for all sufficiently large \(q\). For repeated left first coordinates with distinct vertices there are no common neighbors. These observations also recover the classical excluded \(K_{t,(t-1)!+1}\) bound of [Alon–Rónyai–Szabó](https://page.mi.fu-berlin.de/szabo/PDF/projective.pdf).

For a uniform ordered tuple of distinct left vertices, let \(Z\) be the number of graph common neighbors, so \(0\le Z\le D\). Its \(s\)-th falling factorial moment counts ordered right choices by definition and is the labeled \(K_{t,s}\) count divided by the number of ordered distinct left tuples. The latter is \(q^{t^2}(1+O_d(1/q))\), giving \(1+O_d(q^{-1/2})\) for every \(s=1,\dots,D\). A random permutation of \(D\) elements has those moments equal to 1 exactly (choose ordered fixed labels). On \(\{0,\ldots,D\}\) the factorial moments determine the law by an invertible triangular system, so each limiting probability and the stated error follow.

The largest-biclique question was explicitly raised in the [2019 Bayer–Mészáros–Rónyai–Szabó preprint](https://arxiv.org/abs/1908.05190). Their combined [published paper, §4](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/subgraphs-of-the-projective-norm-graph/0E40F7783A6A1E41E4D7285DCEDB6DDB) proves \(s(4)=6\), identifies \(s(t)\) for \(t\ge5\) as open and proposes the factorial answer, asks for the order of the \(K_{4,6}\) count (Conjecture 3), and asks for the random leading asymptotic for \(K_{t,s}\) up to \(s(t)\) (Conjecture 4(i)). The theorem above gives all those scopes, not Conjecture 4(ii) on cliques or an upper/lower exponent change for unrestricted Zarankiewicz numbers. [Nistal, aiXiv:2612.05541](https://aixiv.online/abs/2612.05541) concerns clique size and clique subgraph counts; its clique size produces some bicliques but not the factorial assertion for \(t\ge5\), and its monodromy concerns a different polynomial family. A targeted search of these sources and norm-graph biclique/monodromy keywords found no previous exact factorial/common-neighbor law; this is not certified priority.