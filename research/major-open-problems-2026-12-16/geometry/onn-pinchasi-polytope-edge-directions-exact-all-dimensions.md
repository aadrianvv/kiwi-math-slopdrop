# Exact eventual minimum edge directions of a polytope, in every fixed dimension

Let \(f_d(n)\) be the least number of unoriented edge directions (parallel classes of edges) of a full-dimensional \(d\)-polytope with exactly \(n\) vertices. For fixed \(d\geq3\), write \(k=d-3\) and put
\[
 V_d(D)=2\sum_{j=0}^{d-1}\binom{D-1}{j},\qquad
 B_d(D)=2\!\!\sum_{\substack{0\leq j\leq d-1\\ j\equiv d-1\pmod2}}
 \left(2\binom{D-2}{j-2}-\binom{D-4}{j-4}\right),\qquad
 L_d(D)=\sum_{q=0}^{k}\binom{D-5}{q}.
\]
Binomial coefficients with negative lower index are zero. Set \(\gamma_d(D)=\operatorname{oddceil}(B_d(D)+L_d(D))\), the smallest odd integer at least that sum.

**Theorem.** For every fixed \(d\geq3\) and all sufficiently large \(n\), let \(D\) be the least integer with \(n\leq V_d(D)\). Then
\[
 \boxed{
 f_d(n)=
 \begin{cases}
  D+1,& n\ \text{odd and } V_d(D)-n<\gamma_d(D),\\
  D,&\text{otherwise}.
 \end{cases}}
\]
The largest odd vertex count with exactly \(D\) edge directions is \(V_d(D)-\gamma_d(D)\) for all sufficiently large \(D\). In particular the odd deficit at the top is \(5D^{d-3}/(d-3)!+O_d(D^{d-4})\) for \(d\geq4\). In dimension three \(\gamma_3=5\), and the companion gives the numerical threshold \(n\geq275\); in dimension four \(B_4+L_4=5D-12\). All constructions can be taken rational.

This incorporates the exact eventual inverse in the three-dimensional companion and extends it to every fixed dimension. The prior minimum/order and the zonotopal chamber bound are attributed there to [Onn–Pinchasi, 2004](https://www.sciencedirect.com/science/article/pii/S0097316504000470). The additional tools used here are standard: the coefficient form of the broken-circuit theorem and region count for affine arrangements are stated together in [Postnikov–Stanley, *Deformations of Coxeter hyperplane arrangements*, Theorems 2.1 and 4.5](https://math.mit.edu/~rstan/papers/deform.pdf#page=7); see [Stanley's notes, Lemma 2.1 and Theorem 2.5](https://sites.math.duke.edu/~ezra/PCMI2004/stanley.jcp.pdf#page=21) for deletion–restriction and Zaslavsky's formulas. An affine circuit here means a minimal dependent family with nonempty intersection; hence its normal vectors are minimally dependent. Its broken circuit deletes the smallest member in the chosen order.

## 1. Arrangement deficit and the only competitive geometry

As in the three-dimensional proof, let \(E\) be the actual \(D\) edge directions of \(P\), represented by nonzero vectors, and use the arrangement of the hyperplanes \(H_e=e^\perp\). Each open chamber is labeled by the unique maximizing vertex of \(P\). Components of the adjacency graph retaining the equal-label facets correspond exactly to vertices. Indeed each vertex has a convex full-dimensional normal cone, and a generic path in its interior connects any two chamber interiors with that label by facet crossings. Say a facet is missing if its two labels agree. For a fixed \(H_e\), its different arrangement facets identify disjoint chamber pairs: a given chamber has at most one facet in that hyperplane, its convex intersection with \(H_e\).

At a facet in \(H_e\), let \(\lambda\geq0\) be the coefficient of \(e\) in the difference of labels, from the negative to positive side. Wherever \(H_e\cap H_f\) is contained in no third hyperplane, the local four chamber labels give a closed quadrilateral with edge directions alternating \(e,f\), possibly with zero sides. Linear independence of \(e,f\) forces the two coefficients for \(e\) to agree. Hence on \(H_e\), \(\lambda\) is constant across the ordinary restriction facets. It can change only across the exceptional hyperplanes of \(H_e\) corresponding to two-dimensional spans containing \(e\) and at least two other directions. It is constant on each of their complementary regions. Because \(e\) occurs as an actual edge direction, \(\lambda>0\) somewhere on \(H_e\) (use a generic point in the relative interior of the normal cone of such an edge).

Write \(b_j(E)\) for the number of no-broken-circuit \(j\)-subsets of \(E\). Their coefficients are independent of the order. The chamber count is
\[
   R(E)=\sum_j b_j(E)
       =2\!\!\sum_{\substack{0\leq j\leq d-1\\j\equiv d-1\pmod2}}b_j(E).
\]
The second equality follows from the vanishing of the nonempty central characteristic polynomial at 1. Comparing with the generic list, whose relevant coefficients are \(\binom Dj\), let \(\Delta=V_d(D)-R(E)\). A missing-facet family identifying \(r\) disjoint chamber pairs contributes at least \(r\) further to the vertex deficit.

If a two-dimensional span contains at least four directions, it gives at least three distinct broken pairs (use its smallest direction and three pairs from the rest). The same holds if there are at least three spans containing three directions, since a pair determines its span. Each such pair excludes \(\binom{D-2}{k}\) subsets of size \(d-1\), and each pair of these exclusions overlaps in at most \(\binom{D-3}{k-1}\) subsets. Therefore
\[
 \Delta\geq 6\binom{D-2}{k}-6\binom{D-3}{k-1}.
\]
For \(k\geq1\) this exceeds \(B_d+L_d+1\) for sufficiently large \(D\), by their respective leading coefficients \(6/k!\) and \(5/k!\). For \(k=0\) it gives at least 6.

If there are no such spans, there can be no missing facets, by four-chamber propagation. More generally, if any missing direction \(e\) lies in only one such span, a whole open half of \(H_e\) is missing: the single exceptional restriction hyperplane splits \(H_e\) into two regions on which \(\lambda\) is constant. By central symmetry this accounts for half the chambers of the entire restriction to \(H_e\). Deletion–restriction gives
\[
 R(E|_{H_e})=R(E)-R(E\setminus\{e\})\ \geq\ V_{d-1}(D-1)-\Delta.
\]
Thus the vertex deficit is at least \(\Delta+R(E|_{H_e})/2\geq V_{d-1}(D-1)/2\), of order \(D^{d-2}\), again greater than the claimed optimum for fixed \(d\) and large \(D\).

An odd vertex count always has some missing facet, since \(R(E)\) is even. The only case that can compete for the largest odd count is thus exactly two three-direction spans sharing a missing direction \(e\). Write their triples as \(\{e,a,a'\}\) and \(\{e,b,b'\}\). These five directions, the core, span a three-dimensional space \(W\). Order \(e\) first among the core directions, so the two broken pairs are \(\{a,a'\},\{b,b'\}\). Their excluded subsets in the indicated coefficient parities give exactly the baseline deficit \(B_d\) by inclusion–exclusion.

## 2. Charging slice degeneracies to extra arrangement deficit

In \(H_e\), the two exceptional hyperplanes bound four open wedges, one of which is wholly missing. Choose linear coordinates \((x,y,z)\) on \(H_e\) so that this wedge has \(x,y>0\) and \(z\in\mathbb R^k\) parametrizes the common lineality \(W^\perp\). Homogeneity reduces its chambers to the open strip \(x+y=1\), with \(t=x\in(0,1)\). Each of the \(m=D-5\) extra directions \(f_i\) restricts there to
\[
     v_i\cdot z+A_i+B_i t=0. \tag{1}
\]
Take a generic fixed \(t_0\in(0,1)\). For each minimally linearly dependent subset of the \(v_i\), its unique dependence tests affine consistency by a linear equation in \(t\), and the exceptional isolated roots are finite. We avoid them. A zero \(v_i\) then yields an empty hyperplane in this slice (a restriction identically zero would make \(f_i\) parallel to \(e\), excluded). Nonempty hyperplanes of the slice are distinct: a coincidence at generic \(t_0\) would persist in \(t\), so the restrictions of two extra directions to \(H_e\) would be proportional, giving a third three-direction span with \(e\).

For each \(0\leq q\leq k\), partition the \(q\)-subsets \(J\) of extras into those with dependent normals \(v_i\) (number \(T_q\)), those with independent normals but a broken affine circuit in the slice (number \(U_q\)), and the remaining NBC subsets. The empty set is of the last kind. Independence of normals implies nonempty intersection in the affine slice. Consequently the number of slice regions is
\[
 L_d-\sum_q(T_q+U_q).
\]
Distinct slice regions have distinct extra sign patterns and lie in distinct restricted arrangement chambers inside the wedge, so this is a lower bound for disjoint missing facet identifications.

We claim that
\[
   \Delta\ \geq\ B_d+2\max\!\left(\sum_q T_q,\sum_q U_q\right). \tag{2}
\]
The two bounds in (2) use two valid orders of the original directions. In both, \(e\) is first among the core and its two disjoint broken pairs remain present. Every additional excluded subset charged below avoids both baseline pairs (it uses only core labels in \(\{e,a,b\}\)). The charged cardinality is \(q+2\) if \(q\equiv k\pmod2\), and \(q+3\) otherwise. Both are of the requisite parity and at most \(d-1=k+2\).

* For the \(T_q\) charge use \(e\) first globally. Dependent \(v_i\) mean \(J\cup\{e,a,b\}\) is linearly dependent in the original space, since the rank of the projections of \(J\) modulo \(W\) is below \(q\). If \(q\equiv k\), charge \(J\cup\{a,b\}\): a circuit in \(J\cup\{e,a,b\}\) either contains \(e\), in which case deleting its smallest element \(e\) gives a broken circuit inside the charged set, or it is already contained there. Otherwise charge \(J\cup\{e,a,b\}\) itself, which is dependent.
* For the \(U_q\) charge order all extras first, in their fixed slice order, and then the core beginning with \(e\). Choose an affine circuit \(F\) of the slice less its smallest member inside \(J\). By the choice of \(t_0\), its unique normal dependence is affine-consistent for all \(t\), so from (1) the same linear combination of the \(f_i\) for \(i\in F\) lies in \(\mathbb R e\). If it is zero, \(F\) itself is an original circuit; otherwise \(F\cup\{e\}\) is one. In either case minimality follows from minimal dependence of the \(v_i\) in \(F\), and the smallest member is the same extra member of \(F\). Thus the broken circuit is in \(J\cup\{e\}\). Charge \(J\cup\{e,a\}\) if \(q\equiv k\), and \(J\cup\{e,a,b\}\) otherwise.

In each order separately, all charges are injective even across sizes, because the charged set recovers \(J\) by removing core directions. The parity coefficient formula therefore proves both inequalities in (2), and independence of coefficients from the order permits taking their maximum. Adding the missing-facet bound yields
\[
 V_d(D)-|\operatorname{vert} P|
 \ \geq\
 B_d+2\max(\sum_qT_q,\sum_qU_q)+L_d-\sum_q(T_q+U_q)
 \ \geq\ B_d+L_d .
\]
This covers the only competitive geometry and completes the upper bound, since the vertex deficit is odd.

## 3. Attaining the bound and selecting its parity

Take the same core polytope as in the dimension-three proof in a three-dimensional subspace:
\[
 P_0=\operatorname{conv}(0,e,a)+\operatorname{conv}(0,e,b)
       +[0,a]+[0,a-e]+[0,b]+[0,b-e],
\]
where \(e,a,b\) are the third, first and second coordinate vectors. Add \(m=D-5\) segment directions chosen generically relative to the core, with the additional open strip requirements below. The sum is full-dimensional for large \(D\) and has exactly these directions: every segment direction appears, \(e\) appears on the negative side of either transverse coordinate in \(H_e\), and an exposed edge of a sum cannot have any other direction. Only \(H_e\) has any missing wall, exactly in \(x,y>0\) as before.

Here generic relative to the core means that no circuit of size at most \(d\) involves an extra direction, which is achievable by avoiding finitely many proper determinant loci. The only core circuits are its two triples and the four-element circuit on \(a,a-e,b,b-e\). With \(e\) ordered first among the core, the broken circuit from the four-element circuit contains one of the two baseline broken pairs. Thus the relevant arrangement coefficient deficit is exactly \(B_d\).

Choose the transverse restrictions (1) with every at most \(k\) of the \(v_i\) linearly independent. They may realize either of two possibilities: no \(k+1\) hyperplanes meet in the open strip, or exactly one \((k+1)\)-tuple does so, in a transverse point. For \(k\geq1\), first choose the \(v_i\) generically. For the no-intersection option take all \(A_i\) generic and all \(B_i\) sufficiently small; every minimal dependence has its nonzero consistency residual bounded away from zero throughout \(0\leq t\leq1\). For the second option take \(A_i^0\) making only a selected \(k+1\) family consistent, and choose small \(B_i\) for which its dependence on \(t\) has nonzero slope. Adjust \(A_i=A_i^0-B_i/2\) on the selected family; it meets at \(t=1/2\) and all other consistency residuals remain nonzero. The initial \(A_i^0\) are obtained by specifying compatible constants on the selected family and choosing the rest generically, since any other \(k+1\) family has an outside member with nonzero dependence coefficient. When \(k=0\) the same two choices simply mean zero or one roots of the affine functions of \(t\) in \((0,1)\). These strip requirements are open, so the genericity relative to the core can be imposed simultaneously.

Every \(q\leq k\) subfamily meets the strip in codimension \(q\) by independence of its \(z\)-normals. The single additional intersection, if selected, has codimension \(k+1\). For an arrangement in a convex open set whose nonempty intersections all have the expected codimension, the number of regions is the count of subsets with nonempty intersection there, including the empty subset. This follows inductively by adding one hyperplane: newly split regions are exactly the regions of its restricted arrangement inside the convex open set. Hence the number of missing facets is exactly \(L_d\) or \(L_d+1\) according to the choice. None share a chamber, and no other facets are missing. Thus the two attainable deficits are \(B_d+L_d\) and \(B_d+L_d+1\). Taking the odd one gives equality.


## 4. Inverting the bound: arbitrary even shifts of the vertex count

Fix \(d\), and put \(r=d-1\). Any nonnegative integer \(Q\) can be written
\[
       Q=\sum_\alpha\binom{s_\alpha-1}{r},\qquad
       s_\alpha\geq r+1,\qquad
       \sum_\alpha s_\alpha=O_d\bigl(Q^{1/r}\bigr) \quad(Q\geq1).
       \tag{3}
\]
For \(Q=0\) use the empty list. To prove (3), greedily subtract the largest term at most the current \(Q\), with some \(s\). The remainder is less than \(\binom{s-1}{r-1}=O_d(Q^{(r-1)/r})\), hence at most \(Q/2\) above a dimension-dependent threshold. The cost \(s\) of each such step is \(O_d(Q^{1/r})\), summable geometrically. The bounded remainder below the threshold is handled by terms with \(s=r+1\).

For every fixed \(C>0\), if \(0\leq Q\leq C D^{d-2}\), this uses only \(O_{C,d}(D^{(d-2)/(d-1)})=o(D)\) directions. Realize the parts \(s_\alpha\) as disjoint groups of extra segment directions. Each group lies generically in its own \((d-1)\)-dimensional linear hyperplane, chosen to be the graph of a linear functional over \(H_e\); any extra directions not used in groups are generic singletons. This imposes **no constraint on their projections to \(H_e\)**, so in the odd construction all the open strip requirements of §3 stay available.

Apart from the original core circuits, the only circuits of size at most \(d\) can be arranged to be the \(d\)-subsets of a group. Here is a parameter check. Write each extra vector in a group as \((u,\ell_\alpha(u))\) in the splitting \(H_e\oplus\mathbb R e\), with \(u\) free. Suppose a tested set of at most \(d\) vectors has independent core part and at most \(d-1\) members from each group. Start by choosing the tested extra vectors freely and generically in \(\mathbb R^d\), so the tested set is independent and the projection of each tested group's subfamily is independent in \(H_e\). One can fit each \(\ell_\alpha\) to their specified heights because those projected vectors are independent. Thus the dependence locus for this tested set is a proper polynomial locus in the group parameters. Avoid the finite union over all such sets while remaining in the nonempty open strip conditions on projections. This proves the claimed genericity, and also shows that each group really has rank \(d-1\). All its \(d\)-subsets are circuits.

In any given group, its new broken \((d-1)\)-sets are precisely the \((d-1)\)-subsets that omit the smallest group direction. They number \(\binom{s_\alpha-1}{d-1}\), are disjoint between groups, and none contains one of the baseline broken pairs (whose elements all lie in the core). These additional exclusions affect only the top coefficient \(b_{d-1}\) among the coefficients used in the even chamber formula. Thus grouping adds exactly \(2Q\) to the chamber deficit. In the odd construction, the missing-facet deficit depends only on the restrictions to \(H_e\), and stays at \(L_d\) or \(L_d+1\) as chosen in §3. Hence
\[
          V_d(D)-\gamma_d(D)-2Q
\]
vertices are achievable with \(D\) directions. For the even construction simply dispense with the core and take the zonotope on the grouped list, with no missing facets; it has
\[
          V_d(D)-2Q
\]
vertices. Its same genericity proof uses an arbitrary reference hyperplane in place of \(H_e\), with the core empty and no strip conditions.

Finally let \(D\) be the first index with \(V_d(D)\geq n\). Its deficit \(\delta=V_d(D)-n\) lies in \([0,V_{d-1}(D-1)-1]\) by Pascal's identity, hence is \(O_d(D^{d-2})\). The even construction attains every even deficit in this range. The odd construction attains every odd deficit at least \(\gamma_d(D)\) in this range; §§1–2 exclude every smaller odd deficit. In such an exception, with \(D+1\) directions the new deficit is \(V_{d-1}(D)+\delta\), odd, of order \(D^{d-2}\), and above \(\gamma_d(D+1)=O_d(D^{d-3})\). The odd construction then realizes \(n\) with \(D+1\) directions. The normal-fan bound excludes using fewer than the first \(D\) in every case. This proves the full eventual inverse.
