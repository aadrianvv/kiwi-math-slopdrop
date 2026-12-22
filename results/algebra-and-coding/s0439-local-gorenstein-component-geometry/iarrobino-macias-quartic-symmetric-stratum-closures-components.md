# Components and exact symmetric-stratum closures in socle degree four

Let \(k\) be algebraically closed, in arbitrary characteristic, and use divided powers for inverse systems. Write \(\mathrm{Gor}(H)\) for the reduced, fixed-support variety of embedded local Artinian Gorenstein quotients in \(r\) labelled ambient variables, with \(H=(1,r,s,t,1)\). This is an embedded parameter space, not a quotient by changes of variables. At socle degree four a symmetric decomposition is specified by the middle value \(q\) of its top row:
\[
  \mathcal D_q=\big((1,t,q,t,1),\ (0,h,h,0),\ (0,d,0)\big),
  \qquad h=s-q,\quad d=r-t-h.
\]
Let \(\mathcal B_{t,q}\) be the projective locus of quartic inverse forms, in the same ambient variables, with graded Hilbert function \((1,t,q,t,1)\); their \(t\)-dimensional essential variable spaces vary.

**Result.** Each nonempty stratum \(\mathrm{Gor}(\mathcal D_q)\) has irreducible components in bijection with those of \(\mathcal B_{t,q}\), and these give, upon taking closures for all \(q\), exactly the irreducible components of \(\mathrm{Gor}(H)\). A top component of projective dimension \(b\) yields a local component of dimension
\[
 b+1+dh+\binom{t+h+2}{3}+dq+\binom{r+2}{2}-|H|. \tag{1}
\]
We give an exact closure test inside \(\mathrm{Gor}(H)\) using just the homogeneous catalecticant-image graph and a cubic rank condition. In characteristic zero, all strata with \(t\le4\) are irreducible; for one such \(H\) the component count is the number of integers
\[
                  \max(t,s-r+t)\ \le q\le\ \min\bigl(s,\tbinom{t+1}{2}\bigr).
\]
In particular, at embedding dimension at most three the unique reducible quartic case is \(H=(1,3,3,2,1)\), with two components of dimensions \(16,14\), intersecting in an irreducible locus of dimension \(13\). A generic linear form in \(\mathcal D_q\), when \(t\le4\) in characteristic zero, has power ranks \((2+2t+s-q,\,2+t,\,2,\,1)\). This gives strictly reverse dominance for the distinct \(q\)'s in that range.

This addresses the socle-four scope of [Iarrobino–Macias Marques §3.4 Question 3.24(ii)](https://arxiv.org/pdf/2112.14664#page=41), and gives the stated \(t\le4\) characteristic-zero instance of (v). Their Example 2.27 already has a reducible **single** symmetric stratum in higher socle degree. The canonical top row and its numerical feasibility are prior: see [Iarrobino–Macias Marques, Eq. (1.6) and discussion](https://arxiv.org/pdf/1812.03586#page=3), and their explicit priority for [Masuti–Rossi on socle-four realizability](https://arxiv.org/pdf/1701.03180#page=6). The two decomposition values in the small example below already occur in [Altafi–Iarrobino–Macias Marques, Example 1.9(iv) and Note 2.16(ii)](https://arxiv.org/html/2307.00957v1#Thmexample1.9), which also exhibits a deformation with differing Jordan types within the rank-two stratum. The new scope is the component and closure geometry, not numerical feasibility or these numerical witnesses.

## 1. The quadratic condition after the two upper ranks

Write \(F=f_4+f_3+f_{\le2}\) in divided powers on the ambient degree-one dual space \(V\). Let \(W\subset V\) be the essential space of \(f_4\), \(E=W^\perp\subset V^*\), and \(C\subset\mathrm{DP}^2 W\) the image of the middle catalecticant of \(f_4\). Then \(t=\dim W=H_3\) and \(q=\dim C\). The derivative spaces of order at least \(i\) have dimensions \(\dim\mathfrak m^i\) in the apolar quotient. At order \(\ge3\), the derivative span is \(W\) and the constants. At order \(\ge2\) the quadratic projection has image \(C\); the additional linear projection modulo \(W\) is the map
\[
  P\longmapsto P\circ f_3\bmod W,\qquad P\in\ker(\operatorname{Cat}_2(f_4)).
\]
The dual of this map is \(E\longrightarrow\mathrm{DP}^2 V/C,\ v\longmapsto v\circ f_3\bmod C\), by symmetry of the middle pairing. Thus its rank is \(h=s-q\). Write \(K\subset E\) for the kernel, of dimension \(d=r-t-h\). The linear part of the order-\(\ge2\) span is precisely \(K^\perp\) (and constants).

In the order-one span, the cubic projections add dimension \(t\); among derivatives without cubic top, the quadratic directions modulo \(C\) add \(h\) more. Finally a direction \(v\in K\) can be corrected by choosing \(P_v\) of degree two with \(P_v\circ f_4=v\circ f_3\). The remaining linear component of \((v-P_v)\circ F\) is to be taken modulo \(K^\perp\). Its pairing on \(K\) is the symmetric form
\[
 M(v,v')=(vv')\circ f_2-(P_vP_{v'})\circ f_4, \qquad v,v'\in K. \tag{2}
\]
Indeed \(P_v\circ(v'\circ f_3)=P_vP_{v'}\circ f_4\), so choices of the lifts do not matter. Exact embedding dimension \(r=t+h+d\) is equivalent to nonsingularity of \(M\), the zero-dimensional case being vacuous. This is a nonempty open condition on \(f_2\): the restriction of \(f_2\) realizes any symmetric pairing on \(K\) by divided-power coefficient duality, including in characteristic two. Terms of degrees one and zero impose no additional conditions.

Fix \((f_4,W,C)\) of the stated ranks and choose \(K\) from \(\operatorname{Gr}(d,E)\). Split \(V=(W\oplus U)\oplus Z\) with \(W\oplus U=K^\perp\), \(\dim U=h\), and chosen \(Z\)-coordinates dual to \(K\). The linear condition \(K\circ f_3\subset C\) makes precisely the cubic space
\[
      f_3=g_3(W,U)+\sum_{j=1}^d Z_j Q_j(W),\qquad Q_j\in C.
\tag{3}
\]
This follows term by term in divided powers: any remaining term containing \(Z_j\) would leave a non-\(W\) monomial after differentiation in a \(K\)-direction. Formula (3) has dimension \(\binom{t+h+2}{3}+dq\), and works in local coordinate splittings, hence defines a vector subbundle over the Grassmannian of \(K\)'s. Requiring the actual kernel to be exactly \(K\) is a nonempty open condition there, witnessed with independent pure divided cubes on \(U\). Together with (2) this gives a nonempty open subspace of the bundle over each top form and \(K\).

## 2. Passing from generators to ideals

For fixed \(H\), inverse generators form the open set of cyclic vectors in the universal inverse-system bundle \(I^\perp\to\mathrm{Gor}(H)\) of rank \(|H|\), where \(I^\perp\) is dual to the universal length-\(|H|\) quotient. A cyclic vector is characterized by the rank of its derivative span and forms an open subset. Equivalently this total space is the locus of \(F\)'s with exact \(H\), since \(I=\operatorname{Ann}(F)\) is recovered by the kernel of a constant-rank contraction matrix over \(k[x_1,\ldots,x_r]/\mathfrak n^5\). The projection is open, surjective and has fibers nonempty open in affine \(|H|\)-space. In particular closure of the inverse image of a subset is the inverse image of its closure. These facts apply in the fixed-support, reduced parameter spaces, with no passage to isomorphism classes.

The map \(\mathrm{Gor}(\mathcal D_q)\to\mathcal B_{t,q}\) takes the line of \(f_4\); it is algebraic since the top-degree projection of \(I^\perp\) is a line of constant rank. To see the component correspondence, work over an irreducible component of \(\mathcal B_{t,q}\). Pass to its nonzero affine cone (choosing the scale of \(f_4\)), choose \(K\) as above, and take the open conditions on the bundle of coordinates (3) and \(f_{\le2}\). The result is irreducible: the cone, the Grassmannian bundle and the vector bundles are irreducible over the component, and the open part is nonempty over every top form and flag. For an eligible \(F\), \(K\) was uniquely its kernel, so this construction is the corresponding generator locus. Its image in the ideal stratum is the entire preimage of that top component. This preimage is closed inside the stratum, since the top map is algebraic, and irreducible by the preceding construction. The preimages cover and none is contained in another, proving the bijection. The affine cone adds one to projective dimension, the Grassmannian adds \(dh\), then (3) and the arbitrary \(\le2\) forms add the two displayed terms in (1). Subtracting the \(|H|\)-dimensional generator fibers proves (1).

## 3. The exact relative closure test

On the base of nonzero quartics of essential dimension \(t\) (with their uniquely determined \(W\)), take the graph of
\[
     f_4\longmapsto C=\operatorname{im}\operatorname{Cat}_2(f_4)
                           \quad\text{on the rank-}q\text{ locus}.
\]
Close it in the relative Grassmannian of \(q\)-planes in \(\mathrm{DP}^2 W\) over that base. A resulting pair \((f_4,C')\) necessarily has \(\operatorname{im}\operatorname{Cat}_2(f_4)\subset C'\). The full closure characterization for an ideal \(I=\operatorname{Ann}(F)\) **already in \(\mathrm{Gor}(H)\)** is
\[
 I\in\overline{\mathrm{Gor}(\mathcal D_q)}^{\,\mathrm{Gor}(H)}
 \quad\Longleftrightarrow\quad
 \exists C'\ \text{over }f_4\text{ in this graph closure with}\
 \operatorname{rk}\big(E\longrightarrow\mathrm{DP}^2V/C',
                   \ v\longmapsto v\circ f_3\bmod C'\big)\le h .
\tag{4}
\]
For the closure of an individual component use the graph over its corresponding top component instead. The condition is invariant under the choice of inverse generator of \(I\): a differential unit scales \(f_4\) and changes \(f_3\) only by a matching scale and a first derivative of \(f_4\), annihilated by every \(v\in E\).

For proof, retain the limiting \(C'\) and add a \(d\)-plane \(K\subset E\), with the condition \(K\circ f_3\subset C'\) and all lower forms free. Formula (3) continues to describe a constant-rank vector bundle, now on the closed graph and the Grassmannian bundle of \(K\)'s, because \(C'\subset\mathrm{DP}^2 W\) still has dimension \(q\). Over the dense rank-\(q\) graph, the open conditions of §1 give exactly the inverse generators of \(\mathcal D_q\); this locus is dense in the entire enlarged bundle, component by component. Forgetting the flags \(C',K\) is proper onto its image in the ambient space of \(F\)'s with essential top dimension \(t\): the conditions are closed in projective Grassmannian bundles over that ambient space. Therefore its image is the closure of the generator locus. Intersect with the fixed-\(H\) generator locus and use the open projection of §2. Finally the existence of \(K\) is equivalent to the rank bound in (4), since \(\dim E-d=h\).

The map modulo \(\mathrm{DP}^2 W\) factors through the map modulo \(C'\), so its rank is no greater than the rank in (4). Consequently every point in the closure of \(\mathcal D_q\) has rank at most \(s-q\) modulo \(\mathrm{DP}^2 W\). On each component of the stratum with label \(q'<q\), that latter rank is generically \(s-q'>s-q\), as witnessed at every top flag by the independent added cubes. Thus no closure from the higher label \(q\) contains a component of a lower-label stratum. In the reverse direction containment is excluded because catalecticant rank can only drop. Within one label, distinct components remain distinct after taking closure, by intersecting with their original stratum. Since finitely many strata cover \(\mathrm{Gor}(H)\), these closures are exactly its irreducible components.

## 4. Explicit low top-codimension outputs in characteristic zero

For \(t=1,2\) the graded top loci are irreducible directly. For binary quartics the rank-two locus is the open part of the incidence of a line of quartics killed by a fixed projective quadric: every nonzero quadratic differential operator maps \(\mathrm{DP}^4 W\) surjectively to \(\mathrm{DP}^2 W\) by duality with injective multiplication, so its projective kernel has dimension one. On the exact rank-two locus the annihilating quadratic is unique up to scale, giving projective dimension \(2+1=3\). The rank-three locus is open in \(\mathbb P^4\). For \(t=3\) use [Diesel, §§2.7–2.8](https://msp.org/pjm/1996/172-2/pjm-v172-n2-p05-p.pdf), and for \(t=4\), [Kapustka et al., Theorem 1.3, Propositions 6.1, 6.8 and 6.9](https://arxiv.org/pdf/2111.05817#page=4). In the latter the exact middle rank strata other than six and seven are open subsets of irreducible catalecticant rank loci (secant varieties or the full space). At six use the same-rank containments into the closure of [400]; at seven they lead into the closure of [300a]. This uses the reduced graded loci, not primality of the minors. The complex conclusions give geometric irreducibility over any algebraically closed characteristic-zero field by base change from \(\overline{\mathbb Q}\). For \(t\le4\) the possible graded middle ranks are all integers from \(t\) through \(\binom{t+1}{2}\), by the same classifications (or realizing the interval with independent squares of \(q\) linear directions).

When \(r\le3\), two admissible \(q\)'s are possible only for \(r=3,t=2,s=3\), where \(q=2,3\) both occur. Formula (1) gives dimensions \(16,14\), respectively. In (4) for \(q=3\) the only \(C'\) is all of \(\mathrm{DP}^2W\) and the rank bound is zero; the graph includes every essential binary quartic of rank two. Hence the intersection with the \(q=2\) stratum requires the new-direction derivative of \(f_3\) to be binary and outside its actual \(C\). In split coordinates this is \(f_3=g_3(W)+ZQ(W)\) with \(Q\notin C\), a nonempty open condition in a seven-dimensional cubic fiber instead of ten. This locus is irreducible over the irreducible rank-two top base; lower coefficients are as before. Quotienting the same generator fibers gives its dimension \(16-3=13\).

Finally for \(t\le4\) the generic quadratic \(\ell^2\circ f_4\) has rank \(t\). To witness it on the graded stratum, use \(q\) divided fourth powers whose divided squares are independent, starting with the coordinate directions and choosing further pairwise sums. Give the first \(t\) terms coefficient one and the others generic nonzero weights close algebraically to zero. The middle catalecticant has rank \(q\) by independence and nonzero weights, while the quadratic contracted at the all-coordinate linear form has nonzero determinant already at zero weights for the additional terms. Irreducibility gives the generic assertion. In particular \(\ell\circ f_4\) is a concise cubic in \(W\). The first-power rank of the local algebra is the apolar length of \(\ell\circ F\), equal to
\[
        2+2t+\operatorname{rk}\big((\ell\circ f_3)|_{E\times E}\big)
\]
where the displayed restriction denotes the quadratic coefficient pairing on \(E\). This follows by counting the generator, its \(t\) independent quadratic derivative tops, its \(t\) linear directions in \(W\) from second derivatives, constants, and the remaining extra linear directions from the indicated quadratic. The extra quadratic has \(K\) in its radical by (3), and has generic rank \(h\) by the independent new cubes. Nonlinear terms in the multiplier would add only binary-on-\(W\) terms to that quadratic, so the stated generic linear ranks also agree with the intrinsic generic ranks here. The other ranks are \(2+t,2,1\) by the top contractions. Since the only variable decomposition rectangle is \(N(2,2)=q\), increasing \(q\) strictly lowers the first rank while leaving the others unchanged. This establishes exactly the announced reverse dominance range.
