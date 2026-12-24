# Projective multiplication groups of loops have no field-automorphism part

Research candidate, 19 Dec 2026. **Let \(n\ge3\), \(q\) be a prime power, and \(Q\) be a loop on the points of \(\operatorname{PG}(n-1,q)\). If \(\operatorname{Mlt}(Q)\le\operatorname{P\Gamma L}(n,q)\) in this action, then \(\operatorname{Mlt}(Q)\le\operatorname{PGL}(n,q)\).** No lower inclusion, simplicity, or two-transitivity assumption is necessary. More generally, for a Latin square whose rows and columns are projective semilinear permutations, all rows have one and the same field-automorphism part, and all columns have one and the same part; the two constants may differ prior to normalization.

The analogous higher-rank finite setup occurs in [Drápal's BCC18.7 (2001), journal Problem 398](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=50), which asks existence of a normalized Latin square with multiplication group between PSL and PΓL. Its **existence question is prior**: [Nagy (2009), Theorem 3.1](https://doi.org/10.1016/j.ejc.2009.05.001) gives examples for \(q^n>8\); [Hiss–Lübeck §4.1.2](https://www.math.rwth-aachen.de/homes/Gerhard.Hiss/Preprints/quasigroup.pdf#page=6) records the negative \((3,2)\) exception, and [Vesanen (2013)](https://doi.org/10.1016/j.ejc.2013.02.003) settles equality with PSL. Nor is the projective-line case new; see [Drápal (2002)](https://doi.org/10.1006/jabr.2001.9120). The additional conclusion here is that the entire semilinear upper allowance produces **no** additional loop in ranks \(n\ge3\), and the accompanying exact description of multiplication groups in that larger class.

Write \(F=\mathbb F_q\), and \(f(x,y)\) for the Latin-square map on \(\mathbb P(F^n)\). Let \(\beta_x\) be the field automorphism of the row \(f(x,-)\) and \(\alpha_y\) that of the column \(f(-,y)\). The automorphism is uniquely determined by the projective collineation, even by its restriction to a line: a projective-semilinear map of a line is affine Frobenius after normalizing the images of \(0,1,\infty\).

## 1. Independent rectangles for \(n\ge4\)

A relative map of two rows, \(A=f(x_2,-)\circ f(x_1,-)^{-1}\), fixes no projective point because every column is injective. For any nonzero vector \(u\), put \(W=\langle u,Au\rangle\), using a semilinear representative of \(A\). There exists \(v\) with \(u,Au,v,Av\) independent. Otherwise every \(v\notin W\) would satisfy \(Av\in W+Fv\). For any \(w\in W\), subtracting this for \(v\) and \(v+w\) shows \(Aw\in W+Fv\). Two independent quotient directions force \(AW=W\). The induced semilinear map on \(F^n/W\) would fix every point. In dimension at least two such a map is a linear scalar: compare two independent vectors and their sum, then \(t\) times one plus the other for every \(t\in F\) to eliminate the field automorphism. Thus \(A\) is linear, and \(A-\lambda I\) has image in \(W\) for some \(\lambda\ne0\). Its nonzero kernel contradicts fixed-point-freeness.

Choose \(y_1,y_2\) by pulling back the projective points of \(u,v\) through the first row. The four corner representatives \(U_1,U_2,V_1,V_2\) for \(f(x_i,y_1),f(x_i,y_2)\) are independent. Parameterize the source lines through the \(x\)- and \(y\)-pairs by \(t\) and \(s\) with their endpoints \(0,\infty\). On the four boundary lines the image points have representatives
\[
 U_1+c_1t^{\alpha_{y_1}}U_2,\quad V_1+c_2t^{\alpha_{y_2}}V_2,\qquad
 U_1+d_1s^{\beta_{x_1}}V_1,\quad U_2+d_2s^{\beta_{x_2}}V_2 ,
\]
where the four scalars are nonzero. For \(s,t\in F^\times\), the common interior point lies on both opposite-parameter join lines, and all four coefficients are nonzero. Comparing the \(V_2\) coefficient after setting the \(U_1\) coefficient to one gives
\[
 d_1s^{\beta_{x_1}}c_2t^{\alpha_{y_2}}
 =c_1t^{\alpha_{y_1}}d_2s^{\beta_{x_2}}.
\]
At \(s=t=1\) the constants cancel. Set \(t=1\) and vary \(s\) to get \(\beta_{x_1}=\beta_{x_2}\). The row pair was arbitrary. Transpose for columns.

## 2. Rank three: the dual oval

A fixed-point-free semilinear projective map cannot preserve a projective line in the plane. If it did, in the affine chart off that line it would be \(w\mapsto B(w)+b\) for an additive semilinear map \(B\) on the two-dimensional vector space of affine directions (divide the representative by its nonzero quotient coefficient). If \(I-B\) had a nontrivial kernel there would be a fixed direction on the fixed line at infinity. Otherwise \(I-B\) is bijective by finiteness, so there is a fixed affine point. Both are impossible.

Select any source \(x\)-line and any source \(y\)-line. Let \(L_x\) be the image of the \(y\)-line under row \(x\), and \(M_y\) the image of the \(x\)-line under column \(y\). Each family has \(q+1\) distinct lines by the preceding observation applied to the relative map of any pair. Given distinct \(L_x,L_{x'}\), their intersection is attained in the two rows at distinct indices \(y,y'\) by column injectivity. Then \(M_y=L_{x'}\), as both contain the intersection and the distinct point \(f(x',y)\); similarly \(M_{y'}=L_x\). Therefore the two line families coincide. No three of the common lines concur: on one of them the corresponding two other columns would otherwise have the same entry in that row. Their duals are an oval, a set of \(q+1\) points no three collinear.

Identify each column index with its dual oval point \(C\). For a row with dual \(A\), the row map composed with duality is a semilinear parametrization of the pencil at \(A\) with field part \(\beta_x\): for \(C\ne A\) the pencil line is \(AC\); for \(C=A\) it is the tangent, since all other pencil lines are secants and the row is a bijection. Thus for any two rows the two pencil coordinates for a common \(C\) are related by a projective semilinear map with field part \(\sigma=\beta_{x'}\beta_x^{-1}\).

Write \(q=p^h\), \(\sigma(t)=t^s\), \(s=p^j\), \(0\le j<h\). Choose dual coordinates \(A=(1,0,0)\), \(B=(0,1,0)\), their tangent intersection \((0,0,1)\). These form a coordinate triangle since the distinct tangents meet off \(AB\). The \(A\)-pencil coordinate is \(y/z\) and the \(B\)-pencil coordinate \(x/z\). The paired map switches \(0,\infty\), because the tangent at one point pairs with the secant \(AB\) at the other. Hence for all other oval points \(x/z=c(y/z)^{-s}\) with \(c\ne0\). The remaining points have \(y/z\in F^\times\), all once. Scale \(x\) by \(c^{-1}\) and use \(t=z/y\). Including \(B\), the affine points become
\[
 (t^{s+1},1,t),\quad t\in F,
\]
with \(A\) the extra point at infinity. If \(j>0\), then \(q>2\) and \(s<q-1\). Since there are no three collinear, the \(q-1\) slopes from the point \(t=1\) to the other affine points are distinct:
\[
 g(t)=\frac{t^{s+1}-1}{t-1}=\sum_{\ell=0}^s t^\ell,\qquad t\ne1.
\]
Summing the polynomial over all \(F\) gives zero, so the one missing slope in \(F\) must equal \(g(1)=s+1=1\) in \(F\). But \(g(0)=1\) is present. Thus \(j=0\). Any two rows lie on a source line, and the same holds after transposition. This proves the claimed constancy for all \(n\ge3\). A loop has identity row and identity column, so the constants are both trivial.

## 3. Exact group list, with linear ingredients identified

Up to conjugacy in \(\operatorname{PGL}(n,q)\), the possible multiplication groups of loops in the theorem are exactly
\[
 \operatorname{GL}(n/d,q^d)/\mathbb F_q^\times
 \ \subseteq\ \operatorname{PGL}(n,q),\qquad d\mid n ,
\tag{1}
\]
where \(n/d=1\), or \(n/d\ge3\) and \((n/d,q^d)\ne(3,2)\). The extension-field group acts on the original \(\mathbb F_q\)-points, not on the smaller set of extension-field projective points. In particular any group in the original PSL-to-PΓL interval that occurs is **exactly PGL**; existence in that interval remains the credited Nagy–Vesanen result.

For the known projective-linear lift ([Nagy, thesis Theorem 9.4(b), proof](https://real-d.mtak.hu/722/7/NagyGaborPeter_doktori_mu.pdf#page=96), using [Vesanen 1995, Lemma A](https://doi.org/10.1017/S0305004100073278)), the exact general statement is quotient by **a central copy** of \(F^\times\), not necessarily the entire center. Here is a short verification. Fix a representative \(e\) of the neutral point and take the unique linear representative \(L_v\) of row \([v]\) with \(L_v e=v\); \(L_0=0\), and \(L_{\lambda v}=\lambda L_v\). For independent \(v,v'\), the linearity projectively of each column gives
\[
 L_{v+v'}w\in\langle L_v w,L_{v'}w\rangle \quad\text{for all }w,
\]
where the two spanning vectors are independent for \(w\ne0\) by the Latin property. The \(q^2\) coefficient kernels \(\ker(L_{v+v'}-aL_v-bL_{v'})\), \(a,b\in F\), cover \(F^n\) and are pairwise disjoint off zero. If all have dimension at most \(n-2\), their total nonzero size is at most \(q^2(q^{n-2}-1)<q^n-1\). If the largest has dimension \(n-1\), the rest have dimension at most one by trivial intersections, giving at most \(q^{n-1}-1+(q^2-1)(q-1)<q^n-1\) for \(n\ge3\). Therefore one coefficient pair holds identically, and evaluating at \(e\) makes it \((1,1)\). The dependent pairs are handled by homogeneity. Consequently \(v*w=L_vw\) is bilinear, has identity \(e\), and multiplication by any nonzero element on either side is invertible. This is a finite semifield \(S\) with \(F e\) central, and the given loop is the quotient of \(S^\times\) by \(F^\times e\).

Let the actual center be \(E=\mathbb F_{q^d}\), so \(d\mid n\), and put \(m=n/d\). For \(m\ge3\), [Nagy, Proposition 2.2, or thesis Proposition 9.2](https://real-d.mtak.hu/722/7/NagyGaborPeter_doktori_mu.pdf#page=94) gives \(\operatorname{SL}(m,E)\le\operatorname{Mlt}(S^\times)\le\operatorname{GL}(m,E)\). The determinant image is the entire \(E^\times\): for a prescribed \(a\in E^\times\), the homogeneous equation \(\det(L_v)-a t^m=0\) of degree \(m\) in \(m+1\) coordinates has a nonzero solution by Chevalley–Warning. Since the determinant vanishes only at \(v=0\), this solution has \(t\ne0\) and \(\det(L_{v/t})=a\). Thus the group is GL. For \(m=1\), the semifield is a field and the same GL conclusion is immediate. The case \(m=2\) is impossible over the actual center: a basis \(1,u\) would make this the associative algebra with relation \(u^2=a+bu\), hence a field. Order eight has no proper semifield, as noted in the cited thesis. All other \(m\ge3\) occur with their prescribed center by Nagy's Proposition 9.3. Quotienting the GL actions on nonzero vectors by the central \(F^\times\) gives (1); different choices of an extension-field basis are conjugate over \(F\). For \(d>1\), the partition of \(F\)-lines into \(E\)-lines is nontrivial when \(m>1\), and the \(m=1\) group is a cyclic Singer group. Neither can contain the natural 2-transitive PSL.

**Priority scope.** Nagy's printed linear lift mentions the entire center, but its proof explicitly invokes the PSL inclusion for this last identification; in the general linear-only statement it is the central subgroup \(F^\times\) that is canonically quotiented out. A field and its Singer action already illustrate the distinction. The linear lift, existence, and PSL-equality result are not claimed as new. The determinant argument is included to derive the group list explicitly; priority for that step separately from Vesanen's 2013 PSL result is not asserted. The new step emphasized here is the removal of the field-automorphism part with no lower bound, including the projective-plane case. Targeted searches under the explicit semilinear hypothesis did not locate this higher-rank statement. There is no claim of classifying the individual semifields or their loop isomorphism types.