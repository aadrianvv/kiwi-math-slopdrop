# Quintic symmetric strata are irreducible in embedding dimension at most three

Work over an algebraically closed field of characteristic zero. In the fixed-support variety of embedded local Artinian Gorenstein quotients, **every nonempty symmetric-decomposition stratum of socle degree five and embedding dimension at most three is irreducible**. Thus six is the least socle degree admitting a reducible *single symmetric stratum* in embedding dimension three: degree four is covered by the [quartic closure theorem](iarrobino-macias-quartic-symmetric-stratum-closures-components.md), whereas [Iarrobino–Macias Marques, Example 2.27](https://arxiv.org/pdf/2112.14664#page=19) gives such a stratum in degree six.

We also describe the exact realizable quintic profiles in this embedding range and show that two different strata of the same Hilbert function have strictly reverse generic linear Jordan dominance. This answers the irreducibility clause of (ii), but not its full closure description, and the Jordan comparison in (v), in the socle-five, embedding-at-most-three scope of [their Question 3.24(ii),(v)](https://arxiv.org/pdf/2112.14664#page=41), and rules out the weaker concordance/equality in their Question 3.4 in this low-socle range. The distinction between distinct strata of one \(\mathrm{Gor}(H)\) and reducibility of one stratum is essential: the former phenomenon already occurs for a quintic Hilbert function in [Iarrobino (1994), Theorem 4.3, as cited in Iarrobino–Macias Marques, p. 50 n. 23](https://arxiv.org/pdf/1812.03586#page=50). Their §3.3 also credits Masuti's partial socle-five decomposition feasibility work; the statement here is not a classification in unrestricted embedding dimension.

For the lower degrees in that statement, a cubic generator has fixed top essential dimension, arbitrary lower terms, and only the open nonsingularity of its residual quadratic pairing on the annihilator of the essential space. These form an open bundle over the irreducible locus of concise cubics in the varying essential space. Degree two is the open locus of nondegenerate quadratics with arbitrary lower terms, and degree one is immediate.

## 1. Successive rank conditions on the dual generator

Let \(r\le3\), write \(F=f_5+f_4+f_3+f_{\le2}\) in divided powers on the degree-one dual space \(V\), and write its symmetric rows as
\[
  (1,t,q,q,t,1),\qquad (0,a,b,a,0),\qquad
  (0,c,c,0),\qquad (0,d,0),\qquad r=t+a+c+d.
\tag{1}
\]
Here \(W\subset V\) is the essential space of \(f_5\), of dimension \(t\), and \(q\) is the rank of its degree-two contraction. Put \(E=W^\perp\subset V^*\), write \(C_3,C_2\) for the spaces of its quadratic and cubic derivatives, respectively, and put \(K_2=\operatorname{Ann}(f_5)_2\), so \(C_2=K_2^\perp\) by transposition.

The integer \(a\) is the rank of \(E\to\mathrm{DP}^3V/C_3\) by contraction of \(f_4\); indeed the additional linear directions in the order-\(\ge3\) derivative span modulo \(W\) arise from the kernel of the cubic catalecticant of \(f_5\) acting on \(f_4\), which is the transpose map. This gives \(H_3=q+a\). Fix the kernel \(K\subset E\), of dimension \(r-t-a\), and a splitting with \(K^\perp=W\oplus U\), \(\dim U=a\). Exactly as for the quartic cubic condition, the allowed fourth-degree terms are
\[
    f_4=g_4(W,U)+\sum_j Z_j G_j(W),\qquad G_j\in C_3.
\]
We may remove the \(Z_jG_j\) terms by an ambient triangular coordinate change \(z_j\mapsto z_j-P_j(x)\) with \(P_j\circ f_5=G_j\) in the \(W\)-variables, using the induced dual action with the appropriate sign. In fact only monomials with one \(z_j\) and three \(W\)-variables contribute the changed degree-four dual coefficients from \(f_5\). Representatives \(P_j\) may be chosen by local linear splittings of the constant-rank catalecticant. This gives algebraic local parametrizations: the removed \(G_j\)'s were freely varying bundle coordinates, and the transformed lower terms are still free variables before imposing their rank conditions. The coordinate changes preserve Hilbert function and decomposition. In these coordinates \(f_4=g_4\) has no \(K\)-variables, and the actual kernel is \(K\) exactly on the open rank-\(a\) condition for \(g_4\).

The middle rank \(b\) is
\[
            \operatorname{rk}\big((P,P')\mapsto PP'\circ g_4
                                      \text{ on } K_2\times K_2\big).
\tag{2}
\]
Indeed the rectangle \(N(2,2)\) has blocks of degrees \((2,2)\) from \(g_4\), \((2,3),(3,2)\) from \(f_5\), and zero otherwise. The off-diagonal rank \(q\) contributes \(2q\), and the remainder is precisely (2), agreeing with (1). In particular
\[
          B_2=C_2+K_2\circ g_4\subset\mathrm{DP}^2(W\oplus U),
       \qquad \dim B_2=q+b .
\]
Then \(c=\operatorname{rk}(K\to\mathrm{DP}^2 V/B_2,\ v\mapsto v\circ f_3\bmod B_2)\). To check this, the pure linear span of the order-\(\ge3\) derivatives is \(K^\perp\), by the transpose description of \(a\). To contribute a linear direction modulo that span from order-\(\ge2\) derivatives, use \(P_2+P_3\), with \(P_2\in K_2\) and \(P_2\circ g_4+P_3\circ f_5=0\). The allowable \(P_2\)'s are exactly \(B_2^\perp\): being in \(K_2\) and sending \(g_4\) into \(C_2\) is equivalent by symmetry to pairing trivially with \(C_2+K_2\circ g_4\). Pairing the linear output with \(v\in K\) gives \(vP_2\circ f_3\), since \(v\circ g_4=0\). This is the claimed transpose, of rank \(c\); the quadratic span at order \(\ge2\), after removing cubic tops, is \(B_2\). Thus \(H_2=q+b+c\).

Choose the exact kernel \(K_0\subset K\) for the last map, of dimension \(d\). Before the open exact-rank condition, the cubic equation \(K_0\circ f_3\subset B_2\) again gives a vector bundle: \(f_3\) is arbitrary on \(K_0^\perp\), plus terms linear in each removed variable with coefficients in \(B_2\). The exact-rank open is nonempty over every flag (take independent new cubes on a complement of \(K^\perp\) in \(K_0^\perp\)). The remaining condition for full embedding dimension is nonsingularity of a corrected quadratic pairing on \(K_0\). Specifically choose \(P_{2,v}\in K_2,P_{3,v}\) with \(P_{2,v}\circ g_4+P_{3,v}\circ f_5=v\circ f_3\) for \(v\in K_0\). Pairing the linear term of \((v-P_{2,v}-P_{3,v})\circ F\) with \(v'\in K_0\) gives
\[
             vv'\circ f_2-P_{2,v}P_{2,v'}\circ g_4 .
\]
Here \(P_{2,v}\circ f_5=0\) and \(v'\circ g_4=0\) remove the other terms, and the linear span already supplied at order at least two is \(K_0^\perp\). This symmetric Schur correction is independent of the lifts by the same annihilator calculation. Varying \(f_2\) realizes any pairing on \(K_0\), so the nonsingularity condition is open nonempty. The terms of degrees zero and one do not affect these tests.

## 2. Every eligible quartic prefix locus is irreducible

The homogeneous top loci are irreducible. For \(t=3\) this is [Diesel, §§2.7–2.8](https://msp.org/pjm/1996/172-2/pjm-v172-n2-p05-p.pdf); \(q\ge3\) follows from Macaulay with \(H_3=q,H_4=t\) and top Hilbert symmetry. For \(t=1\) it is immediate. For \(t=2\), \(q\) is two or three; the full rank locus is open, and in rank two one chooses the unique apolar quadratic up to scale, then the open rank-two subset in its two-dimensional degree-five contraction kernel. That constant dimension follows from surjectivity of quadratic contraction, dual to injective polynomial multiplication.

It remains to show that the allowed \(g_4\)'s, including (2), have an irreducible total space over the top and the flag \(K\). The flag is a Grassmannian bundle; use local coordinate splittings, and first impose (2), then the open exact-\(a\) condition.

* **\(t=3\).** Here \(a=0\). The map \(g_4\mapsto\) the symmetric form on \(K_2\) is onto because \(\operatorname{Sym}^2 K_2\to S_4\) is injective. For \(\dim K_2\le2\) this follows from the absence of a polynomial relation in the ratio of independent quadrics. In dimension three a nonzero quadratic relation among the three independent quadrics would be an irreducible plane conic (a factorization would force a linear relation in a domain). After changing the basis, it is \(Q_1Q_3=Q_2^2\). Divide out the common factor. The outer two quadrics are then coprime, hence squares by unique factorization, and the remaining degree forces the original span to be \(\langle u^2,uv,v^2\rangle\) for two independent linear \(u,v\). A quintic annihilated by those operators is \(X^{[5]}A+X^{[4]}(BY+CZ)\) in adapted variables, which is not concise in three variables. This contradiction proves injectivity. Symmetric rank strata are irreducible, and a surjective linear map of bundles preserves that conclusion here.

* **\(t=2,a=0\).** The restriction only uses the binary kernel of dimension \(3-q\le1\), and has arbitrary rank allowed by that dimension. If the dimension is one, its coefficient is a nonzero linear functional (dual to the square of a nonzero quadratic). Thus these are irreducible bundles/open subbundles.

* **\(t=2,a=1,q=3\).** Now \(K_2=zS_1\) has dimension three, and its quadratic products are the independent space \(z^2S_2\). So the map to symmetric forms is onto.

* **\(t=2,a=1,q=2\).** Now \(K_2=zS_1\oplus\langle Q\rangle\) for a nonzero binary quadric \(Q\). In the basis \(xz,yz,z^2,Q\) there is one product relation, expressing \(z^2Q\) as the corresponding combination of \((xz)^2,(xz)(yz),(yz)^2\); the remaining products are independent, by their \(z\)-degree and the domain property. Thus the image of the dual map is a hyperplane of symmetric matrices. To see irreducibility of its rank locus uniformly as \(Q\) varies, express a symmetric matrix of rank at most \(b\) as a sum of \(b\) rank-one symmetric matrices. The single hyperplane equation on their coefficient vectors is the sum of \(b\) copies of the quadratic equation \(u_{z^2}u_Q-Q(u_{xz},u_{yz})=0\). Where some \(u_Q\ne0\) it is an affine bundle after solving linearly for a corresponding \(u_{z^2}\). On the complement all \(u_Q=0\); the residual equation remains nonzero in every fiber because \(Q\ne0\). The complement has fiber dimension at most \(3b-1\), less than \(4b-1\), so by the principal ideal theorem it contains no component of the hypersurface over the irreducible base. Thus the total factorization locus is irreducible; project to matrices and restrict to the open exact rank. The case \(b=0\) is just the kernel of the surjective linear projection to the hyperplane. This argument works in the bundle charts over the varying line \(\langle Q\rangle\).

* **\(t=1\), \(a=0\) or \(1\).** At \(a=0\) the restriction is zero. At \(a=1\) its only active block uses \(xy,y^2\) and is an arbitrary symmetric two-by-two matrix from the three coefficients of \(X^{[2]}Y^{[2]},XY^{[3]},Y^{[4]}\). Exact \(a=1\) just excludes the zero matrix.

* **\(t=1,a=2\).** In the basis \(xy,xz,y^2,yz,z^2\) the product relations are exactly the three polar equations of the cubic scroll, since the distinct products have respectively three, four and five coefficients in \(x\)-degrees two, one and zero. Put coordinates \((A,B,C,D,E)\) on a column vector of length five. For rank one the equations on that vector are
\[
                   AD-BC=AE-BD=CE-D^2=0 ,
\tag{3}
\]
the irreducible scroll cone: away from \(C=D=E=0\) it is the image of \((x,y,z)\mapsto(xy,xz,y^2,yz,z^2)\), and the remaining plane is in that image's closure. For symmetric rank at most \(b\ge2\) use the sum-of-rank-one factorization, writing the first two columns in hyperbolic coordinates \(u v^{\mathsf T}+v u^{\mathsf T}\). The three equations then become linear in \(v\), with coefficient matrix the Jacobian of (3) at \(u\). Its rank is three away from the cone and two at every nonzero cone point. To verify this, if \(CE-D^2\ne0\) the first two gradient rows are independent in their first two coordinates and the third supplies a new row. If \(C\ne0\) and \(D=C\lambda,E=C\lambda^2\), subtract \(\lambda\) times the first row from the second: the last three coordinates are proportional to the third row exactly when \(B=\lambda A\). Swap the binary coordinates for \(E\ne0\). If \(C=D=E=0\) and \((A,B)\ne0\), the first two rows are independent and the third is zero. This proves the rank assertion including the directrix. The open part \(u\) off the cone is an affine bundle, of dimension \(5b-3\) after allowing the other columns. The nonzero cone part has dimension at most \(3+5(b-2)+3=5b-4\), and \(u=0\) has dimension at most \(5b-5\). Neither contains an irreducible component, since three equations in \(5b\) variables give components of dimension at least \(5b-3\). Thus the factorization locus, and its matrix image, are irreducible, as is the exact-rank open when nonempty. Rank zero is trivial.

In every case the remaining part of \(g_4\) is a vector-kernel fiber of the relevant linear restriction map, of fixed dimension. The bundle descriptions are algebraic in the top form on the base charts, so imposing the exact ranks preserves irreducibility when nonempty. The later \(K_0\) flags and cubic/quadratic bundle conditions of §1 then keep the generator locus irreducible. Projecting from inverse generators to ideals is algebraic on the exact Hilbert-function locus, as in the quartic theorem, so every stated quintic stratum is irreducible.

## 3. Numerical profiles and the comparisons at fixed Hilbert function

For completeness the possible \(b\)'s in (1), with \(t+a\le r\le3\), are:
\[
\begin{array}{c|c|c|c}
t&q&a& b\\ \hline
3&3,\ldots,6&0&0,\ldots,6-q\\
2&2,3&0&0,\ldots,3-q\\
2&3&1&0,\ldots,3\\
2&2&1&1,\ldots,4\\
1&1&0&0\\
1&1&1&1,2\\
1&1&2&2,\ldots,5 .
\end{array}
\]
In each case \(0\le c\le r-t-a\) is arbitrary and \(d=r-t-a-c\). For the only extra feasibility details not immediate from the onto restrictions: when \(t=2,q=2,a=1\), rank zero forces \(g_4=g_4(W)+ZG_3(W)\) with \(G_3\) killed by both \(Qx,Qy\). These generate the binary degree-three apolar space since its dimension is two, so \(G_3\in C_3\), contrary to \(a=1\). All ranks one through four occur taking binary top \(X^{[5]}+Y^{[5]}\), \(Q=xy\), and diagonal restriction matrices including the nonzero \(z^2,z^2\) entry; they satisfy the sole hyperplane relation. For \(t=2,q=3,a=1\), any missing rank-zero extra direction is supplied by \(ZG_3\) with \(G_3\notin C_3\), without changing the restriction. For \(t=1,a=2\), rank one on the scroll either comes from one divided fourth power (if some of \(C,D,E\) is nonzero) or from \(X^{[2]}(aY+bZ)^{[2]}\) modulo the restriction kernel (on the directrix). Both use just one new linear direction modulo that kernel, so cannot have \(a=2\). For ranks two through five take independent scroll vectors beginning with the points from \(Y,Z\) and then from \(Y+Z,X+Y,X+Z\). These five are linearly independent; generic nonzero weights on the chosen vectors keep \(a=2\), witnessed at weights zero on all but the first two. Existence for each top \(q\) is witnessed by sums of \(q\) divided fifth powers with independent squares; complementary divided cubes are independent as well, by multiplying test quadrics by a linear form not vanishing at the chosen directions.

At any fixed \(H\) with more than one profile the table gives exactly two, and \(r=3\). Either \(t=1,a=1\) or \(t=2,a=0,q=2\) and the profiles exchange one unit between \(b\) and \(c\), or \(t=2\) and they use \((q,a)=(2,1),(3,0)\), with \(H_2=3\) or \(4\). The only variable order rectangles are \(N(2,2)=2q+b\) and \(N(2,3)=q\), so in the first two cases larger \(b\) is higher, and in the last case \(q=3\) is higher. We verify generic linear power ranks for just these comparisons. For a generic \(\ell\), \(\ell f_5\) is a concise quartic on \(W\) with middle rank \(q\), and \(\ell^2 f_5\) is a concise cubic, with \(\ell^3 f_5\) quadratic of rank \(t\). This follows by the same independent-square power sums with the first \(t\) coordinate weights nonzero and the additional weights generic near zero, using the graded irreducibility. The middle image of \(\ell f_5\) is then all \(C_2\), because contained in it and of equal dimension.

If \(a=0\), the normalized \(g_4\) uses only \(W\), so adds no extra direction in either \(\ell F\) or \(\ell^2 F\). If \(a=1\) in the comparisons at hand, \(b>0\). In the two relevant prefix charts one may choose the active extra fourth power with coefficient nonzero, keeping the exact rank \(b=1\) or \(2\) by the displayed matrix models. Thus generically \(\ell g_4\) still contributes one new direction modulo \(C_2\), and \(\ell^2 g_4\) has nonzero quadratic coefficient on the active extra variable. The remaining \(K\) (dimension at most one in these comparisons) is killed by \(g_4\). The lower quadratic on \(K\) in \(\ell F\) has rank zero if \(c=0\), because \(K\circ f_3\subset B_2\) then forbids terms with two \(K\)-variables. It has generic rank one if \(c=1\), witnessed by an independent added cube. These assertions are unchanged by allowing higher terms in the multiplier, so the normalization of \(f_4\) does not change the generic ranks for linear forms in the original coordinates. In fact for \(w=w_1+w_2+\cdots\), the extra cubic term \(w_2\circ f_5\) in \(w\circ F\) uses only \(W\), and the extra quadratic terms \(w_2\circ g_4+w_3\circ f_5\) are independent of \(K\); in \(w^2\circ F\) the extra quadratic term \(2w_1w_2\circ f_5\) uses only \(W\). Counting the derivative spans for the quartic \(\ell F\) and cubic \(\ell^2 F\) as in the earlier rank calculations gives
\[
                  R_1=2+2t+q+2a+c,\qquad
                  R_2=2+2t+a,\qquad R_3=t+2,\ R_4=2,\ R_5=1 .
\]
In the first two comparisons, larger \(b\) removes a unit from \(R_1\) and all other ranks agree. In the last comparison, \((q,a)=(2,1)\) has \((R_1,R_2)=(10,7)\) and \((3,0)\) has \((9+c,6)\) with \(c=0,1\). This proves strict reverse dominance in every multiple-stratum case of the claimed quintic range.
