# Strong Lefschetz for septic inverse systems on reduced cubic complete intersections

Proof-checked, 17 December 2026. Priority remains provisional. Not all ternary septics or all codimension-three complete intersections.

**Theorem.** Let \(K\) have characteristic zero. Let \(Z\subset\mathbb P^2(\overline K)\) be the reduced intersection of two plane cubics without common component, with its nine points represented by distinct projective linear forms \(L_1,\ldots,L_9\). For every choice of nonzero coefficients \(c_i\in\overline K\), the inverse system
\[
F=\sum_{i=1}^9 c_i L_i^7
\]
has the strong Lefschetz property. If \(F\) is defined over \(K\) the property also holds over \(K\). In particular this includes every ternary Artinian complete intersection of degrees \((3,3,4)\) in which the first two cubics cut out a reduced base scheme. No no-three-collinear hypothesis; the Hesse configuration is allowed. No assertion in this draft about vanishing weights or nonreduced base schemes.

## 1. Exact evaluation ranks and Cayley–Bacharach weights

Extend to an algebraic closure. Write \(V\) for the vector space of differential linear forms and \(S=\operatorname{Sym}V\). Each \(L_i\in V^*\) is a chosen point representative, and \(L_i(a)\) evaluates at a parameter \(a\in V\). The evaluation \(S_3\to K^9\) has rank eight and one relation \(w=(w_1,\ldots,w_9)\) with every \(w_i\ne0\):
\[
 \sum_i w_i L_i^3=0\quad\text{in }\operatorname{Sym}^3 V^*. \tag{1}
\]
Rank follows from the complete-intersection Hilbert function. For the nonzero coefficients, use the usual Cayley–Bacharach theorem for a reduced plane \((3,3)\) complete intersection in degree \(3+3-3=3\). Here is an equivalent short algebra proof. Choose a homogenizing linear form nonzero on all nine points and scale representatives to its affine chart. The coordinate algebra \(B=K^9\) with total-degree filtration has dimensions \(1,3,6,8,9\) through filtered degree four. Its associated graded is the homogeneous binary complete intersection of the two leading cubic forms: they have no common projective root since the chosen line at infinity avoids \(Z\), and the resulting graded surjection from the binary complete intersection is an isomorphism by length nine. A nonzero functional annihilating filtered degree three has perfect multiplicative pairing on \(B\): the leading symbol of any nonzero element pairs nontrivially into the degree-four socle of the associated graded Artinian complete intersection. A zero coefficient on a coordinate idempotent would contradict perfectness. Rescaling the representatives back preserves nonzero weights. In particular **every** set of eight or fewer point evaluations in degree three is linearly independent. Evaluations in degrees \(4\) and higher are onto for the full nine points, by Hilbert function or by multiplying with powers of a linear form nonzero on them.

Any line in the point plane meets \(Z\) in at most three points: at least one cubic of the pencil does not contain that line, and one can restrict it to the line. A line through exactly three points is a component of some pencil cubic \(\ell q\) because the two restricted cubics are proportional (possibly one restriction is zero). Its residual conic \(q\) contains exactly the other six points of \(Z\) and avoids the three on the line: if \(q\) also vanished there, \(\ell q\) would have zero linear part, impossible at a reduced local intersection with an independent pencil cubic. The conic is reduced for the same reason. If irreducible, another distinct conic cannot pass through all six by Bézout. If reducible, its two lines each contain three of the residual points, distinct and not their intersection, by transversality with the other cubic. A conic through all six must then contain both lines. Thus the quadratic evaluations at the six residual points have rank five. For a line \(\ell\) through exactly two points, the quadratic evaluation rank on the other seven is six: otherwise \(\ell\) times a nonzero vanishing quadratic is a pencil cubic divisible by \(\ell\), and restriction of an independent pencil cubic to \(\ell\) supplies three distinct points in the reduced intersection, a contradiction.

For every line \(\ell\) through two or three points, write \(a_\ell\in V\setminus\{0\}\) for an equation of that point-plane line, so the points on it are exactly the ones with \(L_i(a_\ell)=0\). Write \(U=U_\ell\) for the complementary active set. In each case the degree-two evaluation columns \(v_i\in S_2^*\) on \(U\) have rank \(|U|-1\). Contract (1) by \(a_\ell\), absorbing the common factor 3, to see that their unique relation is
\[
 r_i=w_i L_i(a_\ell)\quad(i\in U), \tag{2}
\]
and all these relation coordinates are nonzero.

## 2. The 3-jet implication at every ordinary or triple secant

Up to a fixed common nonzero scalar, the second Hessian matrix \(H_2(F)(a)\) in a basis of \(S_2\) is
\[
 M(a)=\sum_{i=1}^9 c_i L_i(a)^3 v_i v_i^{\mathsf T}. \tag{3}
\]
For a fixed line as above put \(r=|U|-1\) and let \(D_U(a)\) be the determinant of the active Gram matrix in coordinates on its fixed column span of dimension \(r\). Thus \(D_U\) denotes the \(6\times6\) determinant for an ordinary pair line and the \(5\times5\) determinant on the residual span for a triple line. Cauchy–Binet gives
\[
 D_U(a)= C_U\!\left(\prod_{i\in U}c_i L_i(a)^3\right)
     R_U(a),\qquad
 R_U(a)=\sum_{i\in U}\frac{r_i^2}{c_i L_i(a)^3},\qquad C_U\ne0. \tag{4}
\]
Indeed the signed maximal minors of the \(r\times(r+1)\) active column matrix give a nonzero relation, hence are a fixed nonzero multiple of (2), and the coefficients of the Gram determinant are their squares.

Assume for contradiction \(\det M\equiv0\). Work in the formal Taylor ring in three parameter increments \(h\) about the actual nonzero vector \(a_\ell\) (not merely in two local chart directions). Each inactive contribution has coefficient \(c_i L_i(h)^3\) and vanishes to order three.

- If \(\ell\) is an **ordinary pair line**, the term with no inactive columns is \(D_U\). Every other term has order at least three. Hence \(D_U\) and equivalently \(R_U\), since the product factor in (4) is a unit, have order at least three.
- If \(\ell\) is a **triple line**, choose the last row coordinate to evaluate the residual conic \(q\), giving a block-diagonal active Gram \(A_U\oplus0\) with \(\det A_U=D_U\). The part of \(\det M\) containing exactly one inactive coefficient is
\[
 D_U(a)\sum_{i\notin U}c_i q(L_i)^2 L_i(h)^3. \tag{5}
\]
This follows from the rank-one cofactor formula: the only potentially nonzero cofactor of \(A_U\oplus0\) is its last diagonal cofactor. The factor cubic in (5) is nonzero: \(q\) avoids all three inactive points and the cubes of three distinct projective binary linear forms are independent (choose an affine slope chart and use a Vandermonde minor). Terms using two or more inactive coefficients have order at least six, and the no-inactive term is zero. Thus the nonzero homogeneous cubic factor in (5) forces \(D_U\), hence \(R_U\), to have order at least three here as well.

Differentiate \(R_U\) twice at \(a_\ell\) in any two parameter directions \(v,w\in V\). The order-three vanishing gives
\[
 0=12\sum_{i\in U}\frac{r_i^2}{c_i L_i(a_\ell)^5}\,L_i(v)L_i(w). \tag{6}
\]
Products of two directions span \(S_2\), so the displayed coefficient vector is a relation among the active quadratic columns. The factor 12 is nonzero in characteristic zero. By uniqueness (2), there is a scalar \(\kappa_\ell\ne0\) such that
\[
 \frac{c_i L_i(a_\ell)^4}{w_i}=\kappa_\ell\qquad(i\in U_\ell). \tag{7}
\]
Here every denominator is nonzero, and there are no exceptional active coefficients by hypothesis.

## 3. Four rays give a contradiction

Fix any point \(p\in Z\). There are at least four distinct lines through \(p\) and another point of \(Z\), because each line contains at most two of the other eight. These are all ordinary or triple secants, covered by (7). Choose four of them and one other point of \(Z\) on each. The ratio of equations of two secants through \(p\) is constant on each of the other rays and can be read in the pencil \(\mathbb P^1\) of directions at \(p\). By comparing (7) for any two secants on the two other chosen points, the fourth powers of the two evaluated ratios must agree. Equivalently each of the resulting ordered cross-ratios has fourth power one.

Explicitly take coordinates \(U,V\) on the two-dimensional quotient through the ray pencil and put the four ray directions at \([0:1],[1:0],[1:1],[z:1]\), with \(z\ne0,1\). Compare the first two lines, of equations \(U=0,V=0\), at points on the third and fourth rays: (7) implies \(z^4=1\). Compare the third and second lines, of equations \(U-V=0,V=0\), at points on the first and fourth rays: it implies \((1-z)^4=1\). This is impossible over characteristic zero: \(z\ne1\) with \(z^4=1\) has \(z=-1\) or \(z^2=-1\), yielding \((1-z)^4=16\) or \(-4\), respectively. Therefore \(\det H_2(F)\not\equiv0\).

## 4. Completion of SLP and complete-intersection interpretation

Because degree-four and higher evaluations are onto, the catalecticants in degrees \(1,2,3\) have ranks \(3,6,8\) (their low-degree evaluation ranks), and \(F\ne0\). The ordinary Hessian is not identically singular by the classical Gordan–Noether theorem for three variables: its vanishing would make \(F\) a cone, contradicting degree-one rank three. On the degree-three evaluation image, \(H_3(F)(a)\) is the form \(\operatorname{diag}(c_i L_i(a))\) restricted to the eight-dimensional hyperplane of (1). Choose \(a\) where exactly one of the \(L_i\) vanishes. Projection of that hyperplane onto the other eight coordinates is an isomorphism (\(w_i\ne0\) in the omitted coordinate), and the diagonal restricted to those coordinates is nondegenerate. Thus \(H_3\) is not identically singular. The degree-zero determinant is \(F\) itself. [Maeno–Watanabe's higher-Hessian criterion](https://doi.org/10.1215/ijm/1266934795) gives SLP, using a common parameter outside the finitely many vanishing loci. Nonvanishing of determinants descends to the field of definition of \(F\), and an infinite characteristic-zero field has a point in this nonempty principal open subset of its affine parameter space.

More explicitly, any ternary AG complete intersection \((g,h,\rho)\) of degrees \((3,3,4)\) with \(Z=V(g,h)\) reduced is in this theorem. Since \(F\) is apolar to the homogeneous ideal of \(Z\), degree-seven evaluation duality expresses \(F\) as a sum supported on \(Z\). The quartic \(\rho\) has no common zero with \(g,h\), so each \(\rho(L_i)\ne0\). The cubic functional given by \(c_i\rho(L_i)\) annihilates all degree-three evaluations and hence is a scalar multiple of \(w\) by (1); it cannot be zero since \(F\ne0\). Thus each \(c_i\ne0\). Conversely, for any representation in the theorem choose a quartic \(\rho\) with evaluations \(w_i/c_i\), using degree-four surjectivity. Then \(\rho\) annihilates \(F\) and avoids \(Z\), so \((g,h,\rho)\) is an Artinian complete intersection of socle degree seven contained in the apolar ideal. These ideals agree: the induced nonzero map from that Artinian complete intersection to \(A_F\) is nonzero on the socle degree seven (equivalently both top dimensions equal one); any nonzero ideal of an Artinian local Gorenstein algebra meets its one-dimensional socle. This identifies the exact case of \((3,3,4)\) complete intersections in the theorem.

Prior distinction: [Abdallah–Altafi–Iarrobino–Seceleanu–Yaméogo](https://arxiv.org/abs/2203.01258) handle Sperner number at most six; this class has Sperner eight. [Martins–Miró-Roig, Theorem 5.4](https://doi.org/10.1007/s13163-026-00596-2) use general linear forms, whereas these nine reduced points obey two fixed cubic constraints and the assertion is all signed/nonzero coefficients on every such scheme. The [all-degree companion](lefschetz-reduced-cubic-ci-all-degrees.md) removes the nonzero-coefficient restriction and handles other socle degrees.