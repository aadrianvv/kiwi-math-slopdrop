# All socle degrees on a reduced cubic complete intersection

Companion to the [septic proof](lefschetz-septic-reduced-cubic-ci.md), 17 December 2026. Proof-checked; priority remains provisional. Main complete-intersection consequence: every ternary Artinian complete intersection of degrees \((3,3,\delta)\), for **any \(\delta\ge3\)**, has the strong Lefschetz property if its two chosen cubic generators cut out a reduced base. More intrinsically, the result applies to every inverse system of any degree supported on a reduced plane cubic complete intersection, with coefficients allowed to vanish. It does not assert the general codimension-three SLP or cover nonreduced cubic intersections by degeneration.

Let \(Z\subset\mathbb P^2\) be a reduced \((3,3)\) complete intersection over an algebraically closed field of characteristic zero, let \(L_1,\ldots,L_9\) represent its points, and let
\[
 F=\sum_i c_iL_i^d\ne0
\]
with arbitrary coefficients, including zero. All determinant nonvanishings descend to the field of definition of \(F\) in characteristic zero, as in the septic proof. Use that proof's exact evaluation ranks: there is a unique relation \(w\) on the cubic evaluations with all coordinates nonzero; evaluations in degree \(4\) or above are onto; a pair line leaves seven quadratic evaluations of rank six, while a triple line leaves six of rank five, with unique nonzero-coordinate relation \(r_i=w_iL_i(a_\ell)\) in both cases. A triple line is a component of its pencil cubic \(\ell q\), and its three points avoid the residual conic \(q\).

## 1. Nine active coefficients, second Hessian

For \(d\ge6\), put \(n=d-4\ge2\). In a basis of quadratics the second Hessian is, up to a nonzero scalar, \(M(a)=\sum_i c_iL_i(a)^n v_iv_i^{\mathsf T}\), with \(v_i\) the quadratic evaluation vectors. Assume for contradiction that \(\det M\equiv0\), with every \(c_i\ne0\).

For any ordinary or triple secant \(\ell\), set \(U=Z\setminus\ell\) and use the fixed active span and relation \(r\) as in the septic proof. The Cauchy–Binet expression on that span is
\[
 D_U(a)=C_U\left(\prod_{i\in U}c_iL_i(a)^n\right)
          \sum_{i\in U}\frac{r_i^2}{c_iL_i(a)^n},\qquad C_U\ne0.
\]
The reciprocal sum vanishes to order at least \(n\) at \(a_\ell\). For an ordinary pair this follows by dropping terms involving inactive weights, all of order \(\ge n\). For a triple line, the exactly-one-inactive terms are the product of \(D_U\) and the degree-\(n\) homogeneous increment polynomial
\[
 \sum_{i\in \ell\cap Z} c_i q(L_i)^2 L_i(h)^n.
\]
This polynomial is nonzero: the coefficients are nonzero and the three distinct binary powers of degree \(n\ge2\) are independent by Vandermonde. Terms involving two or more inactive columns have order at least \(2n\), so the active determinant, hence the reciprocal sum, has order at least \(n\). These statements use the full three-parameter Taylor expansion and the same cofactor identity as the septic proof.

- If \(d=6\) (\(n=2\)), the constant term at \(a_\ell\) is
\[
 0=\sum_{i\notin\ell} w_i^2/c_i .
\]
Put \(h_i=w_i^2/c_i\), \(H=\sum_i h_i\). Thus every secant line has total \(h\)-weight \(H\). Fix any support point \(p\). The secants through \(p\) partition the other eight support points by ray, and each ray group weighs \(H-h_p\). With \(g_p\ge4\) such groups, \(H-h_p=g_p(H-h_p)\); hence \(h_p=H\). Summing this for the nine points gives \(H=9H\), and hence every \(h_p=0\), contradiction.
- If \(d=7\) (\(n=3\)), use the second derivative and four-ray fourth-root contradiction in the septic proof.
- If \(d\ge8\) (\(n\ge4\)), differentiate in three arbitrary parameter directions at \(a_\ell\). After dividing by the nonzero common factor \(-n(n+1)(n+2)\), the vanishing means that the coefficients
\[
 \frac{r_i^2}{c_iL_i(a_\ell)^{n+3}}\quad(i\in U)
\]
form a relation on the cubic evaluations \(L_i^3\). Every coefficient is nonzero and \(|U|=6\) or \(7\), whereas the cubic evaluations on any eight or fewer points of the complete intersection are independent by Cayley–Bacharach. Contradiction already at one secant.

Thus the second Hessian is nonzero in every \(d\ge6\).

## 2. At most eight active coefficients

If the active set has at most six points, every Hilbert value is at most six by the catalecticant evaluation factorization. In embedding dimension three apply [Abdallah–Altafi–Iarrobino–Seceleanu–Yaméogo, arXiv:2203.01258](https://arxiv.org/abs/2203.01258); in dimension at most two use the classical binary SLP theorem (e.g. [Harima–Migliore–Nagel–Watanabe](https://doi.org/10.1016/S0021-8693(03)00038-3)). For seven or eight active points it suffices to produce a nonzero second Hessian, and the following argument works for every \(n=d-4\ge2\).

Seven points cannot lie on a conic. For an irreducible conic this follows by intersecting with a pencil cubic that does not contain the conic, and for a reducible one from the upper bound of three points on each line. Thus among seven active points some six quadratic evaluation columns are independent. Choose a parameter annihilating the only other active form but none of the chosen six, by avoiding a finite union of proper subspaces in its parameter hyperplane, and the active \(6\times6\) Gram determinant is nonzero.

For eight active points let \(p\) be the missing point of \(Z\).
- If there is a triple secant \(\ell\) avoiding \(p\), the remaining active set off \(\ell\) is five of the six points on the residual conic \(q\). Its five quadratic columns are independent: the rank-five evaluation on six points has its unique relation everywhere nonzero, so deleting one leaves a basis of the five-dimensional span. Its active determinant is nonzero at \(a_\ell\). The degree-\(n\) contribution to the full determinant is this nonzero scalar times \(\sum_{i\in\ell\cap Z}c_i q(L_i)^2L_i(h)^n\), which is nonzero exactly as above. This includes Hesse configurations whenever this first case applies and does not require an ordinary pair.
- Otherwise every triple secant contains \(p\). Take two active points in distinct rays through \(p\), possible since every line contains at most three points. Their line is an ordinary pair in the full \(Z\), avoiding \(p\). The six points left active after killing this pair have independent quadratic evaluations. To see this, a conic through any six points of \(Z\) forces the complementary three to be collinear. Indeed, if the conic is irreducible, the two cubics restrict to proportional sections of degree six on it because they both vanish at the same six distinct points. If the conic consists of two lines, the six points are partitioned three on each with no point at their node (otherwise the total would be at most five). The node is not any point of \(Z\), since each line already contains three; choose a pencil cubic nonzero at the node. Restrictions on each component are proportional by their three prescribed zeros, and the proportionality factors coincide by evaluating at the node. A double line cannot contain six distinct points of \(Z\). In all cases, a nonzero pencil cubic is divisible by the conic. Its residual line then contains the three complementary points, by the reduced complete-intersection property. Here the complementary three are precisely \(p\) and the chosen pair, which are noncollinear. Thus the six active points form a quadratic basis, and the parameter of the ordinary pair line gives a nonzero determinant.

## 3. Other Hessians and the complete-intersection consequence

For \(d\le5\), all Hilbert values of any ternary inverse system satisfy \(h_i\le\min(\dim S_i,\dim S_{d-i})\le6\), so the same published small-Sperner theorem proves SLP in codimension three, and the binary theorem handles smaller codimension. There is no novelty assertion in those degrees.

For \(d\ge6\) and seven or more active points, degree-one evaluation has rank three (the support is not collinear) and degree \(d-1\) evaluation is onto, making \(F\) concise. Thus the ordinary Hessian is nonzero by classical Gordan–Noether in three variables, and order zero is just \(F\). Order two was proved above. If \(d=6\), the order-three map is multiplication by the **zeroth** power on \(A_3\), hence is the identity; no claim of a nondegenerate Gram on the old eight-dimensional evaluation hyperplane is needed. In fact that evaluation Gram can be degenerate, and the middle pairing is taken on the true apolar quotient.

If \(d\ge7\), order three uses diagonal entries \(c_i L_i(a)^{d-6}\). For seven or eight active points, cubic evaluation onto the active coordinates gives a nondegenerate form whenever the active values \(L_i(a)\) are nonzero. For nine active points the evaluation image is the eight-dimensional hyperplane of the Cayley–Bacharach relation; multiplying across degree \(d-3\ge4\), where evaluation is onto, shows that this is exactly the apolar degree-three space. Kill exactly one \(L_i(a)\); projection of the hyperplane onto the remaining eight coordinates is an isomorphism by \(w_i\ne0\) in the omitted coordinate, and the diagonal on those eight is nondegenerate. For each order \(k\ge4\) up to \(d/2\), evaluations in degrees \(k\) and \(d-k\) are onto the active coordinates, so the degree-\(k\) apolar piece is the full coordinate space and the Hessian form is diagonal nondegenerate for generic \(a\) (also when \(d=2k\)). Only finitely many forms are involved, so [Maeno–Watanabe's criterion](https://doi.org/10.1215/ijm/1266934795) gives a common strong Lefschetz parameter.

Finally take a ternary Artinian complete intersection \((g,h,\rho)\) of degrees \((3,3,\delta)\), \(\delta\ge3\), where \(Z=V(g,h)\) is reduced. Its dual degree is \(d=\delta+3\). Apolarity to the reduced ideal \((g,h)\) gives a representation on \(Z\). In fact the support is full: since \(\rho\) is nonzero at every point of \(Z\), applying \(\rho\) to the inverse system expresses \(0\) as a cubic sum with coefficients \(c_i\rho(L_i)\), and (1) implies those are a nonzero multiple of the all-nonzero Cayley–Bacharach relation. Therefore the main theorem applies. We make no unnecessary converse assertion for \(d=6\): a general fully supported degree-six inverse system on \(Z\) need not arise from an Artinian \((3,3,3)\) complete intersection.

**Priority boundary.** Earlier results include [general complete intersections of fixed multidegree](https://arxiv.org/abs/2504.14999), general-Waring support, Sperner at most six, and [the weak Lefschetz property for height-three complete intersections](https://doi.org/10.1016/S0021-8693(03)00038-3). This is an every-coefficient, every-reduced-cubic-base theorem; no priority is asserted for excluded nonreduced bases or full codimension-three SLP.