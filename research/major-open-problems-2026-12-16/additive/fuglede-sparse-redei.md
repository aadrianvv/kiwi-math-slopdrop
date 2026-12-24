# Classification at the Rédei threshold for sparse multiples of a prime

Use §1 of [the Boolean-moment proof](fuglede-boolean-moments.md). Let \(p=2a+1\) be prime and \(\chi\) the quadratic character, with \(\chi(0)=0\). A **cross** consists of an anchor \(P\) and a half of each of two distinct affine lines through \(P\): on the line \(P+t v\) take the nonzero \(t\) of one prescribed quadratic character, independently on the two lines. Include \(P\) just once. Such a set has \(p\) points; it is an affine copy of the usual Rédei extremizer.

**Theorem.** Suppose \(r\ge1,\ p\ge400r^4\). Let \(U\subset\mathbb F_p^2\) have size \(rp\), not a union of parallel lines, and write \(t\) for its number of special directions (parallel classes whose counts are not all \(r\)). Then
\[
               t\ \ge\ (p+3)/2-\lfloor r/2\rfloor .       \tag{1}
\]
Moreover, if \(t\le(p+3)/2\), the set \(U\) is the disjoint union of \(h\ge1\) crosses with common axis directions and \(r-h\) full lines. With common coordinate vectors on the axes, the ordered pair of character signs of each cross is a fixed pair or its simultaneous negative. Each extra nonspecial direction beyond the \(a\) ordinary good directions of a cross identifies the projected positive and negative anchor multisets. The exact counting rule is given in §4.

The constant 400 is chosen for convenience. For each fixed \(r\), (1) is sharp for infinitely many primes: for \(r\ge2\) it is attained whenever \(m=\lfloor r/2\rfloor\) divides \(a\) in the stated range. In particular for \(r=2,3\) the exact minimum is \((p+1)/2\) for every sufficiently large prime. No assertion of attainment for all congruence classes at larger \(r\) is made.

## 1. A low-degree carrier

It suffices to classify sets with \(t\le a+2\), hence at least \(a\) nonspecial directions. The mixed moments below \(d=a\) vanish in \(\mathbb F_p\): for each \(0\le j<a\) the binary form \(\sum_{x\in U}(u\cdot x)^j\) vanishes on all nonspecial projective normals by the power sums, and has degree less than their number.

Let \(C\) be a polynomial of minimal degree \(s\) through \(U\), over the algebraic closure, and \(C_i\) an irreducible factor of degree \(c\). The points \(U_i\) carried by this factor alone are nonempty. The argument of §1 of the companion uses \(|U|<\lfloor(d+2)^2/4\rfloor\) to obtain \(s\le\lfloor d/2\rfloor\) and
\[
          |U|\ge s(d+2-s).
\]
Here this size hypothesis holds since \(p\ge400r^4\). Moreover \(s\le2r\), since \((2r+1)(a+1-2r)>rp\) and the quadratic is increasing up to \((a+2)/2\).

In fact
\[
                         |U_i|\ \ge\ c(d+2-s).             \tag{2}
\]
Indeed, multiplication by \(C/C_i\) gives a relation with all weights nonzero on \(U_i\) annihilating degree \(d-1-s+c\). With \(q=d+1-s\), every polynomial of degree at most \(q\) through \(U_i\) must be divisible by \(C_i\), by the same coprime complete-intersection interpolation at degree \(q+c-2\). Thus its evaluation ranks at \(q,c-2\) sum to \(c(q+1)\); the weighted nondegenerate pairing bounds this by \(|U_i|\).

There are no components of degree \(c\ge3\). A component not defined over \(\mathbb F_p\) has at most \(c^2\) rational points by intersecting with its Frobenius conjugate. For an absolutely irreducible component defined over \(\mathbb F_p\), the ordinary Hasse–Weil inequality on the projective normalization and the plane arithmetic genus bound give
\[
 \#C_i(\mathbb F_p)\le p+1+(c-1)(c-2)\sqrt p+(c-1)(c-2)/2 .
\]
Indeed the last term allows every singular point separately; smooth rational points lift, and each singular point costs at least one unit of the arithmetic genus. For \(3\le c\le2r\) this upper bound is less than \(1.3p\) under \(p\ge400r^4\), whereas (2) is greater than \(1.4p\). The same conjugation argument excludes nonrational components in degrees one and two. Thus only rational lines and nonsingular projective conics remain.

## 2. A conic cannot carry a positive fraction of the points

Suppose \(Q\) is such a conic component. Then \(b=|Q\cap U|\ge 2(a+2-s)\ge p+3-4r\). In projective dual coordinates write \(R\) for the nondegenerate ternary quadratic form, normalized so that a rational line \(L\) contains \(1+\chi(R(L))\) rational points of \(Q\). This is the binary discriminant of the line section modulo nonzero squares: one may send the conic to the parametrization \([v:w]\mapsto[v^2:vw:w^2]\) and take the discriminant of \(L\) after substitution.

For an affine point \(x\) let
\[
     R_x(u)=R(u_1,u_2,-u\cdot x),\qquad
     M(u)=\sum_{x\in U\setminus Q}\chi(R_x(u))
\]
on the \(p+1\) projective normals \(u\). For any nonspecial normal not pointing along a pencil whose common point at infinity lies on \(Q\), summing by levels gives
\[
       \sum_{x\in U}\chi(R_x(u))
          = r\sum_{z\in\mathbb F_p}\chi(R(u_1,u_2,-z))
          = r(1-|Q\cap L_\infty|),
\]
of absolute value at most \(r\). Here \(|Q(\mathbb F_p)|=p+1\), and the \(p\) affine lines of the pencil partition its affine points. At most two projective normals have been excepted. Each point in \(U\cap Q\) contributes one unless the corresponding line through it is tangent, accounting for at most two lost terms for a fixed direction, since the dual conic contains no line. Consequently
\[
                    \sum_{[u]} M(u)^2
                  \ \ge\ (a-2)(p+1-5r)^2.               \tag{3}
\]

For \(x\notin Q\), \(R_x\) has two distinct projective roots over the algebraic closure: these are precisely the two tangents through \(x\), equivalently the transverse intersection of its dual line with the dual conic. The roots record tangent **directions**, not the tangent lines themselves. For fixed \(x\), at most four \(y\) (including \(x\)) have the same unordered root pair as \(x\): each direction yields at most two tangent lines in its parallel pencil, by intersection with the dual conic over the algebraic closure, and each pair of lines from the two distinct directions has at most one intersection. For all other \(y\), the product \(R_x R_y\) is not a square up to scalar. The ordinary Weil multiplicative character bound for a nonsquare quartic gives
\[
              \left|\sum_{[u]}\chi(R_x(u)R_y(u))\right|
                   \le 3\sqrt p+1,
\]
by taking an affine chart and allowing its point at infinity. This also follows directly from Hasse–Weil on the degree-four double cover in the squarefree case; a shared root leaves a quadratic character sum with one exceptional term. Bounding the at most four exceptional pairs per \(x\) by \(p+1\) each gives
\[
          \sum_{[u]} M(u)^2
             \ \le\ 4rp(p+1)+(rp)^2(3\sqrt p+1).
\]
This is less than \(0.2p^3\) whereas (3) exceeds \(0.4p^3\) for \(p\ge400r^4\). Hence \(C\) is a union of \(s\le2r\) distinct affine lines over \(\mathbb F_p\).

## 3. Restriction to one line and the Boolean square identity

Parametrize one of the lines by \(x=x_0+T v\). Let \(W(T)\) be the product of the other line equations on it, a nonzero polynomial of degree at most \(s-1\). Let \(A(T)\) be the reduced polynomial for \(W(T)1_U(x_0+Tv)\). Multiplication of the moment relations by those other line equations and by any power of an affine parameter extending \(T\) gives
\[
      \sum_{T\in\mathbb F_p}T^j A(T)=0
                   \quad (0\le j\le a-s).
\]
Thus \(\deg A\le p-2-(a-s)=a+s-1\), by reading off the top coefficients with the power sums. It is not zero, by minimality of the line arrangement.

If \(A=W\) the line is full outside its intersections. Otherwise, putting \(B=2A-W\), Booleanity gives
\[
 B^2=W^2+Q(T)(T^p-T),\qquad Q\ne0,\quad\deg Q\le2s-3.
\]
We have \(\deg B\ge a+1\). Differentiate and eliminate \(T^p-T\). Then
\[
               B\mid 2WW'Q-W^2Q'-Q^2 .
\]
The right side has degree at most \(4s-6<a+1\), so is zero. This says \((W^2/Q)'=1\). A rational function of degree less than \(p\) with zero derivative is constant, since the derivative kernel is \(\mathbb F_p(T^p)\). Applying this to \(W^2/Q-T\) gives \(W^2/Q=T-b\) with \(b\in\mathbb F_p\), and \(W(b)=0\). Therefore
\[
                B^2=W^2(T-b)^{p-1},\quad
                A=\tfrac12 W(1+\varepsilon(T-b)^a),
                    \qquad\varepsilon=\pm1.
\]
Outside intersections the line carries precisely one square class relative to the anchor \(x_0+bv\), itself an intersection.

On each line put either the full value 1 or the function \((1+\varepsilon\chi(T-b))/2\), **including** value \(1/2\) at its anchor, and put zero off it. Let \(f\) be their sum. Then \(f=1_U\) off the intersections and both functions, taken modulo \(p\), annihilate all degrees below \(a\), since on each line the polynomial degree of the summand is at most \(a\). To isolate any intersection point from the others, take the product of all line equations not passing through it. Its degree is at most \(s-2<a\), and at any other intersection at least one of its factors vanishes. Hence \(f=1_U\) everywhere modulo \(p\), and also over the rationals since \(0\le2f\le2s<p\). Nonnegativity now forces anchors to occur in pairs, with exactly two half-lines through each such point, and no positive contributions at that point from other lines. Elsewhere there is no overlap of positive contributions. We have the claimed disjoint union of full lines and crosses. Since full lines in a disjoint union are parallel, the nonstripe assumption requires \(h\ge1\) crosses.

## 4. Counting the nonspecial directions

Any normal \(u\) annihilating a supporting line direction is special since that line carries at least \(a+1>r\) points. For all other normals each full line contributes one point per level. A cross at \(P_i\) with axis vectors \(v_i,w_i\) and signs \(\sigma_i,\tau_i\) contributes on level \(z\)
\[
      1+\eta_i(u)\chi(z-u\cdot P_i),\qquad
      \eta_i(u)=\frac{\sigma_i\chi(u\cdot v_i)+\tau_i\chi(u\cdot w_i)}2.
\]
For distinct levels \(c\) the functions \((z-c)^a\) are independent over \(\mathbb F_p\) whenever their number is at most \(a+1\), by the leading coefficients and Vandermonde. Thus \(u\) is nonspecial precisely if the \(\eta_i(u)\)'s sum to zero separately for each projected anchor level. Modular zero is genuine zero since \(h\le r<p\).

Each cross has \(a\) good normals where \(\eta_i=0\) (both axis evaluations nonzero), by taking their ratio. Apart from at most \(\binom h2\) anchor collisions, a nonspecial normal must be good for every cross. Any two crosses therefore have at least \(a-\binom h2\) common good normals. Distinct signed tests
\[
        \chi((u\cdot v_i)(u\cdot w_i))=-\sigma_i\tau_i
\]
cannot have so many. Indeed, if the unordered pair of projective roots differs, multiply the two half-indicator expressions \((1-\sigma_i\tau_i\chi((u\cdot v_i)(u\cdot w_i)))/2\) and sum over projective \(u\); they are upper bounds for the good-set indicators. The two separate quadratic character sums vanish, and the product character sum is at most \(3\sqrt p+1\) in absolute value as in §2. The resulting upper bound \((p+2+3\sqrt p)/4\) is less than \(a-\binom h2\). With the same roots, using common vectors for both crosses, different products of signs give disjoint good sets. This proves the claimed common axes and common sign pair up to simultaneous sign.

Call the two choices of sign pair positive and negative. The \(a\) good normals are nonspecial except where a full line direction is annihilated. On the other normals, omitting all line annihilators as before, the cross coefficients are \(+1,-1\) up to a common sign, hence the positive and negative anchor multisets must project identically. If the two classes do not have the same size, this yields no extra nonspecial normal. Otherwise, fixing a positive anchor, each extra normal must identify its projection with one of \(h/2\) distinct negative anchors, and each fixed pair allows only one projective normal. Thus at most \(a+\lfloor r/2\rfloor\) normals are nonspecial, proving (1).

## 5. Sharpness

At \(r=1\) take one cross. For \(r\ge2\) with \(m=\lfloor r/2\rfloor\mid a\), let \(H\subset\mathbb F_p^\times\) be the subgroup of order \(m\), consisting of squares, and choose a nonsquare \(b\). At every point \((x,1/x)\) with \(x\in H\cup bH\), put the horizontal–vertical cross with signs
\[
                     \varepsilon_x=-\chi(-x),\quad -\varepsilon_x .
\]
If \(r\) is odd add the line \(X=0\). The crosses miss this line by their horizontal signs. They are pairwise disjoint: horizontal at \(x\) and vertical at \(y\ne x\) could meet only if
\[
          \chi(y-x)=-\chi(-x),\qquad
          \chi((y-x)/(xy))=\chi(-y),
\]
but the first makes the second left side \(-\chi(-y)\). Distinct anchors have different coordinates on both axes.

The \(a\) good normals of the form \((1,z)\) for \(z\) a nonzero square survive. For each \(z\in bH\), the pairing \(x\leftrightarrow z/x\) exchanges the two sign classes while preserving \(x+z/x\). This gives \(m\) extra nonspecial normals, attaining (1). For each fixed \(m\) there are infinitely many primes \(p\equiv1\bmod 2m\).

This is a sparse-set classification, not a classification of all cardinalities or an improvement to the prime-uniform few-directions exclusion at arbitrary density. Compare the low-cardinality special-direction results and primary references in §5 of the companion. For \(r=1\), both the number bound and the classification are classical (Rédei–Megyesi and Lovász–Schrijver). Priority for larger \(r\) remains provisional.
