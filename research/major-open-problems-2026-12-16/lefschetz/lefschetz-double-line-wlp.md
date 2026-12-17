# Weak Lefschetz for a double line and a distinct line

**Theorem.** A ternary standard graded Artinian Gorenstein algebra in characteristic zero whose annihilator contains \(x^2y\), with \(x,y\) independent, has WLP. This is the repeated-factor plane cubic case other than the cube of a line.

Pass to the algebraic closure, and set \(T=K[x,y,z]/(x^2y)\), \(J=I/(x^2y)\), \(d=2i+m\), \(m=1,2\), \(i\ge2\) (lower socle degrees already known). As in [the concurrent-lines proof](lefschetz-concurrent-wlp.md), the required central surjectivity is \((A/\ell A)_{i+m}=0\) for general \(\ell=z-tx-sy\), and \(\dim W=\dim J_i+3m\) for \(W=J_{i+m}\). The same projection bound holds modulo any subfactor \(D\) of \(x^2y\) of degree \(k=1,2\), with repeated factors allowed:
\[
 \operatorname{rank}(W\to(T/(D))_{i+m})-
 \operatorname{rank}(J_i\to(T/(D))_i)\ \ge mk.
\]
Indeed multiplication by \(D\), the Hilbert function of the shifted Gorenstein quotient \(R/(I:D)\), and its symmetry and unimodality give exactly the argument of §1 of the concurrent-lines proof. No reducedness of \(D\) is used.

For a basis \(g\) of \(W\) write vector rows \(p(s)=g(0,1,s),\ q(t)=g(1,0,t),\ a(s)=\partial_x g(0,1,s)\). The last expression is well defined modulo \(x^2y\). Evaluation on the line at its simple point and on the double point with its first jet gives three independent functionals on its degree-\((i+m)\) binary forms modulo the cubic. Thus failure means
\[
            p(s),\ q(t),\ a(s)+t p'(s)
        \quad\text{are dependent for generic }s,t. \tag{1}
\]
The three row families \(p,q,a\) together span \(W^*\): a section annihilating all rows vanishes on \(y=0\) and to order at least two on \(x=0\), hence is zero in \(T\). The rank of the rows \(p,a\) is at least two by the bound for \(D=x^2\); the rank of the rows \(p,q\) is at least two by \(D=xy\); both \(p,q\) are nonzero families.

## 1. The dimension forced by dependence

Work projectively with \(p,q\) where appropriate; changing the rational lift of \(p\) only rescales \(p'\) modulo \(p\).

If \(q\) is projectively constant, the bound for \(xy\) excludes \(p\) that same constant. Then (1) gives both \(p'(s),a(s)\) in \(\langle p(s),q\rangle\) for generic \(s\). Projecting \(p\) from \(q\) leaves zero projective derivative, hence its image is constant in characteristic zero. All three row families lie in a fixed vector space of dimension two, impossible. If \(p\) is projectively constant and \(q\) is not, then \(p'\) is zero modulo \(p\). If \(a\) is also zero modulo \(p\) identically this contradicts the bound for \(x^2\); otherwise projection of \(q\) from \(p\) is constant by (1), and again all row families lie in a fixed two-dimensional space. Thus both maps are nonconstant.

If \(q\) spans a vector space of dimension at least three, its projection from any generic \(p(s)\) spans at most two by (1). Thus \(q\) spans precisely a three-dimensional space, containing every \(p(s)\); the generic relation also puts all \(a(s)\) there. If \(q\) spans a line projectively and all \(p(s)\) lie on it, (1) puts all \(a(s)\) there too, impossible. Otherwise for generic \(s\) projection from \(p(s)\) is a projective isomorphism on the line of \(q\). In (1) the projected point is represented by \(a(s)+t p'(s)\), so \(q(t)\) is degree one in \(t\), and choose its lift \(q(t)=q_0+tq_1\). Comparing the linear functions of \(t\) modulo \(p(s)\) shows \(p'(s)\in\langle p(s),q_1\rangle\). A projective map with zero derivative on projection from \(q_1\) is constant, so \(p\) lies on some fixed line through \(q_1\). The total span of \(p,q,a\) has dimension three at most (use (1) again for \(a\)). Thus failure implies \(w=3\), \(m=1\), \(J_i=0\). Also \(J_{i-1}=0\) since \(z\) is regular in \(T\).

## 2. A nonlinear image of \(q\) is impossible

Suppose \(q\) is nonlinear in the projective row plane. For generic \(s\) projection of \(q(t)\) from \(p(s)\) has degree one as a rational map in \(t\) by (1); it cannot be constant. The centre \(p(s)\) must lie on the image curve: otherwise the degree equals the product of the image degree and the parametrization degree, at least two. Because \(p\) is nonconstant, a generic centre then lies in the smooth part of that curve, and projection degree is \(e(k-1)\) for image degree \(k\) and parametrization degree \(e\). Hence \(q\) is a birational conic parametrization. In projective coordinates put \(q(t)=(1,t,t^2)\); this is possible for the same parameter \(t\) since any basepoint-free conic parametrization uses all degree-two binary forms. Write \(p(s)=b(s)(1,F(s),F(s)^2)\) with \(F\) nonconstant. Modulo \(p(s)\), the line through it and \(q(t)\) is represented by \((0,1,t+F(s))\), after dividing \(q(t)-q(F(s))\) by \(t-F(s)\). Its linear coefficient in \(t\) is \((0,0,1)\). On the other hand \(p'(s)\) modulo \(p(s)\) is \(b(s)F'(s)(0,1,2F(s))\), nonzero generically and not proportional to that coefficient modulo \(p(s)\). Two linear parametrizations of the same nonconstant projective function differ by an overall scalar, giving a contradiction.

## 3. Two lines and the compulsory syzygy

For the remaining case use coordinates \(q(t)=(0,1,t)\) projectively and \(p(s)=b(s)(1,0,F(s))\), with \(F\) nonconstant, since the two row lines are distinct and meet at \(q_1=(0,0,1)\). Comparing (1) as two linear functions of \(t\) modulo \(p(s)\) gives
\[
             a(s)=b_0(s)(1,0,F(s))+b(s)F'(s)(0,1,0).
             \tag{2}
\]
The comparison just uses \(p'\equiv bF'(0,0,1)\pmod p\) and linear independence of the two projected \(q\)-coefficients.

By the odd-socle Koszul argument of §2 of the concurrent-lines proof, there is a nonzero linear syzygy among the \(g_j\) in \(T\). That proof uses only that \(T\) is a hypersurface, \(J_i=J_{i-1}=0\), \(\dim T_i=3i\), and Gorenstein duality. Write it \(L=xU+yV+zZ\) with constant row covectors \(U,V,Z\). Evaluate on \(q(t)\) and on \(p(s)\), then differentiate with respect to \(x\) on the doubled line. Using (2), and numbering coordinates \(1,2,3\), gives
\[
 U_2=0,\quad Z_3=0,\quad U_3=-Z_2,\qquad
 V_1+sZ_1+V_3F=0,\qquad
 U_1-Z_2F+(V_2+sZ_2)F'=0.
\]
If \(F\) is not affine linear, the first identity on the doubled line gives \(V_1=Z_1=V_3=0\). If \(Z_2\ne0\), the second is a first-order equation whose solutions are affine: \(((F-U_1/Z_2)/(V_2+sZ_2))'=0\). If \(Z_2=0,V_2\ne0\), it forces \(F'\) constant, also affine. Otherwise it forces \(U_1=0\), leaving the entire syzygy zero. Consequently \(F(s)=\alpha+\beta s\) with \(\beta\ne0\).

Now the projective map and its doubled-line jet are the original linear embedding after a common change of the three target coordinates. More explicitly let \(M\) send \(x\), \(y\), \(z\) coefficient basis directions to \(\beta e_2\), \(e_1+\alpha e_3\), \(\beta e_3\), respectively. This invertible matrix gives the projective row \(q\) on the simple line, and \(p\) on the double line modulo \(x\). The derivative in the \(x\) direction agrees modulo \(p\) after scaling by \(b(s)\), by (2). Therefore all \(2\times2\) minors of the two columns \(g,M(x,y,z)\) vanish on \(y=0\) and to order at least two on \(x=0\), hence in \(T\). Apply \(M^{-1}\) to the row coordinates and denote the resulting basis by \(g'\). In particular \(xg'_3=zg'_1\) and \(yg'_3=zg'_2\). The common annihilator of \(x,y\) in \(T/(z)=K[x,y]/(x^2y)\) is zero since some linear combination is a nonzerodivisor. So \(g'_3=zh\) for a section \(h\) of degree \(i\); regularity of \(z\) gives \(g'_1=xh,g'_2=yh\). Its image in \(A\) lies in a premature socle, impossible since \(J_i=0\) and the \(g_j\) form a nonzero basis. This proves WLP.

All identities were generic rational identities on the components, hence yield the asserted polynomial divisibilities. No positivity, smoothness or general-coefficient hypothesis is used.
