# Full Perazzo gives the unique quartic minimum at every full-Perazzo codimension

Let \(K\) be a field of characteristic zero and \(m\ge1\). Put
\[
             C=\binom{m+1}{2},\qquad N=\binom{m+2}{3},\qquad r=N+m.
\]
Every standard graded Artinian Gorenstein algebra of socle degree four and codimension \(r\) has Hilbert vector \((1,r,h,r,1)\) with
\[
                            \boxed{h\ge m(m+1)=2C.}
\]
Equality is attained by full Perazzo, namely the apolar algebra of \(F=\sum_\alpha X_\alpha u^\alpha\) with all \(N\) degree-three monomials in \(m\) base variables. For \(m\ge3\), **every equality case is full Perazzo** up to linear change of coordinates over an algebraic closure. No equality classification is claimed for \(m=1,2\).

This proves the exact socle-four [Ilardi–Cerminara–Gondim–Zappalà conjecture (Oberwolfach 2020, Conjecture 10, p. 1590)](https://ems.press/content/serial-article-files/46866#page=52) at every full-Perazzo codimension. It proves the socle-four slice of [Bezerra–Gondim–Ilardi–Zappalà, Conjecture 2.6](https://link.springer.com/article/10.1007/s13398-023-01523-6), not their conjecture in other socle degrees or the minimum in between these codimensions. The original source already gives equality of the minimum for \(m=3,4,5\); the latter paper proves low-codimension cases and additional restricted results. The leading asymptotic in arbitrary quartic codimension was already established by [Migliore–Nagel–Zanello](https://doi.org/10.1090/S0002-9939-08-09456-2). Neither that asymptotic nor the original attaining example is claimed as new. [Capasso, arXiv:2502.13276v3, Theorem 5.9](https://arxiv.org/pdf/2502.13276v3#page=21) previously claimed the full-Perazzo minimum in all socle degrees. That proof uses the component description from §2. There is a concrete issue with that description: in characteristic zero the form \(F=\sum_{i=1}^{r} x_i^4+x_1^3x_2\) has independent first partials, so it belongs to the standard locus of Equation (4), but its displayed monomials \(x_1^4,x_1^3x_2\) have a degree-three gcd, contrary to Corollary 2.6. The monomial-support conditions of the proof of Lemma 2.5 thus do not follow from injectivity; those conditions enter the component decomposition of Lemma 2.7 and the dimension argument used for Theorem 5.9. The proof here is independent for quartics and does not address the higher-degree claim. The equality-case classification is not part of Theorem 5.9, and we found no prior proof of that quartic rigidity statement.


**Repository priority.** [The existing R401 theorem on main](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/571eec0e8145a80d891a1ed5501ad810d8a87c27/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md) already gives all quartic Gorenstein Hilbert vectors in characteristic zero (indeed also in characteristic greater than the socle degree), including the numerical minimum at the full-Perazzo codimensions. The proof below is an independent rank-based proof of that numerical special case. The **classification of the equality algebra** for \(m\ge3\) is the distinct assertion here; it is not part of R401's numerical theorem.

## 1. Generic multiplication forces a square-zero slice

We may extend scalars to an algebraic closure; dimensions and ranks do not change, and the full Perazzo witness is defined over \(K\). Put \(V=A_1\) and fix an identification \(A_4=K\). Choose \(e\in V\) with both \(k=\operatorname{rank}(e:V\to A_2)\) and \(\ell=\operatorname{rank}(e^2:V\to A_3)\) generic. Let \(W=\ker(e:V\to A_2)\), \(s=\dim W=r-k\), and \(C'=WV\subseteq A_2\), with \(c=\dim C'\).

We have \(WV\subseteq eV\). To see this, choose \(v_1,\ldots,v_k\) so \(ev_i\) is a basis of \(eV\). For any \(w\in W,x\in V\), the rank bound on multiplication by \(e+\lambda x\) gives the identically vanishing \((k+1)\)-wedge of the columns \((e+\lambda x)v_1,\ldots,(e+\lambda x)v_k,\lambda xw\). The first coefficient in \(\lambda\) forces \(xw\in eV\). Also \(WV\) is orthogonal to \(eV\) for the perfect pairing \(A_2\times A_2\to A_4=K\), because \(ew=0\). The restricted pairing on \(eV\) has rank \(\ell\): pulling it back via the surjection \(V\to eV\) gives \((u,v)\mapsto e^2uv\), and \(A_1\times A_3\) is perfect. Consequently
\[
                         c\le \min(k-\ell,h-k).                                \tag{1}
\]
Further, \((WV)W=0\) because \(WV\subseteq eV\) and \(eW=0\). Pairing \(ww'\) against any \(uv\) therefore gives zero for \(w,w'\in W\), since \((wu)w'v=0\). The products \(uv\) span \(A_2\), so \(WW=0\) by nondegeneracy.

Let \(F\) be the concise quartic inverse-system form. The last identity means \(F\) is linear in the \(s\) variables dual to \(W\). In complementary coordinates \(y\) write
\[
                  F=\sum_{i=1}^{s}X_i G_i(y)+G_0(y).
\]
The coefficient cubics \(G_i=\partial_{w_i}F\) are independent by conciseness. Their joint derivative span has dimension \(c\), by the identification of \(A_2\) with second derivatives of \(F\). Apply Macaulay's theorem to the Artin level inverse system generated by these cubics, of degree-two and degree-three dimensions \(c,s\). It gives
\[
                          s\le M(c),                                            \tag{2}
\]
where \(M(c)=c^{\langle2\rangle}\) is the degree-two Macaulay growth. We use \(M(0)=0\), \(M(\binom a2+b)=\binom{a+1}3+\binom{b+1}2\) for \(0\le b<a\), and the immediate consequence \(M(c+1)\ge M(c)+1\). At the end of a binomial block the growth increment is \(a\); inside the block the increment is \(b+1\).

A second estimate comes from the same cubic system. Let \(a\) be its generic Jacobian rank on the \(y\)-space. The Hessian of \(F\) has zero \(XX\) block and mixed block the Jacobian of the \(G_i\), hence generic rank at least \(2a\). This rank is \(\ell\): in characteristic zero the bilinear Hessian evaluation at \(x\) is a common nonzero multiple of \((u,v)\mapsto x^2uv\). The Jacobian criterion makes the image of the cubic system have dimension \(a\). At a generic \(y\) with nonzero image, the radial derivative is nonzero (Euler's identity); choose a linear \(a\)-plane through this \(y\) on which the derivative still has rank \(a\). The image of the restriction then has dimension \(a\), hence is dense in the irreducible whole image. The independent cubic coordinates therefore remain independent on that plane. This proves
\[
                      s\le\binom{a+2}{3},\qquad a\le\lfloor\ell/2\rfloor .       \tag{3}
\]
If the coefficient system is empty, the upper bounds for \(s=0\) are immediate.

## 2. Sharp numerical lower bound

Assume \(m\ge2\) and \(h\le 2C-1\). Set \(k_*=C+m\), \(c_*=\binom m2=C-m\). If \(\ell\ge2m\), (1)–(2) give
\[
              r\le k+M\bigl(\min(k-2m,\,2C-1-k)\bigr).
\]
For \(k<k_*\) the first argument is at most \(c_*-1\); for \(k\ge k_*\) the bound \(k+M(2C-1-k)\) is nonincreasing by the unit growth of \(M\). Thus the right side is at most \(k_*+M(c_*-1)\), including empty feasible ranges by omission. If \(\ell\le2m-1\), (3) instead gives \(s\le\binom{m+1}{3}\), so \(k\ge r-\binom{m+1}3=k_*\). Now (1)–(2) and the same monotonicity again give \(r\le k_*+M(c_*-1)\). But
\[
    M(c_*-1)=\binom{m+1}{3}-(m-1),\qquad
    k_*+M(c_*-1)=N+1<N+m .
\]
This is the desired contradiction. For \(m=1\), \(r=2\), and \(h\ge2\) follows directly from Macaulay growth from degree 2 to 3.

For attainment take all \(N\) cubics in \(m\) variables as the coefficients of the \(X_\alpha\). Those cubics are independent and their common directional kernel on the \(u\) variables is zero, so the quartic is concise. Second derivatives in one \(X\) and one \(u\) span the \(C\) pure-base quadrics. Those in two \(u\)'s give another \(C\) independent quadrics of mixed bidegree, since a quadratic differential annihilating the entire space of base cubics is zero. Derivatives in two \(X\)'s vanish. Thus \(h=2C\).

## 3. Equality forces full Perazzo for \(m\ge3\)

In this paragraph \(h=2C\). In the case \(\ell\le2m-1\), (3) still implies \(k\ge k_*\). In the case \(\ell\ge2m\), any \(k<k_*\) yields \(r<k_*+M(c_*)=r\) by the first argument \(k-2m<c_*\) in (1). For \(k>k_*\) the bound \(k+M(2C-k)\) is strictly below \(r\): the first step from \(k_*\) decreases by \(m-2>0\), since \(M(c_*)-M(c_*-1)=m-1\), and the bound is nonincreasing thereafter. Thus \(k=k_*\), \(s=M(c_*)=\binom{m+1}{3}\), and (1)–(2) force \(c=c_*\) and \(\ell\le2m\). All these conditions hold at every \(e\) in the generic rank locus.

### 3.1. The coefficient cubics occupy exactly \(m-1\) variables

Use the essential variables of the coefficient cubic system, say \(b\) variables, and let \(I\) be its apolar ideal in their differentiator ring \(R\); by choice \(I_1=0\). Put \(J=(I_2)\). The Hilbert function of \(R/J\) has degree-two value \(c_*=\binom m2\) and degree-three value \(s=\binom{m+1}3\): the latter is at least the value for \(R/I\) and at most its Macaulay maximum. Since \(J\) is generated in degree two, [Gotzmann persistence](https://doi.org/10.1007/BF01214566) gives its Hilbert polynomial \(\binom{t+m-2}{m-2}\), that of a projective \((m-2)\)-plane.

The saturation of \(J\) is the ideal of a linear \((m-2)\)-plane. In detail the degree-one Hilbert polynomial implies one top-dimensional component of degree and multiplicity one, hence a linear component with ideal \(P\). The Hilbert polynomial of \(P/J^{\rm sat}\) is zero, so it is a finite-length submodule of \(R/J^{\rm sat}\), hence zero by saturation. Also \(P_2=J_2=I_2\) by the degree-two dimension. For a linear form \(v\in P_1\), every \(uv\) with \(u\in R_1\) then annihilates the coefficient cubic system, so its derivative by \(v\) has every first derivative zero and is zero. Hence \(P_1\subseteq I_1=0\), and the number of essential variables is \(b=m-1\). The coefficient system has dimension all cubics in those variables, so
\[
                 \partial_{W_e}F=\operatorname{Sym}^3 U_e
\]
for a uniquely defined \((m-1)\)-plane \(U_e\subset V^*\). Moreover \(U_e\subset e^\perp\), since \(eW_e=0\).

### 3.2. The moving planes recover the common full base

For any two generic points \(e,f\), multiplication by \(f\) on \(W_e\) has image inside \(W_eV\), of dimension \(c_*\), so
\[
     \dim(W_e\cap W_f)\ \ge\ s-c_*=\binom m3.
\]
First differentiation of the concise \(F\) is injective, and \(\operatorname{Sym}^3 U_e\cap\operatorname{Sym}^3 U_f=\operatorname{Sym}^3(U_e\cap U_f)\), as seen by extending a basis of the intersection to bases of the two spaces. Therefore any two distinct \(U_e,U_f\) meet in dimension \(m-2\).

For completeness, a family of \(p\)-planes with pairwise \((p-1)\)-dimensional intersections either all contain a common \((p-1)\)-plane or all lie in a common \((p+1)\)-plane. Fix two distinct members with intersection \(I\) and sum \(S\). Any member not containing \(I\) lies in \(S\), because its two distinct hyperplane intersections with the fixed members span it. If there is such a member, a plane containing \(I\) but outside \(S\) would meet it in at most dimension \(p-2\), impossible. Here, all the same plane or a common \((m-2)\)-plane is impossible: it would be annihilated by all generic \(e\), whereas \(m-2>0\). Thus all the \(U_e\) are contained in a single \(m\)-plane \(U\), and \(U_e=U\cap e^\perp\) for generic \(e\).

Their cubic spaces span \(\operatorname{Sym}^3 U\). Indeed a linear functional annihilating their span yields the cubic polynomial \(\lambda\mapsto f(\lambda^3)\) on \(U\), vanishing on all these hyperplanes. There are infinitely many distinct hyperplanes, because restriction \(e\mapsto e|_U\) is a surjective linear map and \(e\) ranges over a dense open. A cubic vanishing on four distinct hyperplanes is zero, and pure cubes span the cubic space in characteristic zero. It follows that \(W'=\operatorname{span}_e W_e\) has dimension \(N\) and its derivative system is \(\operatorname{Sym}^3 U\).

Finally \(W'\) annihilates \(U\). To see this, use the isomorphism \(W'\to\operatorname{Sym}^3 U\) given by differentiating \(F\). Restriction to \(U\) then defines a linear map \(L:\operatorname{Sym}^3 U\to U^*\); mixed derivatives give
\[
                     \partial_{L(G)}H=\partial_{L(H)}G
                     \quad(G,H\in\operatorname{Sym}^3 U).
\]
For \(G=\lambda^3,\ H=\eta^3\) with \(\lambda,\eta\) independent, the left and right sides are respectively multiples of the independent quadrics \(\eta^2,\lambda^2\). Thus \(\eta(L(\lambda^3))=0\) for every \(\eta\) independent of \(\lambda\), which forces \(L(\lambda^3)=0\). Pure cubes span, giving \(L=0\). The dimensions now imply \(W'=U^\perp\). Consequently \(F\) is linear in the \(N\) variables dual to \(W'\) and has a full cubic basis on the remaining \(m\) variables as its coefficients. Its residual quartic in those \(m\) variables is a sum of the coefficient cubics times linear forms in those variables, and can be absorbed by translating each \(X\) variable by the corresponding linear form. This is precisely full Perazzo.
