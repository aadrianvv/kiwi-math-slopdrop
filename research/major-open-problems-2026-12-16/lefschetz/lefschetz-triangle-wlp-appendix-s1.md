# Appendix to the triangle weak Lefschetz theorem

This appendix is §3 of [the main proof](lefschetz-triangle-wlp-integrated.md). Its private elimination notation is from [§2 of the main proof](lefschetz-triangle-wlp-integrated.md#2-private-elimination-and-stages-with-at-least-two-active-directions).

## 3. Stages with exactly one active direction

**Theorem.** Take the notation of §2 for a characteristic-zero ternary Artinian Gorenstein algebra with \(xyz\) in its annihilator. At any centered degree \(i\) with \(m=d-2i>0\), if the span \(C\) of static left-private endpoint couplings has dimension exactly one, the centered Lefschetz map has maximal rank. This is every such stage, including \(m=1\) and both coordinate/noncoordinate \(C\). Together with the earlier \(s\ge2\) result, the still-open stage case is \(C=0\), partially treated in §4.

Throughout, a branch's private block means \(uv K[u,v]_{i-2}\) (and the analogous complementary-degree block). Work over an algebraic closure if desired, which suffices by descent of nonzero minors. All field operations and valuation arguments have characteristic zero.

### 3.1. Local coupling types

For one binary edge with functional \(\Phi_e\), let \(G=\Phi_e(uv\,\cdot)\) have degree \(d-2\). If it is zero, all private ranks/couplings are zero. Otherwise its binary apolar ideal is a CI, of generator degrees \(p\le q=d-p\) ([binary case in Harima–Migliore–Nagel–Watanabe](https://arxiv.org/abs/math/0208201)). At our stage the private rank \(r_e=h_{uv\cdot G}(i-2)\). The left and right coupling increments, after eliminating the private rank, respectively are
\[
 s_e=h_G(i-2)-r_e,\qquad t_e=h_G(i)-r_e.
\]
For the first identity, pairing a left private row with all complementary columns is the \((i-2)\)-catalecticant of \(G\); the analogous entire left slice against right private columns gives \(h_G(i)\). If \(p\le i\), the degree-\(i\) ideal of \(G\) consists of multiples of the first generator \(P\) since \(q\ge i+m>i\). Taking the colon by \(uv\) shows
\[
 r_e=\min(i-1,p-\deg\gcd(P,uv)),
 \quad h_G(i-2)=\min(i-1,p),\quad h_G(i)=\min(i+1,p).
\]
If \(p\ge i+1\), no private relation can occur and \(s_e=0,t_e=2\). (When \(q=i\) is alleged in that case, it contradicts \(p\le q\); thus the full Catalectic \(h_G(i)=i+1\).)

If \(p\le i-1\), then \(t_e=s_e\). In particular when \(s_e=t_e=1\), its static left covector must be coordinate: multiplying an active left radical by \(\ell^m\) embeds its covector with coordinates separately scaled by \(\lambda_u^m,\lambda_v^m\) in the right coupling span; two nonzero coordinates would give a two-dimensional right span. Thus both spans equal the same coordinate line. The only other local type with \(s_e=1\) is \(p=i\) and \(uv\mid P\), with \(t_e=2\). Here the left covector of \(P\) (a private radical) has both entries nonzero. If only its \(v\)-entry were nonzero, the inverse derivative by \(P\) would be a multiple of \(V^{d-i}\), since all mixed complementary pairings vanish. Then \(uP\) annihilates \(\Phi_e\) and \(P/v\) annihilates \(G\), impossible in degree \(i-1\). The other coordinate case is the same. Therefore a global coordinate \(C\) can arise only from the first type and a global noncoordinate \(C\) must arise from one unique edge of the second type.

### 3.2. Coordinate case

Call the active coordinate \(z\). Choose an active edge \(xz\) of the first type, so its left and right coupling spans coincide with the \(z\)-axis. After independently eliminating the private blocks, use the left and right radicals of this edge to pair off both copies of the \(z\)-boundary. This contributes two to both ranks and leaves the residual block on \(x,y\), with any remaining right-private couplings projected to \(x,y\). The block cancellation does not change those entries: the pivot on the two paired rows/columns has one zero corner and the couplings of its radical row and column to all unpaired rows and columns vanish. Other left radicals have no coupling on \(x,y\).

Because the right direction of \(xz\) is \(z\), one can correct \(x^i\) by a private row so it annihilates every right-private column. Its \(x,x\) residual is exactly \(c_x\) in the rectangle, \(c_x\lambda_x^m\) in the centered form. Indeed its pairings with every mixed complementary monomial on that edge are zero, so in \(\ell^m x^i\) only \(\lambda_x^m x^{d-i}\) contributes. This is the entire residual contribution of \(xz\), since no remaining direction lies at \(z\). Add that pure \(x\)-functional to the \(xy\) branch. The residual centered matrix on \(x,y\) is consequently
\[
 H=S_{xy}(\lambda_x,\lambda_y)+
       \operatorname{diag}\bigl(0,g(\lambda_y,\lambda_z)\bigr),
\]
where \(g\) is the private Schur scalar of \(yz\) restricted to multiples of \(y\) on both sides. All left-private couplings to \(x,y\) are zero.

If \(\det H\) is nonzero, its residual rank two is maximal. Otherwise, write \(a=S_{xy,xx}\), \(b=S_{xy,xy}\), \(h=S_{xy,yy}\). If \(a\ne0\), the identity \(a(h+g)=b^2\) makes \(g\) independent of \(\lambda_z\). Its homogeneity makes it a pure \(c\lambda_y^m\). Move that pure term from \(yz\) to \(xy\). The adjusted \(yz\) block restricted to multiples of \(y\) has zero residual scalar; it is the centered binary pairing of \(y^2\cdot\Phi_{yz}\). Binary SLP implies that the corresponding rectangle has no residual \(y\)-coupling or \(y,y\) scalar. The stage therefore reduces to binary \(xy\) SLP.

If \(a=0\), the determinant identity gives \(b=0\). The \(x\)-restricted binary \(xy\) pairing (shifted by \(x^2\)) then shows there is no right-private \(x\)-coupling by binary SLP. The entire binary \(xy\) centered residual has rank at most one. If its right-private span is nonzero, it is the \(y\)-axis, so any nonzero rectangular residual \(x\)-row would increase the binary rank to two, impossible by binary SLP. If its right-private span is zero, then corrected left \(x\)- and \(y\)-lifts annihilate all right-private columns; the centered block is its static rectangular block times \(\operatorname{diag}(lambda_x^m,\lambda_y^m)\). Symmetry forces the static block diagonal, so \(a=0\) again gives zero \(x\)-row. The total rectangular residual has rank at most one, attained if \(h+g\ne0\). Otherwise \(g\) is pure again and the same binary argument finishes.

### 3.3. Noncoordinate case: the active branch has two high poles

Write \(xy\) for the unique active edge, let \(v=(v_x,v_y)\) span the annihilator of its static covector (both entries nonzero), and let \(z\) be the remaining variable. The centered residual after private and radical-border elimination has two coordinates, in directions \((v_x\lambda_x^{-m},v_y\lambda_y^{-m},0)\) and \((0,0,\lambda_z^{-m})\). Let \(\sigma(\lambda_x,\lambda_y)\) be the active branch contribution to the first scalar on this basis. It is homogeneous of degree \(-m\). We show its pole orders on **both** pure axes \(\lambda_x=0,\lambda_y=0\) are strictly greater than \(m\).

#### \(m\ge2\)

The first apolar degree of \(\Phi_{xy}\) is \(i+2\), with first generator \(R=xyP\) (one such generator if the two degrees coincide). There is no smaller degree than \(i\) because its ideal lies in \(\operatorname{Ann}(G)\); degree \(i\) would have generator \(P\), which has nonzero couplings. If it had a first generator \(R_0\) of degree \(i+1\), the second generator would have degree \(i+m+1\ge i+3\), so \(R_0\mid xyP\). If \(R_0\) is coprime to \(xy\) it would divide \(P\), impossible. If \(R_0\) is divisible by both, its quotient gives an apolar relation of \(G\) in degree \(i-1\). If divisible by just one, its quotient gives \(P\) in degree \(i\), impossible since \(P\) contains both \(x,y\). This proves the claim. In particular \(R\) has both node roots with multiplicity at least two.

Choose an affine chart avoiding all roots of \(R\), normalize its dehomogenization monic, and use \(B=K[T]/R(T)\), \(\tau\) the top coefficient functional on representatives of degree at most \(i+1\). It is Frobenius by shifting any nonzero leading degree to \(i+1\). The branch functional factors through evaluation on \(B\) and is \(\tau(\kappa \cdot)\) for a unit \(\kappa\): the \((i+1,d-i-1)\) catalectic rank is \(i+2\), with both evaluations onto. Degree \(i\) evaluates to \(\ker\tau\), and its private subspace evaluates to \(xyB\cap\ker\tau\), since this has dimension \(i-1\): \(\dim xyB=i\) and \(\tau\) does not vanish on a node socle. Under \(\tau(\kappa\ell^m\cdot\,\cdot)\), the orthogonal of \(xyB\) is the two-dimensional span of the node socles, lying in \(xyB\). Pick a vector \(t\) in that span with \(\tau(t)=1\). Set \(n=\kappa^{-1}\ell^{-m}\), a rational-family vector. Then \(w=n-\tau(n)t\) lies in \(\ker\tau\) and is orthogonal to the private subspace. At the two nodes its values are those of \(n\), a nonzero constant at each times \(\lambda_x^{-m}\) and \(\lambda_y^{-m}\). Translating chart values into boundary coefficients changes only these constants. They give exactly a vector \(v\) perpendicular to the static covector, up to scale, since \(w\) pairs to zero with the active radical. Its norm is \(-\tau(n)\): \(t^2=0\) by the node multiplicities, and \(\langle n,t\rangle=\tau(t)=1\). Thus \(\sigma\) equals \(-\tau(n)\) up to a nonzero constant square. At any root of multiplicity \(a\), expanding \(\ell^{-m}\) in the local parameter through order \(a-1\) yields an exact pole of order \(m+a-1\) on \(\ell(\text{root})=0\). The top jet has nonzero coefficient since the transverse slope is nonzero generically there, \(\kappa^{-1}\) is a unit, \(\tau\) is nonzero on the local socle and the characteristic is zero; other roots are regular on that coefficient line. In particular both node orders exceed \(m\).

#### \(m=1\)

The first apolar degree is \(i+1\): the lower bound is as above and the binary CI degree sum is \(2i+3\). Its generator \(R\) is coprime to \(xy\): if divisible by both, division by both gives a relation of \(G\) in degree \(i-1\); if divisible by only one, division by it gives \(P\) containing both, impossible. The algebra \(B=K[T]/R(T)\) now has length \(i+1\) and degree-\(i\) evaluation is an isomorphism. The functional again factors as \(\tau(\kappa\cdot)\) with \(\kappa\) a unit by full complementary catalectic rank, so the entire centered Gram form \(H_e\) is invertible when \(\ell\) is a unit. In particular \(H_e^{-1}\) is regular generically on each coefficient axis, as both \(x,y\) are units in \(B\).

The endpoint \(2\times2\) block of \(H_e^{-1}\) is \(\sigma^{-1}v_\lambda v_\lambda^{\mathsf T}\), where \(v_\lambda=(v_x/\lambda_x,v_y/\lambda_y)\). To check this, eliminate the nonsingular private block, then use a residual basis consisting of the private radical, a boundary direction paired to it, and \(v_\lambda\). This gives a \(3\times3\) symmetric block of shape \(\left(\begin{smallmatrix}0&c&0\\c&a&b\\0&b&\sigma\end{smallmatrix}\right)\), \(c\ne0\), whose boundary inverse block is \(\operatorname{diag}(0,\sigma^{-1})\). Undoing the boundary basis yields the claimed tensor; prior private elimination does not change this block of the inverse. Both entries \(v_x,v_y\) are nonzero. Hence \(\sigma^{-1}=\lambda_x^2(H_e^{-1})_{xx}/v_x^2\) and similarly for \(y\), proving pole orders at least two, as required.

### 3.4. A rational determinant lemma

**Lemma.** Let \(\sigma(x,y)\) be a homogeneous rational function of degree \(-m\), \(m>0\), with coordinate pole orders \(m+A,m+B\) for positive integers \(A,B\). For any univariate rational functions \(f,b,d\) of \(x\) and \(g,c,e\) of \(y\), if
\[
  (\sigma(x,y)+f(x)+g(y))(d(x)+e(y))=(b(x)+c(y))^2,
  \tag{*}
\]
then \(d(x)+e(y)=b(x)+c(y)=0\).

Here are details. The leading term of \(\sigma\) at \(x=0\) is \(p x^{-m-A} y^A\), \(p\ne0\); it is also the leading term at \(y=\infty\), by homogeneity. Similarly the leading term at \(y=0\) is \(q y^{-m-B}x^B\), \(q\ne0\). In the following comparisons, a leading *mixed* pole means the highest Laurent term with nonconstant coefficient in the other variable; pure univariate poles are ignored (equivalently subtract one generic slice in the other variable).

First suppose \(d\) and \(e\) are nonconstant, and divide (*) by \(d+e\). If \(d\) is finite at zero, then \(b\) has a pole of order \(j>0\) at zero since there is a mixed pole there. The leading mixed order is \(2j=m+A\), with coefficient proportional to \(1/(d(0)+e(y))\). Comparing modulo constants forces this last rational function to be affine in \(y^A\), with nonzero \(y^A\)-coefficient. If \(d\) has a pole of order \(a>0\), then \(b\) must have pole order \(j>a\): subtract the pure term \(b^2/d\) from \((b+c)^2/(d+e)\), leaving
\[
 \frac{-b^2e+2bcd+c^2d}{d(d+e)}.
\]
When \(j\le a\) this has no pole, while when \(j>a\) the first term strictly dominates, with leading coefficient a nonzero scalar times \(e(y)\). Thus \(e(y)=e(0)+a_1y^A\), \(a_1\ne0\). The same observations apply with the variables exchanged.

Consequently, if \(d\) has a pole at zero (or symmetrically \(e\) does), we have \(e=e_0+a_1 y^A\) and \(d+e_0=a_2 x^{-B}\) by the finite-case comparison at \(y=0\), where the constant in its reciprocal is zero since \(d\) has a pole. If both are finite, write \(d_0=d(0),e_0=e(0),D=d_0+e_0\ne0\) (vanishing \(D\) would make the reciprocal comparison have a pole at the other zero). Then
\[
 d+e_0=D/(1+a_2x^B),\qquad e+d_0=D/(1+a_1y^A)
\]
for nonzero \(a_1,a_2\). In both situations every component of \(d+e=0\) in the torus is a component of \(x^B y^A=\text{nonzero constant}\), not a line through the origin. No component is a pole of \(\sigma\), whose poles as a binary homogeneous rational function are lines through the origin; neither is it a vertical or horizontal pole of the univariate terms. Hence (*) forces \(b(x)+c(y)=0\) generically on **each** component. Over a generic value \(t=d(x)=-e(y)\), all pairs in the product of those two finite fibers satisfy that identity. Thus \(b\) is constant across the entire generic \(d\)-fiber, and \(c\) across the entire generic \(-e\)-fiber, with opposite values. Characteristic zero makes the function-field extensions separable, so \(b=R\circ d,c=-R\circ(-e)\) for one rational \(R\): each value is fixed by all conjugations over \(K(t)\).

In the pole case use \(u=a_2x^{-B},v=-a_1y^A\); then \(d\) and \(-e\) are the same affine function of \(u,v\) respectively. In the finite case use \(u=a_2x^B,v=(a_1y^A)^{-1}\); then \(d\) and \(-e\) are the same rational function \(D/(1+\cdot)-e_0\) of \(u,v\). In both cases the divided right side of (*) is **antisymmetric** in \(u,v\). Choose generic basepoints \(u_0=v_0=t_0\ne0\) and lifts \(x_0,y_0\), and subtract the univariate sections and add back their intersection value on both sides; no poles occur there by generic choice (the divided numerator has squared vanishing on the diagonal). This removes \(f,g\) and preserves antisymmetry, so the mixed section of \(\sigma\) is antisymmetric in \(u,v\).

This is impossible. In the pole case, its leading terms as \(u\to\infty\) and \(v\to\infty\) are respectively
\[
  C u^{(m+A)/B}(v-t_0),\qquad C\bigl(u^{(m+A)/B}-t_0^{(m+A)/B}\bigr)v
\]
with the same nonzero \(C\), from the single leading monomial \(p x^{-m-A}y^A\) and the two subtracted sections. The exponent in \(u\) must be an integer as the mixed section is rational in \(u,v\) (or compare orders after substituting \(u=a_2x^{-B}\)). Antisymmetry would require the two exponents at infinity equal, hence \((m+A)/B=1\), and then it would negate the same nonzero coefficient \(C\). In the finite case the identical argument at \(u=0\), \(v=0\) uses instead the leading terms \(C u^{-(m+A)/B}(v^{-1}-t_0^{-1})\) and \(C(u^{-(m+A)/B}-t_0^{-(m+A)/B})v^{-1}\). It again gives the contradiction. The symmetric pole case exchanges labels.

If \(d\) is constant and \(e\) nonconstant, the \(x=0\) mixed pole forces \(b\) to have a pole there and \(U(y)=1/(d+e(y))\) to be affine in \(y^A\) by its squared leading coefficient. In \(U(b+c)^2\) the \(y=0\) mixed pole can come only from \(2Ucb\), since \(U\) is regular there. Its coefficient forces \(b(x)\) affine in \(x^B\) modulo constants, contradicting its pole. Exchange variables for the other case. If both are constant with nonzero sum, the mixed part is a nonzero scalar times \(b(x)c(y)\); the \(x\)-pole then forces \(c\) affine in \(y^A\), precluding the \(y\)-pole. This covers all nonzero sums and proves the lemma; a zero sum forces \(b+c=0\).

### 3.5. Finish the mixed noncoordinate case

After fixing \(\lambda_z=1\) and writing \(x,y\) for the other coefficients, the residual determinant is exactly the difference of the two sides of (*) for the branch \(\sigma\) from §3: each other edge uses only its own coefficient and the fixed third coefficient. If this determinant is not identically zero, rank \(r+4\) is attained, the rectangular upper bound \(r+\dim C+3\). Otherwise the lemma gives vanishing of the residual \(z,z\) and mixed entries. The \(z,z\) contribution then separates between the two incident edges, each a pure multiple of \(\lambda_z^m\) in the unscaled boundary matrices. Redistribute opposite pure \(z\)-values so that each scalar vanishes. Binary SLP on each edge restricted to multiples of \(z\) (shifted functional by \(z^2\)) gives no right-private \(z\)-coupling and zero rectangular \(z,z\) scalar. Thus on each edge we can correct the left \(z\) row to annihilate all right-private columns. Its remaining offdiagonal Schur entry is precisely \(a\lambda_x^m\) on \(xz\), \(b\lambda_y^m\) on \(yz\), for static rectangular entries \(a,b\), by evaluating the pure columns on those corrected left rows. Vanishing of the normalized global mixed entry reads \(v_x a+v_y b=0\).

In the rectangular matrix the right coupling span is exactly the \(x,y\)-plane: the active edge supplies both axes and the others have no \(z\) component. The left private coupling span is the original mixed direction supported on \(x,y\). Remove those paired borders. Beyond the rank \(r+1+2\), the only possible residual left row is \(z\) (annihilator of the right plane), and remaining right coordinates are \(v\) and \(z\) (annihilator of the left span). Its two entries vanish by the preceding static identities. Thus the rectangular rank is \(r+3\). The centered first entry \(\sigma+f+g\) is nonzero by its leading mixed pole, making the centered rank \(r+2+1=r+3\) as required.
