# Ternary septic adjugate divisor: excluding the double disappearing base point

16 December 2026. Conditional extension of [the good-divisor exclusion](lefschetz-septic-good-divisor.md). No divisor existence claim, no full septic SLP claim.

Work over an algebraically closed field of characteristic zero. Let F be a compressed ternary septic, so Ann(F)_3=0. Assume its order-two Hessian is identically singular, generically rank five, with primitive projective moving kernel q(a). On a generic point a of an irreducible rank-drop divisor D assume:
1. H₂(a) has rank four and the ordinary Hessian H₁(a) is invertible.
2. q(a) is nonzero, smooth, and nonisotropic at a as in the preceding notes: the line of linear forms vanishing on a meets the apolar conic q=0 transversely.
3. The projective differential of q still has rank two at a.
4. The fourth polar P_a=∂_a⁴F is smooth at generic a of D (not merely at generic a of the ambient plane).
Then D is impossible. In the reduced complete-intersection case this is already covered by the stronger result in lefschetz-septic-good-divisor.md, which does not assume smooth P separately. Here we exclude the *nonreduced* complete intersection under the above assumptions.

## 1. The only possible nonreduced pencil type

Write G_a=∂_a³F and T=q(a)(D)∂_a²F. Let A=aV where V is the three-dimensional vector space of differential directions, and B_a(u,v)=Φ(a³uv) for the degree-seven apolar functional Φ. The block B_a|A is nondegenerate. By the differentiated kernel identity, span(q,dq)=A^⊥, a three-dimensional space. Explicitly d[B_a(q,aw)] with aw held fixed gives B_a(dq_v,aw)=0 because the direct derivative is 3Φ(a³qvw)=0. The rank of B_a on A^⊥ is one. Differentiating q(a)(D)G_a=0 gives (dq_v)(D)G_a=−3 ∂_vT. Thus the first derivatives of T span dimension one, and T is a nonzero cube λ³ up to a scalar. The equation ∂_aT=0 gives λ(a)=0. Differentiating B_a(q,q)=0 also gives q(D)T=0, so q(λ)=0.

Let k be a second vector of the rank-four kernel at a. Since q is smooth the pencil q,k cuts out a length-four scheme Z on q≅P¹ (two plane conics without a common component). The homogeneous ideal (q,k) is saturated. Its quartic annihilator pairing means G_a is a sum of quartic powers and their linear-form jets along the conic at the points of Z, up to the specified scheme multiplicities: restriction of quartics to Z is onto, and its dual is spanned by these evaluations and jets. The highest jet weight at every point is nonzero, as otherwise the pairing would factor through a subscheme of length ≤3, contradicting rank four. Also λ² is in the degree-two catalecticant image, since nonzero first polars of T are in that image. The catalecticant image lies in the span of the degree-two square jets at Z. These live on a rational normal quartic (under the square embedding of the smooth conic); every length-five subscheme of it has linearly independent evaluation/jet functionals. Thus λ belongs to supp(Z), using Z together with λ if it were not in the support.

Differentiating G_a by a multiplies a conic evaluation by its linear-form value at a. At any support point of Z not on a^⊥ it preserves the jet length, with its highest weight nonzero; at a point on a^⊥ it decreases the length by exactly one because the vanishing is simple on the conic. A second such point would leave total length ≤2, making P_a inessential and certainly singular. Thus its residual length is three, obtained by decrementing the multiplicity at λ alone. A nonreduced length-three residual cannot give a smooth cubic: type 2+1 gives a cubic of shape U²(αU+βU')+γV³, singular at U=V=0; type 3 gives a cubic divisible by U, since every up-to-second jet of U³ along the conic is divisible by U at the base point. A reducible plane cubic is singular. Consequently a nonreduced Z must be of exact type 2+1+1, with λ doubled.

## 2. A double disappearing point forces a fixed line and line-tail form

Choose local algebraic labels X=λ,Y,Z for the three support points and a first tangent linear form μ at X on the conic. X,Y,Z are independent, and both Y and Z coefficients of μ modulo X are nonzero (a conic tangent contains no other point of the conic). The generic quartic on D is
```
G_a=A X⁴ + B X³ μ + C Y⁴ + E Z⁴,
```
with B,C,E nonzero. Here X,Y,Z,μ and the coefficients initially vary with a. Since X(a)=0, P_a is diagonal in X,Y,Z, with X³ coefficient B μ(a) nonzero by the transversality assumption, and the other two coefficients nonzero by smoothness.

Let v be any parameter velocity tangent to the cone over D. Differentiating P_a=∂_a⁴F gives dP_a(v)=4∂_vG_a where the right derivative is numerical. The only mixed monomials on the right in the current Fermat coordinates are the X²Y,X²Z terms from 12 B X(v) X² μ. Comparing Y²X,Y²Z and Z²X,Z²Y with the derivative of the moving diagonal P shows that Y,Z have zero projective velocity. Comparing X²Y,X²Z shows
```
dX(v) ≡ [4 X(v)/μ(a)] μ modulo X.
```
Evaluate at a, where X(a)=0, and differentiate the identity X(a)=0 along D. This gives 4X(v)+X(v)=0, so X(v)=0 and X has zero projective velocity too. In characteristic zero zero projective differential makes each of the three algebraic labels constant generically along a finite separable local labeling of D; since each maps to a constant, one can take all of X,Y,Z fixed along D. As X(a)=0 on D, D is that line.

Thus all third polars along the line X(a)=0 belong to span(X⁴,X³Y,X³Z,Y⁴,Z⁴). Polarizing a along the two-dimensional parameter plane makes the four independent third partial derivatives in Y,Z land in the same span. Every mixed binary septic monomial in Y,Z admits an order-three derivative retaining both variables, and every X-degree 1 or 2 monomial gives a nonzero such derivative of its own X-degree. For fixed derivative no other monomial maps to the same monomial. Hence F has the form
```
F=A₀ Y⁷+B₀ Z⁷ + X³ f₄(Y,Z) + X⁴ f₃(Y,Z)
  + X⁵ f₂(Y,Z)+X⁶ f₁(Y,Z)+X⁷ f₀
```
with A₀,B₀≠0 since both Y⁴,Z⁴ terms are present generically on D. Distinguish numerical variables X,Y,Z and their dual differential symbols by pairing; in the remaining formulas X,Y,Z denote the differential symbols in products evaluated by Φ. Put c_j=Φ(X³Y^(4−j)Z^j) (0≤j≤4), and likewise d_j for X⁴ f₃, e_j for X⁵ f₂. A pure f₄ supported on Y alone or Z alone is excluded here: its X³ times linear term in G is then Y or Z modulo X, so the tangent line at X would contain a second conic point Y or Z.

## 3. Scaled Schur matrix and the leading exceptional binary quartics

Take parameter tX+aY+bZ and coefficients over K(a,b). Write the Hessian in blocks J=(Y²,Z²) and I=(X²,XY,XZ,YZ). The J,J block at t=0 is diagonal nonzero by the two septic terms. For u in I let e(u)=deg_X(u). Its cross entries with J have order ≥3−e(u), because the diagonal septic terms have no mixed contribution there. After eliminating J,J, scale the (u,v) entry of the 4×4 Schur complement by t^(e(u)+e(v)−3). Every entry is regular at t=0, and the subtraction from eliminating J,J contributes only at order ≥3 to every scaled entry. With ∑_I e=4 the determinant of the unscaled Schur block is t⁴ times that of the scaled one. Thus identically singular H₂ forces the scaled 4×4 matrix M(t) to have zero determinant.

Write m(k,j)=Σ_{i=0}^k binomial(k,i)a^(k−i)b^i c_(j+i). Its initial matrix is
```
M₀ =
[ 0        m(3,0)    m(3,1)    3m(2,1) ]
[ m(3,0)   3m(2,0)   3m(2,1)   3m(1,1) ]
[ m(3,1)   3m(2,1)   3m(2,2)   3m(1,2) ]
[ 3m(2,1)  3m(1,1)   3m(1,2)  c₂      ].
```
Only the X³ contribution is used for M₀. More generally the X^(3+j) contribution to M(t)_{uv} is of order t^j, with coefficient binomial(3,3+j−e(u)−e(v)) times the indicated binary moment, interpreted as zero outside range. This follows by expanding the parameter cube. This formula suffices to replay every leading coefficient below.

The relevant coefficients of det M₀ (direct 4×4 determinant expansion) are:
- [a⁸] = 6(c₀c₂−c₁²)(c₀c₂−6c₁²).
- [a⁷b] = 192c₁³c₂ −132c₀c₁c₂² −72c₀c₁²c₃ +12c₀²c₂c₃.
- [a⁴b⁴] at c₀=c₁=0 is 378c₂⁴.
- The mirror coefficients are obtained by a↔b and c_j↔c_(4−j).

If c₀=0, the a⁸ then a⁴b⁴ coefficients force c₁=c₂=0 and b⁸ forces c₃=0. Symmetric if c₄=0. These are the excluded pure single-axis cases. If c₂=0, the extreme coefficients give c₁=c₃=0, so f₄ is diagonal. Otherwise all c₀,c₁,c₂,c₃,c₄ are nonzero. Rescale so c₀=c₁=1; c₂=A∈{1,6}. Dividing the a⁷b coefficient by 12 gives 16A−11A²+(A−6)c₃=0. Thus A=1 and c₃=1. By symmetry c₂ c₄/c₃²=1 as well; hence all c_j are 1. This is the pure fourth power case after rescaling.

## 4. Excluding diagonal f₄

Let c₀,C₄ denote the two nonzero pure moments (write c₄ for C₄ in the formulas). The scaled fourth diagonal entry, corresponding to YZ, vanishes identically, as do the cross entries of YZ with J. Thus eliminating J,J does not change that fourth row. Put r=c₀a³,s=c₄b³,R=c₀a²,S=c₄b². The other 3×3 core starts with
```
C = [0,r,s; r,3R,0; s,0,3S],
```
whose determinant is nonzero in K(a,b). The leading fourth column is t·w₁+t²·w₂ with w₁=(3(au+bv),u,v), u=d₁,v=d₂, and w₂=(e₁,0,0); the diagonal remains zero. The coefficient t² of the adjugate pairing wᵀadj(C(t))w is w₁ᵀadj(C)w₁. At a=0 it equals −s²u², and at b=0 equals −r²v². (All are polynomial evaluations after replacing the constant core C, not inversion at those special values.) Thus u=v=0. The t⁴ coefficient now gives 9RS e₁²=0, so e₁=0. There are no mixed Y,Z monomials left in F (f₁ and f₀ cannot contain one). Hence YZ annihilates F, contrary to compression.

## 5. Excluding pure f₄

Normalize c_j=1, put s=a+b and δ=Y−Z. The kernel of M₀ is K=Xδ; the core A on X²,XY,YZ is
```
A = [0,s³,3s²; s³,3s²,3s; 3s²,3s,1],
```
with determinant −10s⁶. The t coefficient of the K,K entry must vanish (there is no first-order Schur correction), hence Φ(X⁴(aY+bZ)δ²)=0. This gives d_j=d₀+jβ. The first off-diagonal column between the core and K is t·(−β)(3s²,3s,1), which is −tβ times the last column of A. The t² coefficient of the K,K entry is Φ(X⁵δ²), and the t² Schur correction is β². Therefore Φ(X⁵δ²)=β².

Now the nonzero cubic differential operator δ(Xδ+βYZ) annihilates F. To see this evaluate Φ against its product with each degree-four monomial. If the multiplier has X-degree ≤2, the terms vanish by diagonal septic terms and pure f₄. For X-degree 3 they vanish by δ² f₃=0 and δ f₄=0. For X-degree 4 the value is Φ(X⁵δ²)+βΦ(X⁴δYZ)=β²+β(d₁−d₂)=0. This is a genuine nonzero element of Ann(F)_3, the final contradiction.

## Scope gap

Still unproved: that any irreducible factor of the adjugate scalar is generically rank four with q smooth, nonisotropic, and unramified there, and with P smooth or the pencil reduced. In particular a divisor with a singular fourth polar *along the divisor only* is not addressed by the separate global-singular analysis. Nor is a component of rank ≤3. The result is a better conditional good-component criterion, not a completion.
