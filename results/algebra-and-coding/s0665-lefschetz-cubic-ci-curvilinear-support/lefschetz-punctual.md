# Punctual inverse systems: strong Lefschetz for every compressed ternary septic on a single curvilinear scheme of length ten

Research note, 16 December 2026. Scope is one nonreduced-support family, not arbitrary compressed septics or general codimension three.

### Statement

Let K have characteristic zero, S=K[X,Y,Z], and Φ:S₇→K be a nonzero socle functional with apolar algebra A=S/Ann Φ. Assume dim A₃=10, and Φ factors through evaluation on one curvilinear projective scheme Z₀ of length ten supported at a single point. Then A has the strong Lefschetz property (SLP). Geometric hypotheses may be taken over an extension field. Equivalently, one may assume a compressed ternary septic has such an apolar scheme: the scheme's vanishing ideal lies in Ann Φ exactly when Φ vanishes on its degree-seven piece.

### Normalization and valuation sets

Work over an algebraic closure. Dehomogenize on a chart containing the support, writing the affine algebra as D=K[t]/(t¹⁰). By a linear change of coordinates followed by a change of uniformizer, the three coordinates evaluate to
    X=1, Y=t, Z=f(t)=t^k+O(t^{k+1}).
Indeed a coordinate must have a nonzero linear part since the affine coordinate functions generate D. Use it as uniformizer after subtracting its constant, and subtract the constant and linear parts of the remaining coordinate. Its remainder cannot be zero because dim A₃=10. Scale its leading coefficient to one. Write E_j⊂D for the evaluated degree-j space. Cubic evaluation is injective because its kernel lies in Ann Φ, hence E₃=D. In particular f³≠0, so k=2 or 3. Multiplication by X gives E_j=D for j≥3, and evaluations in j≤3 are injective.

Write Φ(g)=[t⁹]ω(t)g(1,t,f(t)), with ω∈D. This expression is unique since multiplication followed by extracting t⁹ is a perfect pairing on D. The coefficient ω(0) must be nonzero: otherwise the evaluated cubic t⁹ annihilates all quartic partners. Conversely E₃=D and ω(0)≠0 imply compression, since E₄=D and the pairing twisted by ω is perfect.

For each E_j, j≤2, choose a basis P_a(t)=t^a+O(t^{a+1}) with distinct orders a, writing B_j for this set. Ordinary row reduction on coefficients gives these orders, and each nonzero member of E_j has order among them. We have B₁={0,1,k}. For k=3, products among 1,t,f have distinct leading orders 0,1,2,3,4,6, so B₂ is this list. For k=2 the products 1,t,t²,tf,f² give 0,1,2,3,4. The sixth order h is ≥5 and ≤7: an order-h quadratic multiplied by f is still a nonzero evaluated cubic by degree-three injectivity. Thus B₂={0,1,2,3,4,h}, h∈{5,6,7}. No genericity of f is assumed.

### Exact leading determinant

For j=1,2 let p=7−2j. The symmetric socle pairing in degree j for the p-th power of a linear form L has entries
    [t⁹] ω(t)P_a(t)P_b(t)L(1,t,f(t))^p,  a,b∈B_j.
Take the Laurent family L_λ=X+2λ^(-1)Y+Cλ^(−k)Z, C=1 if k=2 and C=3 if k=3. Multiply entry (a,b) by λ^{9−a−b}, a product of independent row and column factors. By substitution t→λt the resulting entry is
    [t⁹] ω(λt) (λ^(−a)P_a(λt)) (λ^(−b)P_b(λt)) (1+2t+Cλ^(−k)f(λt))^p.
This is regular at λ=0, where it becomes ω(0) times
    M_{ab}=[t^{9−a−b}] (1+2t+Ct^k)^p.
Thus invertibility of M proves that the determinant before scaling is not the zero polynomial in L. This varies the tested linear form and scales bases for a fixed Φ, not the converse inference from a nearby good Φ.

Here are the integer determinants det M; a negative coefficient index denotes zero.
    k=2, j=1                          −108900
    k=2, j=2, h=5                      −13860
    k=2, j=2, h=6                     −122760
    k=2, j=2, h=7                     −161217
    k=3, j=1                         39632040
    k=3, j=2                         23297976
A short standalone replay:
```python
from itertools import permutations
from math import comb
for k in (2,3):
    C=1 if k==2 else 3
    for j in (1,2):
        for h in ([5,6,7] if (k,j)==(2,2) else [6]):
            B=[0,1,k] if j==1 else [0,1,2,3,4,h]
            p=7-2*j
            def coeff(n):
                return sum(comb(p,r)*comb(p-r,s)*C**r*2**s
                           for r in range(p+1) for s in range(p-r+1) if k*r+s==n)
            det=0
            for v in permutations(B):
                z=(-1)**sum(a>b for i,a in enumerate(v) for b in v[i+1:])
                for a,b in zip(B,v): z*=coeff(9-a-b)
                det+=z
            print(k,j,h,det)
```

For j=3 a linear form with unit evaluation has perfect pairing on D. The j=0 polynomial Φ(L⁷) is not identically zero since pure powers span in characteristic zero. Over an infinite field one L works for all j simultaneously. These nonzero symmetric maps imply SLP: products stepping from degree i to j with i+j≤7 inject because they can be continued to the isomorphism in degree 7−i; all remaining cases are dual. Nonzero determinants remain nonzero over the original field.

### Nonempty and genuinely different from a reduced ten-term support

Take f=t²+t⁵. Evaluated cubics contain elements of orders 0,…,6 from 1,t,t²,t³,t²f,tf²,f³; they also contain f(f−t²), tf²−(f−t²), f³−t(f−t²), whose orders are 7,8,9. Choose any unit ω. Every example above has a unique length-ten apolar scheme. Indeed any such scheme must have cubic evaluation bijective and degree-four evaluation onto; its quartics are exactly (Ann Φ)₄ by dimensions. The full homogeneous ideal is generated by those quartics: for a cubic basis p_i evaluating to a basis of D, each coordinate times p_i agrees modulo those quartics with X times a linear combination of the p_j. Thus in degree n≥3 the quotient by the quartics is spanned by X^{n−3}p_i and has dimension at most ten, and evaluation gives equality. The same argument works for any finite scheme on a chart containing it, by choosing a linear X avoiding its support. The unique scheme here is nonreduced, whereas a ten-term Waring decomposition would yield a reduced one by compression. No decomposition of fewer than ten terms is possible by the cubic catalecticant rank.

Prior boundary: [Abdallah–Altafi–Iarrobino–Seceleanu–Yaméogo](https://arxiv.org/abs/2203.01258) prove strong Lefschetz for codimension three and maximum Hilbert value at most six; this family has maximum ten. https://arxiv.org/abs/2608.12621 assumes general linear powers; Kiwi R514 proves WLP, not the required order-two determinant. The socle-pairing criterion is standard (Maeno–Watanabe https://arxiv.org/abs/0903.3581). The reduced ten-point case concerns a different scheme type; a specialization of a good reduced scheme would not by itself prove the present assertion. Targeted searches did not find this exact statement, but priority is not certified.
