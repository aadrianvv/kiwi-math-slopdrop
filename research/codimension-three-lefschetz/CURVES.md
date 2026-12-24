# Plane-curve obstructions to failure of weak Lefschetz

Research companion, pending external review. These are sufficient conditions in the same codimension-three problem, not a general solution.

Let $V$ have dimension three over a field of characteristic zero, $S=\operatorname{Sym}V$, and $A=S/I$ be standard graded Artinian Gorenstein of embedding dimension three, with $h_j=\dim A_j$. Smoothness and open conditions below are geometric, i.e. tested over the algebraic closure.

**Theorem.**

1. For each $d\ge4$ there is a nonempty Zariski-open subset $\mathcal U_d$ of the projective space of plane quartics such that **every** such $A$ of socle degree $2d-1$ with $I_4$ containing a form in $\mathcal U_d$ has weak Lefschetz. The double of a nonsingular conic belongs to $\mathcal U_d$. We do not assert a single nonempty open subset working simultaneously for all $d$.
2. Suppose the socle degree is $2d$ and $5\le m\le d+1$. If $I_m$ contains a smooth plane curve of degree $m$ and $h_d-h_{d-1}\ge m-3$, then $A$ has weak Lefschetz. In particular the presence of a smooth plane quintic suffices, without a rise condition: the remaining center rises $0,1$ are covered by the [three-peak result](https://arxiv.org/abs/2608.27232) and [EVEN-CENTER](EVEN-CENTER.md), respectively. For the quintic when $d<4$ one can use the [through-eight theorem](PROOF.md).

The frame for these criteria is [Migliore–Zanello, Question 3.8](https://arxiv.org/pdf/0803.3413#page=10). The first assertion is open in the *quartic*, not just generic in the inverse-system form of degree $2d-1$; no genericity of any further generators is required.

## 1. Kernel degrees, including the rectangular case

Work over the algebraic closure and descend general rank by minors. For either socle degree $e$ as above, write $F:S_e\to K$ for the perfect functional, $k=e-d+1$, $H=h_{d-1}$, $g=h_d-H$ (thus $g=0$ in the odd case). Weak Lefschetz follows from injectivity of
$$
 \ell:A_{d-1}\longrightarrow A_d
$$
for general $\ell\in V$ by generation and perfect pairing. Suppose its generic kernel has dimension $c\ge1$. The transpose kernel has dimension $c+g$ and, via perfect pairing, lies in $A_{e-d}$, killed by $\ell$. Embed both spaces by $a\mapsto(Y\mapsto F(aY^{e-j}))$ for $a\in A_j$. Then the two kernels are families of binary forms killed by $\ell\cdot\partial_Y$, of respective degrees $k,d$, with coefficients depending on $\ell$.

Let $t,t'$ be the degrees of the primitive Plücker vectors of the two kernels. The matrix of maximal nonzero minors, of size $H-c$ per minor, is generically rank one. Its two lines are these Plücker lines up to complementary indices and signs. Dividing each vector by common factors, the remaining scalar multiplier is polynomial by unique factorization, so
$$
 t+t'\le H-c .
$$
Also, by [the Wronskian argument](WRONSKIAN.md) applied to the two kernels separately,
$$
 t\ge ck-\binom c2,\qquad
 t'\ge (c+g)d-\binom{c+g}2.                                   \tag{2}
$$
These arguments need no compression: the perfect-pairing maps used here are injective on the indicated quotient spaces. Explicitly, applying the slots of a binary exterior power to the first $c$ coefficients of $P(Y+uZ)$ gives a nonzero polynomial by the ordinary Wronskian, killed by $\ell\cdot\partial_Y$; hence its $\ell$-degree is at least its $Y$-degree by the two-slot commutator argument in §2 of [PROOF](PROOF.md).

In the odd case $H\le4d-6$ by counting the multiples in degree $d-1$ of the given quartic. If $c\ge2$, both lower bounds in (2) are at least $2d-1$ since $c\le d+1$. This is impossible. Thus $c=1$, and symmetry gives $t=t'\le2d-4$.

In the even case,
$$
 H\le md-\binom m2,
$$
by counting the multiples of the degree-$m$ equation (the same formula holds for $m=d,d+1$). Since the second kernel has dimension at most $d+1$ and $c+g\ge m-2$, (2) gives
$$
 t+1\le H-t'\le 2d-2m+3 .
$$
If $c\ge2$, the first lower bound gives $t\ge 2d+1$, a contradiction. So $c=1$ here as well.

In each case we have a nonzero bihomogeneous polynomial $G(\ell,Y)$ of bidegree $(t,k)$, killed by $\ell\cdot\partial_Y$, whose value for each $\ell$ annihilates $f S_{k-m}$, where $f$ is the chosen equation (take $m=4$ in the odd case). This follows by applying the perfect-pairing embedding to the primitive kernel vector.

## 2. Translating to a section on the curve

Let $C=(f=0)\subset\mathbf P(V^*)$. On either projective plane write $\mathcal Q$ for the rank-two quotient of the constant three-space by the tautological line, formed with $V^*$ or $V$ as appropriate. Put $n=t+1$. We claim
$$
 H^0\big(C,\operatorname{Sym}^n\mathcal Q|_C\otimes\mathcal O_C(m-k-2)\big)
 \ne0.                                                        \tag{3}
$$
Here and below fixed one-dimensional determinant factors are suppressed by choosing a volume element.

Indeed on the incidence variety
$$
 X=\{(p,\ell)\in\mathbf P(V^*)\times\mathbf P(V):p(\ell)=0\}
$$
write the two twists in that order. Restrict the sequence
$$
 0\to\mathcal O_X(-k-2,n)\xrightarrow{f}\mathcal O_X(m-k-2,n)
 \to\mathcal O_{X_C}(m-k-2,n)\to0
$$
where $X_C$ is the inverse image of $C$. Pushing to the $\ell$-plane, the first two ordinary direct images vanish since $k\ge m$. Their first higher images are $\operatorname{Sym}^k\mathcal Q^*(n-1)$ and $\operatorname{Sym}^{k-m}\mathcal Q^*(n-1)$ by projective-line duality: the relative canonical bundle of $X$ over the $\ell$-plane is $\mathcal O_X(-2,1)$ by adjunction. The map of higher images is the transpose of multiplication by the restriction of $f$. Thus $G$, a section of the first bundle killed by this map, gives a nonzero section on $X_C$. Pushing instead to $C$ identifies that space of sections with the one in (3), since on the pencil over $p$ the degree-$n$ polynomials are $\operatorname{Sym}^n(V^*/Kp)$. The argument works also for nonreduced $C$.

## 3. Odd case: an explicit quartic test

Here $m-k-2=2-d$ and $n\le 2d-3$. Multiply $G$ by a nonzero polynomial in $\ell$ of degree $2d-3-n$, so we may test (3) at $n=2d-3$. The vanishing of this section space is an open condition on quartics: exactly as in §2, it is injectivity on global sections of the map between the two fixed higher-image bundles induced by $f$, a fixed-size matrix linear in the coefficients of $f$. Define $\mathcal U_d$ by this maximal-rank test.

Take the double conic
$$
 C:\quad (uw-v^2)^2=0
$$
in coordinates $(u:v:w)$. The charts $u\ne0$, $w\ne0$ cover it. On the first use $u=1$, $v=x$, $w=x^2+\epsilon$, $\epsilon^2=0$; on the second use $w=1$, $v=y$, $u=y^2+\eta$, $\eta^2=0$. On the overlap
$$
 y=x^{-1}-\epsilon x^{-3},\qquad \eta=\epsilon x^{-4}.
$$
With $e_1,e_2,e_3$ the standard coordinate vectors, choose the following frames of the tautological quotient:
$$
 E=(e_2+x e_3,e_3),\qquad F_0=(-e_1,-e_2-y e_1),
$$
where the first frame is on the first chart and the second on the second. Using $e_1+x e_2+(x^2+\epsilon)e_3=0$ on the first chart gives
$$
 F_0=E\, x\left(1+\epsilon
 \begin{pmatrix}0&-x^{-3}\\ x^{-1}&x^{-2}\end{pmatrix}\right).
$$
The twist by $2-d$ contributes $(x^2+\epsilon)^{2-d}$, so the total scalar after taking $\operatorname{Sym}^n$ is $x$ modulo $\epsilon$.

Use $X,Y$ as formal symbols for the two frame elements. A section modulo nilpotents must therefore have the form $A+xB$ on the first chart and $B+yA$ on the second, with $A,B$ homogeneous of degree $n$ in $X,Y$. Allow arbitrary corrections $\epsilon U(x)$, $\eta V_0(y)$, polynomial in the chart coordinates. On the first chart, the coefficient of $\epsilon$ obtained by converting from the second is
$$
 x^{-3}V_0(1/x)-x^{-2}A
 +\big(Y\partial_X+x^{-1}(Y\partial_Y+2-d)-x^{-2}X\partial_Y\big)(B+x^{-1}A).
$$
In particular the coefficients at $x^{-1},x^{-2}$ must vanish, since they cannot come from $U(x)$ or $x^{-3}V_0(1/x)$. Write $a_j,b_j$ for the coefficients of $X^{n-j}Y^j$ in $A,B$. These equations force $b_0=a_n=0$ and, for $0\le j<n$,
$$
 \begin{pmatrix}
 n-j & j+3-d\\
 j+1-d & -(j+1)
 \end{pmatrix}
 \binom{a_j}{b_{j+1}}=0.
$$
The determinant is $-d(d-2)\ne0$. Thus $A=B=0$ and $U(x)=x^{-3}V_0(1/x)$ forces $U=V_0=0$. This proves the required vanishing on the witness, so $\mathcal U_d$ is nonempty. All doubled smooth conics are equivalent over the algebraic closure.

## 4. Even case: smooth curves

Here the bundle in (3) has slope
$$
 m(n/2+m-d-3)\le -3m/2
$$
by §1. We provide the semistability argument ensuring it has no nonzero section.

First, $\mathcal Q|_C$ is stable. It is generated by three constant sections and has determinant $\mathcal O_C(1)$ of degree $m$. A line quotient of degree at most $m/2$ cannot be trivial, since a trivial quotient would be induced by a constant linear functional vanishing on the whole plane curve. It would therefore be a generated positive-degree line bundle defining a pencil of degree at most $m/2$. This is impossible: a general fiber has distinct points in characteristic zero, and any such $r\le m-2$ points impose independent conditions on the canonical series $\mathcal O_C(m-3)$ by products of $r-1$ lines, one through each of the other points, avoiding the chosen point (multiply by extra forms as needed). By Riemann–Roch the fiber divisor then cannot move.

For completeness, if (3) held, factor its nonzero binary symmetric tensor over the function field after a finite Galois cover $\nu:C'\to C$ of smooth curves. Saturate the linear factors to line subbundles $L_1,\ldots,L_n$ of $\nu^*\mathcal Q$. Each has degree at most $m\deg(\nu)/2$. Indeed a line subbundle of degree larger than half the total is unique by the determinant, so would be Galois invariant and would descend generically; saturating downstairs and pulling back recovers it, contradicting stability. Multiplication identifies $\bigotimes_i L_i$ with a line subbundle of $\operatorname{Sym}^n\nu^*\mathcal Q$ since the product of nonzero linear factors is nonzero in each fiber. The pulled-back section therefore lies in this line subbundle twisted by $\nu^*\mathcal O_C(m-d-3)$. That line bundle has negative degree by the slope bound, a contradiction. This proves the even assertion.
