# Six coplanar points in ambient dimension five

**Proposed strengthening, unrefereed.** [Sarkar, Theorem 1.3](https://arxiv.org/abs/2610.14032) guarantees six coplanar points in ambient dimension at least seven. The following argument aims at dimension five for smooth submanifolds. It uses higher derivatives than the separate [five-point proof](supporting/extremal/PROOF.md).

**Theorem.** For smooth real functions $F,G$ on any nonempty open subset of $\mathbb R^3$, the graph of $(F,G)$ contains six distinct points in an affine two-plane.

Consequently any nonempty relatively open patch of a smooth codimension-two submanifold in $\mathbb R^n$, $n\ge5$, contains such points. Take a graph chart and restrict the input to an affine three-space.

Write $A=D^2F$, $B=D^2G$. All statements are local. We may change the output coordinates by any invertible real linear map.

## 1. A simple root and six points on a conic

At a point translated to zero suppose $B(0)$ is invertible, $t_0$ is a simple root of $\det(A(0)-tB(0))$, and $C=A(0)-t_0 B(0)$ is indefinite of rank two. Let $E$ be one of the two planes on which the quadratic form $C$ vanishes. Put $D=D^3F(0)-t_0D^3G(0)$. We show that either of the following conditions suffices.

1. $B(0)|_E$ is definite.
2. $B(0)|_E$ is indefinite and $D(v,v,v)\ne0$ on both its null lines for nonzero $v$.

### Interpolation

Choose a basis in which $C$ has quadratic form $2x_2x_3$ and $E=\langle e_1,e_2\rangle$. Put

$$
L(u,v)=ue_1+ve_2+(au+bv)e_3,
\qquad H_r(x)=2r^{-2}(H(rx)-H(0)-r\,dH(0)x)
$$

for $H=F,G$. The smooth extension at $r=0$ is $H_0(x)=D^2H(0)[x,x]$ and $\partial_r H_r|_{r=0}=D^3H(0)[x,x,x]/3$. At $a=b=r=0$, use fixed linear coordinates on the parameter plane in which $G_0\circ L$ is $\pm(x^2+y^2)$ or $xy$. In these coordinates use the conic $x^2+y^2=1$ or $xy=1$, respectively, so $G_0\circ L=c$ there for a fixed nonzero $c$.

Choose six distinct points on this conic, varying smoothly with a parameter $s$ in a compact interval as detailed below. For small $a,b,r$ multiply each point by a factor close to one so that $G_r\circ L=c$ there. This is smooth and unique by the implicit function theorem since the radial derivative at factor one at the reference parameters is $2c$. Append the origin as seventh node.

At these seven nodes interpolate $(F_r-tG_r)\circ L$ by a quadratic polynomial in $(u,v)$ plus a scalar $\delta$ times a prescribed vector of seven values. In both cases below that vector vanishes at the origin and its six conic values supplement the five-dimensional space of quadratic restrictions on the conic. The polynomial and $\delta$ are therefore unique. Indeed, the only quadratic vanishing on the six points up to scalar is the conic equation, which does not vanish at zero. Invertibility persists for small perturbations by compactness.

Write the homogeneous quadratic part as $P_{11}u^2+2P_{12}uv+P_{22}v^2$. At $r=0$ interpolation is exact with $\delta=0$, and $P=L^T(A(0)-tB(0))L$. At $t=t_0$, $P_{12}=a$, $P_{22}=2b$, $P_{11}=0$. At the base parameters $\partial_t P_{11}=-B(0)[e_1,e_1]\ne0$ since differentiating the determinant at $t_0$ gives a nonzero multiple of this quantity. Thus a single application of the implicit function theorem solves $P=0$ for $(a,b,t)$ near $(0,0,t_0)$ smoothly in $(r,s)$. The local solutions agree by uniqueness and are uniform on the compact parameter interval. At $\delta=0$ as well, the six graph points are coplanar since both rescaled functions then agree with affine functions at those points. Undoing rescaling preserves coplanarity.

### The circle

Take the points at angles $s+j\pi/3$, $0\le j<6$, and the extra values $(-1)^j$. These supplement the frequencies $0,\pm1,\pm2$ on the regular hexagon by the discrete Fourier basis. The endpoints $s=0,\pi/3$ give cyclically permuted nodes, even after the radial correction. The polynomial and the implicit solution are the same at the endpoints, while $\delta$ changes sign. It vanishes somewhere by continuity for every sufficiently small positive $r$.

### The hyperbola

Take points $(x_i,1/x_i)$ with six distinct nonzero real $x_i$, holding five fixed and varying the sixth. The extra values are $x_i^3$. Indeed restrictions of quadratics are spanned by $x^j$ for $-2\le j\le2$, and the additional exponent three gives an invertible evaluation matrix by Vandermonde after row scaling.

After solving $P=0$, $\delta(0,s)=0$. Its $r$ derivative at zero is the extra interpolation coefficient of $D(Lz,Lz,Lz)/3$ at the reference nodes, where $z=(u,v)$ and $a=b=0$. To see this, the residual coefficient as a linear functional of the data annihilates evaluations of every quadratic for every choice of nodes. Subtract the entire quadratic $(F_0-tG_0)\circ L$ using the current $t,L$ before differentiating. The remaining data vanish identically at $r=0$, so the moving nodes and moving parameters contribute no derivative terms.

On the hyperbola the cubic reduces modulo the lower five powers to $A_3 x^3+B_3 x^{-3}$, where $A_3B_3\ne0$ by condition 2. At the six nodes $\prod_i(x-x_i)=0$ divided by $x^3$ gives $x^{-3}\equiv-x^3/\prod_i x_i$ modulo the lower powers. Hence

$$
\partial_r\delta(0,s)=A_3-B_3/\prod_i x_i.
$$

Choose the first five numbers distinct and nonzero so that the required sixth number $B_3/(A_3\prod_{i=1}^5 x_i)$ differs from all of them. For example take five consecutive sufficiently large positive integers. Vary the sixth in a small interval around that value. The derivative has opposite strict signs at the two ends. For small positive $r$ the same holds for $\delta$, completing the argument in this case.

## 2. Reduction of the pencil

If a smooth function $J$ has singular Hessian everywhere, it agrees with an affine function on a line segment. Indeed on a patch of constant maximal rank $d<3$, write $\nabla J(x(s,z))=p(s)$ in constant-rank coordinates with $Dp$ of rank $d$. Then $J(x)-p(s)\cdot x=c(s)$ by differentiation in $z$, and $Dp^Tx=-\nabla c(s)$ by differentiation in $s$. For fixed $s$ the fiber is open in this affine $(3-d)$-plane by dimension and the inverse function theorem. Rank zero is immediate. If $J$ is any nonzero linear combination of $F,G$ in the sense of coefficients, such a segment lifts to infinitely many graph points in a plane.

We may thus take $B$ invertible on a ball. If any definite combination exists somewhere, take that combination as $B$ and make it positive definite on a ball. In the positive definite case $T=AB^{-1}$ is similar to a symmetric matrix. Three distinct eigenvalues at a point give a simple middle root, with indefinite rank-two form and definite restriction of $B$ as in Section 1. Otherwise either $T=tI$ throughout, or on a smaller ball it has a double eigenvalue $t$ and a separate simple eigenvalue. The double eigenvalue varies smoothly by subtracting the simple eigenvalue from the trace and halving. Here $T-tI$ has rank one.

Suppose now no definite combination exists. Each simple real root has an indefinite rank-two form. Indeed a simple root forces rank two, and a semidefinite form of rank two would become definite on one side by the determinant sign change. If a double root and a simple root coexist, analyze the simple root $t_0$ in coordinates as above. Since $B[e_1,e_1]\ne0$, one can shear the other two basis vectors by multiples of $e_1$ to write

$$
C=2yz,\qquad B=b x^2+a y^2+2d yz+c z^2,\qquad b\ne0.
$$

Here forms denote their quadratic polynomials. The other roots satisfy $s^2ac-(1-sd)^2=0$ for $s=t-t_0$. A double root means $ac=0$. This particular degeneracy will be handled in Section 4. A nonreal pair means $ac<0$, giving a definite restriction on one of $y=0,z=0$. When there are three distinct real roots, the next section applies.

If there is a triple root throughout a ball, $t=\operatorname{tr}(T)/3$ is smooth. On an open patch of maximal rank, $T-tI$ has rank zero, one or two. Section 4 handles ranks zero and one, and Section 5 handles rank two.

## 3. Three distinct real roots

Shrink to a ball with three smooth distinct roots. At any point choose eigenvectors of $B^{-1}A$ as coordinates. They are pairwise $B$-orthogonal since this operator is self-adjoint for the symmetric form $B$. Each has nonzero $B$-square by nonsingularity. Rescaling gives

$$
B=\sum_{i=1}^3 \epsilon_i x_i^2,\qquad
A=\sum_{i=1}^3 \epsilon_i t_i x_i^2,
\qquad t_1<t_2<t_3,\quad\epsilon_i=\pm1.
$$

Indefiniteness at all three roots forces $\epsilon_1=\epsilon_3=-\epsilon_2$. The common null directions of $A,B$ are exactly four real projective points. Indeed the squared coordinates are proportional to $(t_3-t_2,t_3-t_1,t_2-t_1)$, with independent signs modulo overall sign. Any three directions are linearly independent. They admit smooth local representatives, since the eigenvectors for separated eigenvalues can be chosen smoothly using nonzero minors.

For each root the quadratic form $A-t_i B$ factors into two distinct real linear forms in the other two coordinates. Each of its two planes contains a pair of the four directions, according to the relative sign of those two coordinates. The three roots yield the three different matchings of the four points. In each plane the restriction of $B$ is indefinite, since it vanishes on two distinct lines and cannot vanish on an entire plane by nonsingularity.

At each common null direction $v$ consider the two numbers $D^3F[v,v,v]$ and $D^3G[v,v,v]$. If both vanish identically on a patch along a smooth choice of $v$, differentiate $A[v,v]=B[v,v]=0$ along $v$. Then $D_vv$ is killed by both $Av$ and $Bv$. These covectors are independent by the eigenbasis formula and the nonzero coordinates of $v$. Hence $D_vv$ is parallel to $v$. After unit normalization the field has straight integral lines, along which $F,G$ are affine by their zero second derivatives. This suffices.

Otherwise choose a point at which none of the four pairs of numbers vanishes simultaneously. Such points form an intersection of four open dense sets. Each direction now rules out at most one incident edge of the complete graph on the four directions, since the three incident edges correspond to distinct $t_i$ and the scalar $D^3F[v,v,v]-t_i D^3G[v,v,v]$ can vanish for at most one. At most four of six edges are ruled out. Either remaining pair gives condition 2 in Section 1.

## 4. Constant multiplicities and low rank

It suffices now to consider a patch of constant multiplicity pattern. Indeed a point with three distinct complex eigenvalues has already been covered, counting the case where two are nonreal. Otherwise if a simple and a double root occur, they remain separate on a neighbourhood, and their multiplicities persist because there are no points with all roots distinct. If this never occurs the root is everywhere triple.

### The case $T-tI$ of rank at most one for a repeated eigenvalue $t$

Shrink to constant rank. Take $y=\nabla G(x)$ as local coordinates, and write $H(y)=\nabla F(x(y))$, so $DH=T$. If $T=tI$, symmetry of $D^2H$ gives $dt(a)b=dt(b)a$ for all vectors, forcing $t$ constant. Then $F-tG$ is affine.

In rank one write $DH=tI+w\otimes\alpha$ with smooth nonzero vector and covector fields, using a local nonzero column. For $a,b\in K=\ker\alpha$, symmetry of $D^2H$ yields

$$
dt(a)b-dt(b)a\in\langle w\rangle.
$$

If $\alpha(w)\ne0$, then $w\notin K$, so $dt|_K=0$. If $t$ is constant, apply the singular Hessian argument to $F-tG$. Otherwise shrink to where $s=t$ is a coordinate. The tangent spaces of its levels in $y$-space are $K$, so $H-sy=p(s)$ for some smooth $p$. Integrating along the corresponding local connected level surfaces in $x$-space yields $F-sG-p(s)\cdot x=c(s)$. Differentiating in $s$ cancels all derivatives of $x$ and gives $-G=p'(s)\cdot x+c'(s)$. Thus on one such surface both functions agree with affine functions. Its transverse section by an affine plane gives a curve lifting to a plane.

If $\alpha(w)=0$, then $w\in K$ and the displayed identity with $a=w$ and $b$ independent of $w$ in $K$ yields $dt(w)=0$. Symmetry of $D^2H$ on $w,z$ with $\alpha(z)=1$ now gives $D_w w\in\langle w\rangle$ by reduction modulo $w$. Thus unit normalization gives a straight integral line $y=y_0+s v$. Along it $H=H_0+s t_0v$ with $t_0$ constant. The symmetry of $A-tB=w\otimes(\alpha B)$ implies $\alpha B$ is proportional to $w^T$ and hence $v^TB^{-1}v=0$. Therefore $x'=B^{-1}v$ is perpendicular to $v$, the input curve lies in a plane, and $G'=y_0\cdot x'$, $F'=H_0\cdot x'$ along it. This gives a plane containing the lifted curve.

The two alternatives above are exhaustive locally since $\alpha(w)$ is the trace of $T-tI$, nonzero for a double root with a distinct simple root and zero for a triple root.

### A double root $t$ of rank two and a separate simple root $t_0$

Assume this rank persists on a ball. Otherwise the preceding rank-one case applies on a patch where no rank-two point occurs. Set $C=A-tB$ and take a smooth nonvanishing field $Y$ spanning $\ker C$. The simple-root normal form in Section 2 has $ac=0$. After exchanging $y,z$ suppose $a=0$. The double root occurs at $s=1/d$ with $d\ne0$. At this root the form is $-(b x^2+c z^2)/d$ in those coordinates, so $c\ne0$ by rank two, and $Y$ spans the $y$-axis. In particular $B[Y,Y]=0$.

At any point where $(D^3F-t_0 D^3G)[Y,Y,Y]\ne0$, apply the interpolation of Section 1 to the plane $z=0$ of the **simple** root. The following modifications cover its degenerate restriction of $B$.

* On the parameter plane choose coordinates $(x,y)$ with $G_0\circ L=\pm x^2$ at the reference parameters and null line the $y$-axis. Use the parabola $y=x^2$ by requiring $G_r\circ L=\pm y$ at the six nodes. Move them along the $y$ direction by the implicit function theorem. Use any fixed off-parabola seventh point, for instance $(0,1)$.
* The restricted quadratic basis is now $1,x,\ldots,x^4$, supplemented by $x^5$ at the six nodes and zero at the seventh. All invertibility and implicit arguments for $P$ are unchanged. The cubic derivative polynomial restricts, modulo the lower powers, to $A_6 x^6+B_5 x^5$ with $A_6\ne0$ by the hypothesis on $Y$. By $\prod_i(x-x_i)=0$, its extra coefficient is $A_6\sum_i x_i+B_5$. Choose five distinct large positive $x_i$ and let the sixth cross the negative value giving zero sum after the correction $B_5/A_6$. The endpoint derivative signs give a zero for every sufficiently small positive $r$ as before.

If the displayed cubic condition never holds, differentiate $C[Y,Y]=0$ in any direction $U$. Since $CY=0$ and $B[Y,Y]=0$, this gives $(D^3F-t D^3G)[U,Y,Y]=0$. Subtracting the two cubic identities on $Y$ gives $D^3G[Y,Y,Y]=0$ since $t\ne t_0$. Thus differentiation of $B[Y,Y]=0$ along $Y$ yields $B[D_Y Y,Y]=0$, and differentiation of $CY=0$ gives

$$
C(D_Y Y,\cdot)=Y(t) B(Y,\cdot).
$$

In the given normal form the covector $B(Y,\cdot)$ is a nonzero multiple of $dz$. Hence $D_Y Y$ has zero $z$ component by the first identity, and zero $x$ component by the second and $b\ne0$. It is parallel to $Y$. Normalization gives straight integral lines along which both Hessians vanish on the tangent direction, as needed.

## 5. A persistent triple root of rank two

Here $t=\operatorname{tr}(T)/3$ throughout a ball, $C=A-tB$ has rank two, and $N=B^{-1} C$ is nilpotent of index three by Cayley–Hamilton and rank. It is self-adjoint for $B$. We choose a smooth moving frame $X,Y,Z$ in which

$$
B=2xz+y^2,\qquad C=2yz.
$$

Indeed select a field $Z$ with $B(Z,N^2 Z)\ne0$, possible since $BN^2$ is symmetric nonzero. After changing signs of both functions if necessary, normalize this pairing to one by rescaling $Z$. Put $Y=NZ$, $X=N^2 Z$. Then $B(X,X)=B(X,Y)=0$ and $B(X,Z)=B(Y,Y)=1$. Replacing $Z$ by $Z+aY+bX$ and updating $Y,X$ changes $B(Y,Z)$ by $2a$, so choose $a$ to set that pairing to zero. Then choose $b$ to set $B(Z,Z)=0$ since its coefficient is two. All choices are smooth locally and the stated forms follow from $C=BN$.

For $j\ge2$ write $G_j=D^jG$ and $C_j=D^jF-tD^jG$, so $C_2=C$. These are tensor fields with

$$
D_U C_j=C_{j+1}(U,\cdot)-U(t)G_j
$$

in the fixed affine coordinates. Denote by $(D_U X)^z$ the component along $Z$ in the moving frame, and similarly for the other components. Put $h=X(t)$.

Differentiation of $C(X,X)=0$ gives $C_3(U,X,X)=0$ for every $U$, since $CX=0$ and $B(X,X)=0$. Differentiating $B(X,X)=0$ and $C(X,Y)=0$ gives

$$
(D_U X)^z=-G_3(U,X,X)/2,\qquad
C_3(U,X,Y)=G_3(U,X,X)/2.
$$

Taking $U=X$ proves $G_3(X,X,X)=0$, so $(D_X X)^z=0$. Differentiation of $C(X,Z)=0$ along $X$ gives $(D_X X)^y=h$. If $h$ vanishes identically, $D_X X$ is everywhere parallel to $X$. As before the unit field gives straight lines on which both functions are affine. Otherwise fix a point with $h\ne0$.

For the next identities put $g=G_3(X,X,Y)$. The preceding equations give $C_3(X,Y,Y)=g/2$. Differentiating $C(Y,Y)=0$ and $B(X,Y)=0$ along $X$ gives

$$
g/2-h+2(D_X Y)^z=0,\qquad
g+h+(D_X Y)^z=0.
$$

Thus $g=-2h$ and $C_3(X,Y,Y)=-h$. Using power notation for repeated arguments, differentiation of $G_3(X^3)=0$ along $X$ gives

$$
G_4(X^4)=-3G_3(X,X,D_X X)=6h^2.
$$

Differentiating $C_3(X^3)=0$ in every direction gives $C_4(U,X^3)=0$ since $G_3(X^3)=0$ and $C_3(U,X,X)=0$. Finally differentiate $C_4(X^4)=0$ along $X$ to get

$$
C_5(X^5)=hG_4(X^4)=6h^3.
$$

### The weighted limit

Translate the chosen point to zero, subtract affine tangent functions and freeze the frame, $h$ and $t$ at their values there. In the fixed input plane spanned by $X,Y$, take

$$
p=\varepsilon x X+\varepsilon^2 h y Y.
$$

The Taylor identities above give, with convergence in $C^1$ on compact subsets of the $(x,y)$ plane,

$$
\begin{aligned}
\frac{G(p)}{\varepsilon^4 h^2}&\longrightarrow
P(x,y)=y^2/2-x^2 y+x^4/4,\\
\frac{(F-tG)(p)}{\varepsilon^5 h^3}&\longrightarrow
Q(x,y)=-xy^2/2+x^5/20.
\end{aligned}
$$

For example the mixed cubic coefficient for the first limit is $G_3(X,X,Y)/(2h)=-1$, and the second limit has no $x^3 y$ term since $C_4(Y,X^3)=0$. Taylor's formula with integral remainder gives smooth extension in $\varepsilon$ after division because all terms of lower weight vanish.

Consider the two affine fitting equations $P+y=1/100$ and $Q=0$. There are at least six transverse solutions with $x\ne0$. Indeed $Q=0$ then gives $y=\sigma u/\sqrt{10}$ for $u=x^2>0$ and $\sigma=\pm1$. The first equation becomes

$$
(3/10-\sigma/\sqrt{10})u^2+\sigma u/\sqrt{10}-1/100=0.
$$

For $\sigma=1$ the leading coefficient is negative, the value at zero is negative and the value at one is positive, giving two distinct positive roots. For $\sigma=-1$ the leading coefficient is positive with negative constant, giving one simple positive root. Each produces two values of $x$. These intersections are transverse since $Q_y=-xy\ne0$, $du/dx\ne0$ and the three roots are simple.

The six solutions persist by the implicit function theorem with the rescaled functions in place of $P,Q$, for small positive $\varepsilon$. They impose precisely that $F-tG=0$ and $G=\varepsilon^4 h^2(1/100-y)$ at six distinct points of the fixed input plane, after subtraction of affine tangents. These are affine conditions in the plane coordinates. Their lifts are therefore coplanar. This resolves the last case and proves the theorem.
