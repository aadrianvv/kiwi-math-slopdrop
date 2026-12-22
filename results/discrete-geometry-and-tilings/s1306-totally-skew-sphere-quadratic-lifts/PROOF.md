# Orthogonal quadratic lifts of totally skew spheres

A smooth embedding \(F:M\hookrightarrow\mathbb R^N\) is *totally skew* if the affine tangent spaces at every two distinct points are disjoint and their direction spaces have zero intersection. Let \(N(M)\) be the least such dimension.

**Theorem.** Let \(A:\operatorname{Sym}(\mathbb R^{d+1})\to\mathbb R^m\) be linear, and \(q(x)=A(xx^{\mathsf T})\). Then
\[
  x\in S^d\longmapsto (x,q(x))\in\mathbb R^{d+1+m}
\]
is totally skew if and only if \(q\) descends to an injective map \(\mathbb{RP}^d\to\mathbb R^m\). When injective, the descended quadratic map is also an immersion. In particular, \(N(S^d)\le 3d+1\) for every \(d\ge1\). In dimension two the explicit map
\[
    (x,y,z)\longmapsto (x,y,z,x^2-y^2,xy,xz,yz)
\tag{1}
\]
is totally skew in \(\mathbb R^7\). Thus \(6\le N(S^2)\le7\), narrowing Ghomi–Tabachnikov's \(6\le N(S^2)\le8\) and the sphere part of Baralić–Prvulović–Stojanović–Vrećica–Živaljević Problem 16. This does **not** rule out arbitrary embeddings in \(\mathbb R^6\), and does not compute \(N(\mathbb{RP}^2)\). The quadratic-lift construction, and separately the rotation-equivariant class, require seven dimensions for \(S^2\).

## 1. The exact quadratic criterion

Write \(a\odot b=(ab^{\mathsf T}+ba^{\mathsf T})/2\) and \(B(a,b)=A(a\odot b)\). If \(a,b\ne0\) and \(a\perp b\), then \(a\odot b\) is a nonzero rank-two traceless symmetric matrix. Conversely every nonzero rank-two traceless symmetric matrix has eigenvalues \(\lambda,-\lambda\), and is \(a\odot b\) for suitable nonzero orthogonal \(a,b\), by taking sums and differences of corresponding unit eigenvectors. Such matrices are also exactly the nonzero scalar multiples of differences \(xx^{\mathsf T}-yy^{\mathsf T}\) for unit \(x,y\). Therefore all three conditions are equivalent: the descended \(q\) is injective; the kernel of \(A\) contains no nonzero rank-two traceless matrix; \(B(a,b)\ne0\) for every pair of nonzero orthogonal \(a,b\). The same condition gives \(dq_x(u)=2B(x,u)\ne0\) for \(u\ne0\) tangent to \(S^d\), hence immersion of the quotient.

Assume the condition and let \(x,y\) be distinct unit vectors. If the tangent direction spaces of \(F\) at \(x,y\) intersect nontrivially, a common vector has the same nonzero first coordinate \(w\in x^\perp\cap y^\perp\). Equality in the last coordinates gives \(B(x-y,w)=0\), despite \(x-y\perp w\), a contradiction. If the affine tangent spaces intersect, then for some \(u\in x^\perp,v\in y^\perp\),
\[
 F(y)-F(x)=dF_x(u)+dF_y(v).
\]
Put \(h=y-x\) and \(w=u-v\). The first coordinates give \(h=u+v\). Also \(u\cdot h=u\cdot y=h\cdot y=|h|^2/2\), so \(w\cdot h=0\). The last coordinates give
\[
  B(h,x+y)=2B(x,u)+2B(y,v)=2B(h,y-u),
\]
hence \(B(h,2u-h)=B(h,w)=0\). Thus \(w=0\), and \(u=v=h/2\), incompatible with \(u\perp x\) because \(x\cdot y<1\). Conversely, a nonzero orthogonal pair with \(B(a,b)=0\) causes a common tangent direction \((b,0)\) at the two antipodal points \(\pm a/|a|\). This proves the equivalence, including necessity from tangent directions alone.

## 2. The concrete and all-dimensional constructions

For (1), the kernel of \(A\) restricted to the traceless symmetric \(3\times3\) matrices is precisely the line spanned by \(\operatorname{diag}(1,1,-2)\). Every nonzero matrix in that line has full rank. Conversely if \(m\le3\), the restriction of \(A\) to that five-dimensional traceless space has kernel dimension at least two. On the circle in any two-dimensional kernel subspace the determinant is an odd continuous function, so vanishes somewhere. A nonzero real traceless symmetric matrix of rank at most two necessarily has rank two. This proves optimality **within** the quadratic-lift class.

In any dimension, fix an isometry \(x\mapsto P_x\) from \(\mathbb R^{d+1}\) to the real polynomials of degree at most \(d\), using the inner product \(\langle P,Q\rangle=\int_{-1}^1 P(t)Q(t)\,dt\). For \(B(x,y)\), take the nonconstant coefficients of \(P_xP_y\), a vector of length \(2d\). If \(x\perp y\) and those coefficients vanish, the product is constant and has zero integral; thus it is identically zero, which forces one factor to vanish. This is an explicit \(\mathbb R^{3d+1}\) construction in all dimensions. For even \(d\) it saves one compared with the general \(\mathbb R^{3d+2}\) bound of Ghomi–Tabachnikov; for odd \(d\) their complex-multiplication construction already gave \(\mathbb R^{3d+1}\).

## 3. Further exact scope boundaries in dimension two

**No affine projection of a seven-dimensional quadratic lift.** Let one of the totally skew lifts above have \(d=2,m=4\). Its vertical linear map on traceless symmetric matrices has rank four (by the determinant argument) and kernel spanned by a nonsingular matrix \(D\). For every \(M\in\mathbb R^4\), choose a traceless preimage \(T\). The real cubic \(\det(T+tD)\) has a root. At a root the matrix is either zero or equals \(x\odot w\) with \(|x|=1,w\perp x\). Thus every \(M\) is \(B(x,w)\) of this form (zero can use any \(x\) and \(w=0\)). For this \(x\), the five-dimensional span of the two tangent direction spaces and the chord at \(x,-x\) contains \((0,M)\) by taking opposite tangent input vectors proportional to \(w\); it also contains every \((a,0)\) by taking equal tangent inputs for the \(x^\perp\) part and the chord for the \(x\) part. Thus **any** nonzero kernel direction \((a,M)\) for an affine linear projection to \(\mathbb R^6\) is bad at some antipodal pair. This is not an obstruction to unrelated embeddings.

**Sharp equivariant dimension.** Give \(S^2\) its usual rotations about a fixed axis, and the target any continuous linear \(SO(2)\)-action (an affine action can be translated to fix the averaged origin). The distinct images of the poles require at least one fixed target direction. The tangent spaces at both poles are copies of the real weight-one representation, and no parallel tangents requires their images to form a four-dimensional direct sum in the weight-one isotypic space. In dimension at most six these two requirements leave at most one dimension, so no other nontrivial weight can occur. At a nonpole the nonzero orbit tangent maps into the weight-one space, since its fixed-direction projection is constant along the orbit. At the opposite azimuth the image orbit tangent is its negative, because the half turn acts by \(-I\) on the weight-one space. These are parallel tangents at different points. Formula (1) is equivariant (weights zero, one, one and two), so seven is exact in this class.

## Sources and priority limits

- [Ghomi and Tabachnikov, *Totally skew embeddings of manifolds* (Math. Z. 258, 2008), Theorem 1.1, Theorem 1.2, Corollaries 1.3 and 1.6, and §3](https://link.springer.com/content/pdf/10.1007/s00209-007-0182-8.pdf#page=2). Their sphere construction assumes nonsingularity of \(B\) on **all** pairs of nonzero vectors. The criterion here weakens precisely that assumption to **orthogonal** pairs, which is both necessary and sufficient in this lift model. Their closed-manifold lower bound gives \(N(S^2)\ge6\). Neither the seven-dimensional sphere lift nor an arbitrary six-dimensional obstruction is asserted here to follow from their nonsingular construction.
- [Baralić, Prvulović, Stojanović, Vrećica and Živaljević, *Topological obstructions to totally skew embeddings* (Trans. AMS 364, 2012), Problem 16](https://arxiv.org/pdf/1005.3709#page=14) asks for the exact values for \(S^2,\mathbb{RP}^2\); earlier paper §1 explicitly predicts \(N(S^2)\) is seven or eight, but did not rule out six. 
- [Norfolk, *A Local Condition for Totally Skew Embeddings* (2024), Theorem 3.1 and Corollaries 3.1.1–2](https://arxiv.org/pdf/2410.20467#page=7) concerns local discs and uses a nonsingular second fundamental form, not the closed sphere lift here. [Harrison, *Introducing totally nonparallel immersions* (Adv. Math. 374, 2020)](https://arxiv.org/abs/1907.11312) addresses the weaker nonparallel condition for general manifolds. Distinguish these scopes.
- Quadratic measurements and the low-rank kernel formulation are established in generalized phase retrieval, e.g. [Wang–Xu (2019), §§1–2](https://arxiv.org/abs/1605.08034). Fixing the vector norm reduces the difference matrices to the traceless rank-two cone. The transfer from normalized quadratic measurements to both affine and directional tangent skewness is the claim here, not priority for the low-rank cone description or ordinary quadratic projective embeddings.
- Focused searches for the exact \(S^2\to\mathbb R^7\) statement, orthogonal bilinear lifts, arXiv/Hexagon/aiXiv/lefttosolve, and Kiwi/Cinna/OpenAI indexed repositories did not locate the same theorem. This is a scoped search, not a proof of bibliographic priority.
