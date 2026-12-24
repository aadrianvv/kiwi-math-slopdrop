# Recovering every prime simplicial four-polytope from its affine stresses

Research draft. Proposed proof, pending external review.

**Theorem.** Let $p_1,\ldots,p_n$ be the vertices of any convex simplicial four-polytope $P$ with no missing tetrahedron. Let $G$ be its graph and $\mathcal S$ the space of real symmetric $n\times n$ matrices supported on the diagonal and edges of $G$, annihilating the all-ones vector and the coordinate rows of $P$. Then
$$
 \bigcap_{S\in\mathcal S}\ker S
 =\operatorname{span}_{\mathbb R}\{\mathbf1,\text{ the four coordinate rows of }P\}.
 \tag{1}
$$
There is no genericity requirement.

These matrices are the affine $2$-stresses: from edge weights the diagonals are determined by the zero row sums, and annihilation of the coordinates is equilibrium. Thus (1) recovers the row space of the augmented configuration, hence the labeled polytope up to affine equivalence. This is the remaining dimension in [Kalai's conjecture as recorded in Murai–Novik–Zheng, Conjecture 1.1](https://arxiv.org/pdf/2306.09816#page=2); that paper proves the assertion in dimensions at least five. For generic positions in dimension four see [Cruickshank–Jackson–Tanigawa, Theorem 8.4](https://arxiv.org/pdf/2204.02503#page=44); the distinction between generic and natural positions is explicit in [Novik–Zheng, discussion of Conjecture 6.7](https://arxiv.org/pdf/2604.16905#page=17). We do not assert the general higher-order stress conjecture.

**Plan.** Hodge–Riemann gives a positive Gram stress for a defect of multiplication. This makes the common kernel into a split algebra after taking out four linear coordinates. Moving the interior origin, not the polytope, lifts its products to quadrics on a single larger configuration. These quadrics give a variety of minimal degree mapping finitely to projective four-space, unramified over the real interior. The graph and its stars rule out both the reducible and irreducible possibilities for a nontrivial lift.

## 1. Hodge forms and multiplication

Write $V=\mathbb R^n$ as the space of linear forms with basis $X_v$ indexed by the vertices, put $\ell=\sum_v X_v$, and let $L$ be the left side of (1), viewed in $V$. For an arbitrary $o\in\operatorname{int}P$ put
$$
 \theta_j=\sum_v (p_v-o)_j X_v,\quad
 U_o=\langle\theta_1,\ldots,\theta_4\rangle,\quad
 R=\mathbb R[\partial P],\quad A=R/(U_o),\quad T=A_1.
$$
The degree-one images will usually keep their names. The rows $U_o$ lie in $L$, and the images $K=L/U_o\subset T$ are exactly
$$
 K=\{x\in T:xT\subseteq \ell T\}.                           \tag{2}
$$
Indeed symmetric forms from $\mathcal S$ are precisely the linear dual of $(A/(\ell))_2$, by evaluation on products. Both $L$ and the span of $U_o,\ell$ are independent of the interior origin.

We may assume $P$ is not a simplex, since otherwise the right side of (1) is all of $V$. Every missing face now has size at most three. A missing face on five vertices would give the boundary of a four-simplex as a full-dimensional closed subcomplex, necessarily the entire boundary by ridge connectivity. Larger missing faces are impossible, and size four is excluded by hypothesis.

The four parameter rows restrict to a basis on each facet. Since $R$ is Cohen–Macaulay they are a regular sequence. The algebra $A$ is Artinian Gorenstein of socle degree four. For a choice of top degree functional $\deg$ with positive orientation we use the following facts:
* $\ell^2:T\to A_3$ is invertible, and $H(a,b)=\deg(\ell^2ab)$ on $T$ has signature $(1,\dim T-1)$;
* on $D=\ker(\ell:A_2\to A_3)$ the pairing $\langle c,d\rangle=\deg(cd)$ is positive definite;
* for any vertex $v$, the form $\deg(\ell X_v a b)$ on $T$ has kernel exactly the span of $X_w$ for $w$ distinct from and nonadjacent to $v$.

The first two are hard Lefschetz and Hodge–Riemann on the simplicial normal fan of the polar of $P-o$, with $\ell$ the strictly convex support function (McMullen–Timorin; see [Karu, Theorems 0.1–0.2 and §2.1](https://arxiv.org/pdf/math/0112087#page=2), grading divided by two). Indeed $X_v$ are the piecewise linear functions taking the value $1$ on their own generator $p_v-o$ and $0$ on the others, modulo global linear functions. For the last fact restrict to the star of the ray $v$ and quotient by that ray. The resulting three-dimensional fan is the normal fan of the corresponding facet of the polar, with the restricted $\ell$ again strictly convex modulo linear functions. In the face ring of the star one eliminates $X_v$ by a parameter nonzero there; the other three parameters are those of the projected link. Thus on degree one the restriction is surjective with kernel spanned by the indicated nonneighbors. Multiplication by $X_v$ followed by $\deg$ factors through this restriction in degree three (it kills monomials outside the star), and gives a nonzero multiple of the link degree by evaluating on a facet containing $v$. Link hard Lefschetz now proves the kernel assertion.

Define $M_t:T\to T$ by
$$
 \ell^2 M_t a=\ell t a \qquad(t,a\in T).
$$
All these operators are self-adjoint for $H$. If $x\in K$ and $F=M_x$, then
$$
 \ell F a=xa,\qquad F\ell=x,\qquad [F,M_t]=0\quad(t\in T).
 \tag{3}
$$
For the first identity use (2) and injectivity of $\ell$ on $T$; for the last, either product paired against $b$ gives $\deg(xtab)$.

## 2. A Gram stress and the split algebra

For a nonedge $v w$ we have
$$
 X_v X_w=(F X_v)X_w=X_v(F X_w)=(F X_v)(F X_w)=0
 \quad\text{in }A_2.                                      \tag{4}
$$
In fact $X_v$ lies in $\ker M_{X_w}$ and so does $F X_v$ by (3). By §1 the latter is a linear combination of nonneighbors of $w$, all annihilated by $X_w$. This gives the middle vanishings by symmetry; the last follows because $F X_w$ kills each of those same nonneighbors by the middle vanishings.

For any $b\in T$, put
$$
 d_b(a)=(F a)b-a(F b).
$$
This belongs to $D$ by (3), and $d_b(\ell)=0$. Therefore the matrix
$$
 S^{(b)}_{vw}=\langle d_b(X_v),d_b(X_w)\rangle
$$
is positive semidefinite and belongs to $\mathcal S$: the parameter rows and $\ell$ are killed, and all terms at a nonedge vanish by (4). For $y\in K$ a lift lies in the common kernel, so $\langle d_b(y),d_b(y)\rangle=0$. By definiteness
$$
 (F y)b=y(F b)=\ell M_y F b\qquad\text{for every }b\in T.
$$
Consequently $Fy\in K$ and $M_{Fy}=M_y F$. Thus
$$
 \mathcal C=\{M_x:x\in K\}
$$
is a commutative unital algebra of operators, identified linearly with $K$ by evaluation at $\ell$.

Here is a useful exclusion over either the reals or the complex numbers:
$$
 y\in T,\qquad \dim yT=1\qquad\text{is impossible}.          \tag{5}
$$
Indeed perfect pairing makes the symmetric cubic $\deg(yabc)$ have flattening rank one, hence be a nonzero multiple of $\varphi(a)\varphi(b)\varphi(c)$ for some linear functional $\varphi$. This last implication follows by writing the cubic as $\varphi(a)B(b,c)$ and interchanging the slots. All subsets of size at most three in the support of $\varphi(X_v)$ must be faces by nonvanishing (repeat letters as needed). Thus the full support is a face by the missing-face bound. But $\sum_v\varphi(X_v)(p_v-o)=0$, impossible by independence on a face.

There are no nonzero nilpotents in $\mathcal C$. Otherwise it contains a nonzero square-zero operator $M_y$, whose image is totally isotropic for $H$ by self-adjointness and hence one-dimensional. Then $yT=\ell M_y T$ contradicts (5). So this finite-dimensional commutative real algebra is a product of fields $\mathbb R$ and $\mathbb C$ (the elementary structure theorem for reduced Artinian algebras). There is no complex factor. On complexifying, the primitive idempotent projections are self-adjoint for the complex bilinear extension of $H$, with pairwise orthogonal nondegenerate images. A conjugate pair of images of complex dimension $m$ together gives a real form of signature $(m,m)$: take a bilinear orthonormal basis in one and its conjugate in the other, and take real and imaginary parts. Thus $m=1$ by the real signature, again impossible by (5) applied over $\mathbb C$ to the corresponding idempotent.

Writing $r=\dim L-4$, it follows that $K$ has a basis $e_1,\ldots,e_r$ corresponding to the coordinate idempotents of $\mathbb R^r$. In $A$ we have
$$
 \ell=\sum_i e_i,\qquad e_i e_j=0\ (i\ne j),\qquad e_i^2=\ell e_i.
 \tag{6}
$$
The squares are independent by injectivity of $\ell$. All these assertions hold for **every** interior $o$.

## 3. Moving the origin lifts the quadrics

Let $J=\ker(\operatorname{Sym}^2 L\to R_2)$. This is fixed, before any parameters are removed. We claim that at each interior origin the restriction
$$
 J\longrightarrow\operatorname{Sym}^2(L/U_o)
 \quad\text{is an isomorphism onto}\quad
 \operatorname{span}\{e_i e_j:i<j\}.                         \tag{7}
$$
Here the products on the right are formal symmetric products. Containment follows from (6). If a quadric in the kernel is written $\sum_\alpha\theta_\alpha s_\alpha$ with $s_\alpha\in L$, this expression vanishes in $R_2$. The only first syzygies of a regular sequence are generated by the Koszul syzygies. In these degrees the coefficients of the syzygies are scalars, so the expression is already zero in $\operatorname{Sym}^2 L$. This proves injectivity.

For surjectivity fix an interior $o$ and allow it to vary in a neighborhood. We can choose the $e_i$ and their lifts $E_i\in L$ differentiably there. Indeed identify $T$ and $K$ in fixed complements of the changing parameter rows locally; the operators $M_x$ for fixed lifts $x\in L$ vary smoothly by linear algebra of constant rank (the graded quotients by the parameters have constant Hilbert function and $\ell^2$ is invertible as above). At the given point choose a fixed lift $x$ giving $r$ distinct eigenvalues, by (6). In a small neighborhood there is still one eigenvalue cluster at each of these, and at most $r$ eigenvalues since the algebra is split of dimension $r$. The spectral projectors onto the clusters vary smoothly, for example by contour integration of the resolvent. They are the coordinate projectors there, and evaluation at $\ell$ gives the required $e_i$.

For $i\ne j$, in $R_2$ write
$$
 E_i E_j=\sum_{\alpha=1}^4\theta_\alpha s_\alpha
 \qquad(s_\alpha\in V).
$$
Again take differentiable choices: the map on the right has constant rank by the regular sequence property. Differentiate in $o_\beta$ and pass to $A_2$ at the original origin. Since $\partial\theta_\alpha/\partial o_\beta=-\delta_{\alpha\beta}\ell$, we obtain
$$
 (\partial_\beta E_i)e_j+e_i(\partial_\beta E_j)=-\ell s_\beta.
$$
The derivatives belong to the fixed space $L$, so the left side belongs to $\ell K$ by (6). Thus $s_\beta$ maps into $K$ by injectivity of $\ell$, i.e. $s_\beta\in L$. This holds for all four indices in the same expression. The formal difference $E_i E_j-\sum\theta_\alpha s_\alpha$ therefore belongs to $J$ and lifts $e_i e_j$, proving (7).

## 4. The variety of the lift

Suppose for contradiction $r>1$. Work over $\mathbb C$ for this and the next section. Regard elements of $L$ as coordinates on the dual space, extending scalars tacitly. In $\mathbb P(L^*)=\mathbb P^{r+3}$ let
$$
 Z=\operatorname{Proj} C,\qquad C=\operatorname{Sym} L/(J),
$$
with $(J)$ the ideal generated by the quadrics. The vertex evaluations $q_v=[X_v^*|_L]$ span the ambient space since $L\subset V$. Every edge line $q_v q_w$ is contained in $Z$, because the quadrics vanish in the face ring. Write $p^{(j)}=\sum_v(p_v)_j X_v$. Projection $\pi$ by the five coordinates $p^{(1)},\ldots,p^{(4)},\ell$ sends $q_v$ to $[p_v:1]$.

Over any real $[o:1]$ in the interior, imposing $\theta_1=\cdots=\theta_4=0$ cuts out the $r$ reduced coordinate points of (7): the ideal is generated by all cross products in $r$ variables. Since $\ell=\sum e_i$, none is in the projection center. In particular the whole center is disjoint from $Z$ (it lies in this cutting plane).

More explicitly set $B=\mathbb C[p^{(1)},\ldots,p^{(4)},\ell]$ and complete these coordinates to a basis by $z_1,\ldots,z_{r-1}$. Modulo the five base coordinates every quadratic in the $z_i$ is zero in $C$: in (7) the extra relation $\sum e_i=0$ kills the squares too. Thus every product $z_i z_j$ reduces to terms of $z$-degree at most one with base coefficients. Repeated reduction shows that $C$ is generated over $B$ by $1,z_1,\ldots,z_{r-1}$. These are independent: at each base vector $(s o,s)$ with $s\ne0$ real and $o$ interior, the $r$ points of the affine fiber in the cone are affinely independent, since the $e_i$ coordinates are the $r$ coordinate vectors scaled by $s$. So any relation has all coefficients zero on a real open set, hence identically zero. The very same argument applied to a nilpotent, which vanishes on all these points, proves $C$ reduced. Hence
$$
 C\simeq B\oplus B(-1)^{r-1}\quad\text{as a graded module}.   \tag{8}
$$

In particular $Z$ is reduced and Cohen–Macaulay, of pure dimension four and degree $r$. Indeed the five base forms are a regular system of parameters by freeness; every component dominates the base since no nonzero element of $B$ can be a zero-divisor, and the Hilbert series is $(1+(r-1)t)/(1-t)^5$. Projection is finite flat. All points over the indicated real interior are smooth: the tangent kernel of the projection is the tangent space to a reduced zero-dimensional fiber, hence zero, and the local dimension is four.

The irreducible components are connected in codimension one. To see this, take a general projective line in the base. Its inverse image has only constant global regular functions, because by (8) the direct image of its structure sheaf on the line is $\mathcal O\oplus \mathcal O(-1)^{r-1}$ (restrict the free module, or use finite base change). It is therefore connected. If the components could be partitioned into two nonempty groups meeting only in dimension at most two, the general line would avoid the projected intersection while meeting the image of every component. This is impossible.

## 5. Minimal degree and graph gluing

We give the geometry argument to specify exactly the minimal-degree input used. We use the standard lower bound
$$
 \deg Y\ge \dim\langle Y\rangle-\dim Y+1
$$
for an irreducible projective variety, with projective span dimension; see [Eisenbud–Green–Hulek–Popescu, Theorem 1.4(a)](https://arxiv.org/pdf/math/0404517#page=6).

We will use a simple observation. If a projective linear space $D_0\subset Z$ consists of singular points, the vertices $p_v$ with $q_v\in D_0$ all lie in one proper face of $P$, or there are none. Indeed $\pi(D_0)$ is linear, since the center misses $Z$, and it misses the real interior by §4. Its intersection with the real affine chart is empty or a real affine subspace avoiding the interior. A separating hyperplane gives the assertion. The graph on the vertices outside any proper face is connected: use a linear objective minimized on the face, perturbed slightly to be distinct on all vertices while retaining all outside values above all face values; increasing edge paths lead to its unique maximum. And every vertex of a proper face has a neighbor outside it, since the face has at most four vertices and the minimum degree is at least four.

**Reducible case.** Order the components $Z_1,\ldots,Z_h$ along a spanning tree in the codimension-one intersection graph so that each after the first meets some previous one in dimension three. Let $U_i$ be the vector span of $Z_i$ and $d_i$ its degree. By the degree bound $\dim U_i\le d_i+4$. Each new vector span meets the sum of the previous ones in dimension at least four. Therefore
$$
 r+4=\dim\sum_i U_i\ \le\ \sum_i(d_i+4)-4(h-1)=r+4.
$$
Equality holds throughout. If $h>1$, the last span and the sum of the earlier spans are both proper and meet in a vector four-space. Its projectivization is a projective three-space entirely contained in the intersection of the last component with earlier ones: that intersection contains a three-dimensional closed subset of the three-space. Thus this three-space consists of singular points.

Delete the vertices of a proper face containing all vertices lifting into that intersection, as in the observation (or delete none if there are none). Every remaining vertex lifts exclusively to one of the two spans. No edge can cross between them because the whole edge line is in the union of the spans and is irreducible. Thus the remaining vertices lift to a single span by connectivity. Every deleted vertex has an edge to a remaining vertex, so also lifts to that span. This contradicts spanning the ambient space.

**Irreducible case.** The singular points, if any, form a linear space. Here are details avoiding the classification. For a singular point $q$, project from $q$. If the closure of the image still has dimension four, it spans $\mathbb P^{r+2}$ and has degree at least $r-1$. A general linear subspace of codimension four there cuts it in at least $r-1$ distinct points over which projection has nonempty finite fibers away from $q$ (use the dense open set of the generically finite projection in characteristic zero). Thus the corresponding codimension-four linear section of $Z$ through $q$ is finite and has at least $r-1$ points besides $q$. At $q$ it has length at least two, since the projective tangent dimension before cutting was at least five. This contradicts length $r$: the four cutting forms, completed by a linear form nonzero on the finite section, are a homogeneous system of parameters of the Cohen–Macaulay coordinate ring, so the section length is its degree.

Hence the projection drops dimension. The fibers away from $q$ are subsets of lines, so a dense set of points of $Z$ lies on whole lines of $Z$ through $q$, and by closure this holds for every point other than $q$. Thus $q$ is a cone vertex. Conversely every cone vertex is singular since $Z$ is nondegenerate and nonlinear and its tangent space at such a vertex contains the entire span. The cone vertices form a linear space: on the affine cone, the vectors whose translations by every scalar multiple preserve the cone are closed under linear combinations. This proves the assertion.

Again delete the vertices of a single proper face containing all vertices lifting to singular points, or delete none. At each remaining vertex $v$ the projective tangent space to $Z$ is a four-plane and contains the lifts of $v$ and all its neighbors, by the edge lines. For each edge $vw$ the closed stars' vertex sets have in common all vertices of two distinct facets containing that edge. Those vertices affinely span $\mathbb R^4$, because each facet spans a hyperplane and the two hyperplanes are distinct. Hence their lifts span at least a projective four-plane. For adjacent remaining vertices their tangent four-planes must therefore agree. Connectivity makes all these planes a single four-plane, which also contains the lift of every deleted vertex because each has a neighbor outside the face.

This again contradicts that the lifts span $\mathbb P^{r+3}$ for $r>1$. We conclude $r=1$, proving (1).