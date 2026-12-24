# Recovering affine dependencies from middle stresses with arbitrary fixed rays

Research draft. Proposed proof, pending external review. Strengthens the natural radial case from dimension four to all even dimensions. The general-coordinate result for homology spheres is treated in [the stress note](STRESSES.md). Here we instead use the real Hodge–Riemann relations and must allow nonsemisimple operators.

**Theorem.** Let $d=2s\ge4$ and let $p_1,\ldots,p_n$ be the vertices of **any** simplicial convex $d$-polytope containing the origin in its interior. Suppose its boundary $\Delta$ has no missing face of dimension greater than $s$. For generic positive $c_i$ near $1$, the affine $s$-stresses of the rescaled vertices $p_i/c_i$ determine the configuration up to affine equivalence: the partial derivatives of order $s-1$ of those stresses span all affine dependencies. More precisely, the conclusion holds off a proper algebraic subset of the radial parameters, wherever the rescaled points retain this boundary. The rays may be prescribed from the outset, with no genericity assumption on them.

This is a restricted result on [Murai–Novik–Zheng, Conjecture 1.2](https://arxiv.org/pdf/2306.09816#page=2), at the boundary $d=2s$ not treated by their Theorem 3.1. For $s=2$ the generally positioned case is [Cruickshank–Jackson–Tanigawa, Theorem 8.4](https://arxiv.org/pdf/2204.02503#page=44). In particular our theorem does **not** prove Kalai's conjecture for arbitrary natural realizations of prime simplicial four-polytopes. It does not assume the false general all-derivative statement for $d=2s$ (see [Novik–Zheng, §6](https://arxiv.org/pdf/2604.16905#page=18)).

## 1. Fixed fan, variable last form

Let $A=\mathbb R[\Delta]/(\theta_1,\ldots,\theta_d)$, where the parameter rows have columns $p_i$, and write $T=A_1$, $R=A_{s-1}$. These are parameters since the columns on every facet are independent. The algebra is Artinian Gorenstein of socle degree $d$, with a fixed socle identification $\deg$. Its ideal in $\operatorname{Sym} T$ is generated in degrees at most $s+1$ by the missing-face bound after eliminating the linear parameters.

For $\ell=\sum_i c_i X_i$ over $K=\mathbb R(c_i)$, with independent indeterminates $c_i$, extend all spaces to $K$. We need:
$$
 \ell^2:R\to A_{s+1}\ \text{is an isomorphism},\qquad
 b\in A_s,\ \ell b=0,\ \deg(b^2)=0\ \Longrightarrow\ b=0. \tag{1}
$$
At $c_i=1$ and in a real neighborhood these follow from hard Lefschetz and the Hodge–Riemann relations on the simplicial normal fan of the polar polytope (McMullen–Timorin; see [Karu, Theorems 0.1–0.2 and §2.1](https://arxiv.org/pdf/math/0112087#page=2)). Indeed the piecewise polynomial algebra on the fan is the face ring, with the functions linear on each cone and taking value $\delta_{ij}$ at the generators $p_j$ for the variables $X_i$. Global linear functions are the parameter rows. The sum of these variables is the strictly convex support function of the polar, and strict convexity on the given fan persists locally. In the grading here, degree $s$ is the middle and $\ker(\ell:A_s\to A_{s+1})$ is primitive, with a definite pairing. Thus (1) holds over $K$: the determinant is not identically zero, and a nonzero rational-function witness against the second statement could be specialized in the real neighborhood keeping a nonzero entry and avoiding all poles.

Define
$$
 H(a,b)=\deg(\ell^2 ab)\quad(a,b\in R),\qquad
 \ell^2 M_t a=\ell t a\quad(t\in T).
$$
The pairing $H$ is nondegenerate and every $M_t$ self-adjoint for it. Take $x\in T$ with $xR\subseteq\ell R$, and put $J=M_x$. We claim $x\in K\ell$. By (1),
$$
 \ell J a=x a,\qquad [J,M_t]=0\quad(t\in T).                \tag{2}
$$
Indeed both orders of the product of operators pair against $b$ to give $\deg(txab)$. In fixed real bases, differentiate the first identity allowing $x$ to vary rationally. For each coordinate derivative $D$ in $\ell$ (that is, in the $c_i$), multiplication by $\ell$ gives
$$
 DJ=M_{Dx}-M_{D\ell}J,\qquad [DJ,J]=0.                      \tag{3}
$$

## 2. Generalized eigenspaces

We first show $J$ has just one eigenvalue. Pass temporarily to a finite splitting field, where the derivations extend by separability. The projectors onto generalized eigenspaces along the others are polynomials in $J$, by the relatively prime primary factors. Each such projector $P$ is self-adjoint and commutes with all $M_t$. By (3), $DJ$ commutes with $P$. Differentiating $[P,J]=0$ therefore gives $[DP,J]=0$, so $DP$ commutes with $P$ itself. Differentiating $P^2=P$ now yields $DP=0$.

For constant $t,a,b$ we have $\deg(\ell t(Pa)b)=\deg(\ell t a(Pb))$ by self-adjointness and commutation. Differentiating for all $D$ and extending by linearity gives this with $\ell t$ replaced by any element of $A_2$. Hence $\deg((Pa)buv)$ as a function of the $2s$ linear factors in $a,b,u,v$ is fully symmetric: all factors outside $a$ are interchangeable, and the same holds outside $b$ by moving $P$. The two free factors allow all transpositions. Since $s+1$ slots are outside $a$, every generating relation can be placed there by symmetry. Thus the functional factors through $A_{2s}$. It must be a multiple of degree, so perfect pairing makes $P$ scalar. This proves the assertion about eigenvalues.

## 3. The last nilpotent image

The sole eigenvalue is in $K$ by normalized trace. Subtract its multiple of $\ell$ from $x$, thus subtracting the scalar operator from $J$. We still have (2)–(3) over $K$, and now $J$ is nilpotent. Suppose $J^{r+1}=0$, $J^r\ne0$ for some $r\ge1$. Put $N=J^r$ and $W=NR$. Then $N^2=0$ and
$$
 N(DN)=0,                                                   \tag{4}
$$
because $DN=rJ^{r-1}DJ$ by (3) and $J^r DJ=0$ by differentiating $J^{r+1}=0$ in characteristic zero.

For constant $a,b\in R$, $t\in T$,
$$
 \deg\big(\ell t (Na)(Nb)\big)=H(M_t Na,Nb)=0.
$$
Here $N$ is self-adjoint, squares to zero and commutes with $M_t$. Differentiate this degree expression. Both terms with $DN$ vanish: for instance $H(M_t(DN)a,Nb)=H(N M_t(DN)a,b)=0$ by (4). It follows by linearity that
$$
 \deg(z t w w')=0\qquad(z,t\in T,\ w,w'\in W).             \tag{5}
$$
Moreover $W$ is totally isotropic for $H$ and invariant under every $M_z$.

For $w\in W$, $z\in T$ put $b=z w-\ell M_z w$. Then $\ell b=0$ by definition. Its square has zero degree: $\deg(z^2w^2)=0$ by (5), $\deg(\ell^2(M_z w)^2)=0$ by isotropy, and the cross term has the latter degree since $\ell zw=\ell^2 M_z w$. By the **primitive** assertion in (1),
$$
 z w=\ell M_z w\qquad(w\in W,\ z\in T).                    \tag{6}
$$
This step precedes any further extension of scalars.

On $W$ all the $M_z$ commute with each other: $\ell^2 M_t M_z w=t z w$ by (6). Their restrictions have a common nonzero eigenvector $w$ over an algebraic closure, by successively restricting to eigenspaces for a basis of $T$. There is a linear functional $\varphi$ with $M_z w=\varphi(z)w$, and $\varphi(\ell)=1$. By (6),
$$
 \deg(w z_1\cdots z_{s+1})
   =\deg(w\ell^{s+1})\prod_{j=1}^{s+1}\varphi(z_j).
$$
The constant factor cannot vanish by generation in degree one and perfect pairing. Thus every set of at most $s+1$ vertices on which $\varphi(X_i)\ne0$ is a face (repeat letters as necessary). By the missing-face bound the full nonzero support is a face. But $\sum_i\varphi(X_i)p_i=0$ by the parameters, impossible on a face. This contradiction excludes a nonzero nilpotent part.

Consequently the original $J$ is scalar. By (2) some $x-\lambda\ell$ annihilates $R$, hence all of $A_{2s-1}$ by generation, so $x=\lambda\ell$.

## 4. Stress interpretation

Put $B=A/(\ell)$. We have proved injectivity of $B_1\to\operatorname{Hom}(B_{s-1},B_s)$ by multiplication. Rescaling to variables $Y_i=c_i X_i$ changes the parameter columns to $p_i/c_i$ and $\ell$ to $\sum_i Y_i$. The graded dual spaces are the affine stress spaces in these coordinates, with monomial multiplication dual to the corresponding differential operators. Thus dualizing the injection gives exactly the derivative span asserted; see [the stress note](STRESSES.md), §4, for the full identification. This is a rank assertion over $K$, so holds off a proper algebraic subset of the radial parameters by specialization. Finally the affine dependencies of a full-dimensional labeled configuration determine its affine equivalence class by taking the annihilator to recover the row span of the augmented coordinate matrix.
