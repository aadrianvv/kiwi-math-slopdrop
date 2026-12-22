# The Betke–Weil reverse mixed-volume conjecture in dimension three

Let \(V_n\) denote mixed volume normalized by \(V_n(K,\ldots,K)=\operatorname{vol}_n(K)\), and let \(V_j\) be the intrinsic volumes normalized by the Steiner coefficients \(\kappa_{n-j}V_j\). Write \(E_K=\operatorname{span}(K-K)\). We prove that for arbitrary nonempty compact convex sets \(K_1,K_2,K_3\) in \(\mathbb R^3\),
\[
                       6V_3(K_1,K_2,K_3)\le\prod_{i=1}^{3}V_1(K_i). \tag{1}
\]
If all three widths are positive, equality holds precisely for three nondegenerate segments with pairwise orthogonal directions. This supplies the remaining case of the Betke–Weil conjecture in dimension three: the \((1,2)\) multiplicities are the [Böröczky–Hug reverse Minkowski inequality, Theorem 1.2](https://arxiv.org/pdf/1909.00782#page=2), and the single-body case is an identity.

More generally, in dimension \(n\ge3\), let \(Z_1,\ldots,Z_m\) be arbitrary zonoids, \(\alpha_j\ge1\) and \(\sum_j\alpha_j=n-3\) (allow the empty list). The three singleton arguments below may all be arbitrary:
\[
 \frac{n!}{\prod_{j=1}^m\alpha_j!}\,
   V_n(K_1,K_2,K_3,Z_1[\alpha_1],\ldots,Z_m[\alpha_m])
                   \le \prod_{i=1}^3 V_1(K_i)\prod_{j=1}^m V_{\alpha_j}(Z_j). \tag{2}
\]
When the right-hand side is positive, equality holds if and only if all direction spaces are pairwise orthogonal and their dimensions equal the corresponding multiplicities (one for the \(K_i\)). In either statement, if the right-hand side is zero then both sides vanish.

**Scope and priority.** The original [Betke–Weil 1991, §6](https://doi.org/10.1007/BF01246750) suggests the inequality in a less explicit form; the exact arbitrary-body statement is [Böröczky–Hug, Conjecture 1.1](https://arxiv.org/pdf/2106.13143#page=2). Their Theorems 1.3 and 1.5 cover arbitrary multiplicities for zonoids and cases with one or two arbitrary bodies, in the latter case one arbitrary singleton, but do not cover three arbitrary bodies. The crucial input is the earlier companion [Hug–Schneider with two arbitrary arguments and ball slots](../s0114-hug-schneider-two-arbitrary-mixed-volume/PROOF.md), Theorem A. The width–circumradius comparison is due to Linhart, with equality and sharp stability recorded in [Böröczky–Hug, Theorem 1.4](https://arxiv.org/pdf/1909.00782#page=3). Searches did not locate the full dimension-three case or (2) in prior work. We do not infer the conjecture with four or more arbitrary arguments, nor a sharp separate ball-background improvement with three arbitrary arguments.

## 1. The dimension-three reduction

For \(K,L\subset\mathbb R^3\), the two-arbitrary companion gives
\[
                        V_3(B^3,K,L)\le \frac13 V_1(K)V_1(L). \tag{3}
\]
The sharp constant is \(\kappa_1/(3\cdot2)=1/3\), so orthogonal unit segments give equality in (3). Recall the Gaussian mechanism: with standard Gaussian \(G\) and homogeneous support functions \(f,g\), the spherical mixed area formula and integration by parts give
\[
 \begin{split}
 V_1(K)&=\sqrt{2\pi}\,\mathbb E f(G),\\
 V_3(B^3,K,L)&=\frac{\kappa_3}{2}
                  \big(\mathbb E f(G)g(G)-\mathbb E\nabla f(G)\!\cdot\!\nabla g(G)\big).
 \end{split}
\]
For \(F(t)=\mathbb E[f(G)g(tG+\sqrt{1-t^2}G')]\), with \(G'\) independent, two Gaussian differentiations give \(F''(t)\ge0\), since the individual Hessians are positive semidefinite; justify first by Euclidean mollification and then bounded-gradient approximation. Also \(F'_-(1)=\mathbb E\nabla f(G)\cdot\nabla g(G)\). Convexity yields \(F(1)-F'_-(1)\le F(0)=\mathbb Ef(G)\mathbb Eg(G)\), which gives (3) since \(\kappa_3=4\pi/3\).

Independently, let \(R(K)\) be the circumradius of a nonempty compact convex set. Linhart's theorem gives \(2R(K)\le V_1(K)\), with equality only for a segment if \(R(K)>0\). One short proof of the inequality is to center a smallest ball at zero and pick circumcontact points \(x_\nu\) with weights \(\lambda_\nu\ge0\), \(\sum_\nu\lambda_\nu=1\), \(\sum_\nu\lambda_\nu x_\nu=0\). Such weights exist because otherwise a strict separation of the contact points would permit shifting the center and shrinking the ball. In any direction the zero-mean finite random variable taking values \(z_\nu=\langle u,x_\nu\rangle\) with these weights and range \([-a,b]\) satisfies
\[
        \sum_\nu\lambda_\nu |z_\nu|\le \frac{2ab}{a+b}\le\frac{a+b}{2}.
\]
Indeed the chord of the absolute-value function at the two endpoints bounds it above, and \(4ab\le(a+b)^2\); the zero-range case is immediate. Therefore \(w_K(u)\ge2\sum_\nu\lambda_\nu|\langle u,x_\nu\rangle|\). Averaging directions and comparing with a segment of length \(2R(K)\) gives the bound. The equality characterization is the cited Linhart–Böröczky–Hug theorem.

Translate \(K_1\) into its circumball and use monotonicity of mixed volume, (3), and Linhart's comparison in this order:
\[
 6V_3(K_1,K_2,K_3)\le 6R(K_1)V_3(B^3,K_2,K_3)
       \le 2R(K_1)V_1(K_2)V_1(K_3)
       \le \prod_i V_1(K_i).
\]
In the positive equality case, applying this same chain cyclically forces \(V_1(K_i)=2R(K_i)\) for every \(i\), so each body is a segment. Their mixed volume multiplied by \(3!\) is the absolute determinant of their displacement vectors. Hadamard gives equality only for mutual orthogonality, which is also sufficient.

## 2. Passing from dimension three to repeated zonoid slots

As usual translate each zonoid to its center and express it as a Minkowski integral of unit segments over a finite generating measure \(\mu_j\) (twice the measure in the convention \(h_Z(u)=\int |\langle u,v\rangle|\,d\rho(v)\)). This includes a point by the zero measure. Select its \(\alpha_j\) unit vectors in each block. Let \(W\) be the Euclidean exterior-product norm of all selected vectors and \(W_j\) the norm within block \(j\). If \(W=0\) the corresponding mixed volume is zero. Otherwise let \(P\) project orthogonally to the three-dimensional complement of the full selected span. The standard iterated segment-extrusion formula gives
\[
 n! V_n(K_1,K_2,K_3,\text{selected segments})
     =3! W V_3(PK_1,PK_2,PK_3)
     \le W\prod_i V_1(PK_i)
     \le \left(\prod_j W_j\right)\left(\prod_i V_1(K_i)\right).
\]
The first formula follows by taking mixed coefficients in the Fubini identity for adding one segment, then iterating; successive projected segment lengths form the full exterior product. The inequalities use (1), monotonicity of intrinsic width under orthogonal projection, and \(W\le\prod_j W_j\). For each block \(\int W_j\,d\mu_j^{\otimes\alpha_j}=\alpha_j!V_{\alpha_j}(Z_j)\), by inserting that block alone and comparing the coefficient with the remaining ball slots in the Steiner formula. Integrating gives (2).

If the right-hand side is positive, equality of integrals forces equality on every selection of block-independent tuples in the generating supports, by continuity and positive mass of every relative open product. Such tuples exist in each block, and any given support direction can be extended to one: the support spans \(E_{Z_j}\), of dimension at least \(\alpha_j\). For each such choice equality in the full wedge inequality forces the block spans to be mutually orthogonal, so the \(E_{Z_j}\) are mutually orthogonal as well. Equality of each width after projection forces \(E_{K_i}\subset\operatorname{ran}P\). For completeness, if \(G\) is standard Gaussian, equality in \(\mathbb E h_K(PG)\le\mathbb E h_K(G)\) implies that for almost every fixed \(PG=x\), the restriction \(y\mapsto h_K(x+y)\) to the omitted subspace is affine: its gap from a supporting affine function at \(y=0\) is continuous, nonnegative, and has zero integral against a full-support Gaussian. Letting \(y=\pm t u\) and \(t\to\infty\) gives \(h_K(u)+h_K(-u)=0\) for each omitted direction \(u\). Varying the independent tuples shows that every \(E_{K_i}\) is orthogonal to every \(E_{Z_j}\). Equality in (1), and the absence of projection loss, give three pairwise orthogonal segment directions \(E_{K_i}\). The dimensions of these spaces and the zonoid spaces now add to at least \(n\), and orthogonality makes the sum at most \(n\); hence every dimension equals its multiplicity. Conversely these exact dimensions and mutual orthogonality give equality in the product volume, or in each of the above integrated pointwise inequalities.
