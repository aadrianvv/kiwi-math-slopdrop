# A tangent-cone formula for all local Crouzeix ratios

## 1. Statement and priority

In [Crouzeix, *Open problems on numerical range and functional calculus*, October 2006, p. 3](https://perso.univ-rennes1.fr/michel.crouzeix/publis/NopPb.pdf#page=3), the author asks whether the Crouzeix ratio $\psi(A)$ is continuous except at scalar matrices. [Malman–Mashreghi–O'Loughlin–Ransford, arXiv:2409.14127v1](https://arxiv.org/pdf/2409.14127#page=5), Proposition 2.3, already disproves this with a repeated boundary eigenvalue of a normal $3\times 3$ matrix. Their Theorems 3.1 and 4.1 give the dimension-drop upper bound at boundary eigenvalues and continuity when all boundary eigenvalues are simple. The new result below is an exact local formula in every finite dimension, not a new negative answer to the plain continuity question. It gives, among other things, a full continuity classification at normal matrices and continuity even with repeated eigenvalues at smooth numerical-range boundary points. Targeted searches for tangent cones, normal continuity classifications and subsequent Crouzeix work did not find this formula. The universal sharp bound $\psi\le2$ is separate and not needed here.

For any closed convex cone $C\subset\mathbb C$ containing zero and any finite-dimensional matrix $T$, set $E_C(T)=W(T)+C$, a closed convex set. If $U_C(T)=\operatorname{int}E_C(T)$ is nonempty, let $T_{\rm in}$ be the restriction to the reducing complement of the eigenblocks whose eigenvalues are in $\partial E_C(T)$. These eigenblocks do reduce: a supporting line to $E_C(T)$ at an eigenvalue also supports $W(T)$ there. On an eigenvector $x$ at $\lambda$, the corresponding positive real part of the rotated $T-\lambda I$ has zero quadratic form and annihilates $x$, so $(T^*-\bar\lambda I)x=0$. Consequently the full eigenspace reduces and the eigenvalue is semisimple. Distinct such eigenspaces are orthogonal. By construction every eigenvalue of $T_{\rm in}$ is in $U_C(T)$. Define
$$
 \Psi_C(T)=\max\left(1,\ \sup_{\substack{f\in H^\infty(U_C(T))\\ \|f\|_\infty\le1}}
             \|f(T_{\rm in})\|\right),\qquad
 \Gamma_m(C)=\sup_{T\in M_m(\mathbb C)}\Psi_C(T).
$$
An empty interior part contributes zero; when $E_C(T)$ has empty planar interior set $\Psi_C(T)=1$ (then $W(T)$ lies in a line and $T$ is normal). The definition never evaluates a merely bounded holomorphic function at a boundary eigenvalue. Always $\Psi_C(T)\le\psi(T)$: for an interior function compose with inward affine dilations about a point of $U_C(T)$, into $U_C(T)$ from the compact $W(T)$, approximate on $W(T)$ by polynomials, and pass on the interior spectrum. Thus the constants are finite by even the original Crouzeix bound. Also $\Gamma_1(C)=1$, and $\Gamma_j(C)\le\Gamma_m(C)$ for $j\le m$ by adding scalars in $W(T)$, which preserves $W(T)$ and the original interior blocks.

For $\lambda\in\sigma(A)\cap\partial W(A)$ put
$$
 C_\lambda=\overline{\{r(w-\lambda):r\ge0,\ w\in W(A)\}},
 \qquad m_\lambda=\dim\ker(A-\lambda I).
$$
The displayed set before closure is already a convex cone. Boundaries and interiors are taken in the plane even when the numerical range is a segment or a singleton.

**Theorem.** For every complex square matrix $A$,
$$
 \boxed{\displaystyle
  \limsup_{B\to A}\psi(B)=
  \max\left\{\psi(A),\ \max_{\lambda\in\sigma(A)\cap\partial W(A)}
                \Gamma_{m_\lambda}(C_\lambda)\right\}.} \tag{1}
$$
The second maximum is omitted when empty. If $C$ is a half-plane through zero then $\Gamma_m(C)=1$. For every proper closed convex cone $C$ other than a half-plane and $m\ge2$ one has $\Gamma_m(C)>1$.

In particular: **if $A$ is normal and its spectrum is not collinear, $\psi$ is continuous at $A$ exactly when each vertex of $\operatorname{conv}\sigma(A)$ has multiplicity one**. Repetitions at the interior of an edge or the interior of the polygon do not matter. If the normal spectrum is collinear (including scalar), continuity holds exactly for simple spectrum. For arbitrary $A$, as a direct consequence of (1), continuity holds if every repeated boundary eigenvalue has a half-plane tangent cone, a condition that allows both smooth curved points and interiors of straight boundary edges.

## 2. The local geometric inclusion

Fix $A_j\to A$, a boundary point $\lambda\in W(A)$, and invariant subspaces of $A_j$ of a common dimension $m$. Represent these restrictions using orthonormal bases by $B_j$; suppose $B_j\to\lambda I_m$. For any non-scalar subsequence set $d_j=\operatorname{tr}B_j/m$, $r_j=\|B_j-d_j I_m\|>0$, and after extraction assume $T_j=(B_j-d_j I_m)/r_j\to T$. Then $T$ is traceless of norm one and nonscalar. Let
$$
 \mathcal E_j=(W(A_j)-d_j)/r_j.
$$
Every compact subset of $U_{C_\lambda}(T)$ lies in $\operatorname{int}\mathcal E_j$ for all sufficiently large $j$. To prove it, take $w\in W(T)$ and $w_j\in W(T_j)$ tending to $w$, possible by norm continuity of the numerical range. For $v=t(w^0-\lambda)$ with $w^0\in W(A)$ and $t\ge0$, find $w_j^0\in W(A_j)$ tending to $w^0$. The convex combination
$$
 (1-tr_j)w_j+tr_j\,(w_j^0-d_j)/r_j \ \in\ \mathcal E_j
$$
is defined for large $j$ and tends to $w+v$. As $W(T_j)\subset\mathcal E_j$ by the isometric representation, this argument is unaffected by nonorthogonality of invariant subspaces of $A_j$. Passing to the closure of the cone shows that every point of $E_{C_\lambda}(T)$ has distance tending to zero from $\mathcal E_j$; one first approximates its cone summand in the unclosed cone and then lets this approximation error tend to zero. Every point in the planar interior of $E_{C_\lambda}(T)$ is strictly inside a small triangle within that set. Approximate its three vertices by points of $\mathcal E_j$. By convexity a fixed neighborhood of the triangle's interior point is then in $\operatorname{int}\mathcal E_j$. A finite cover proves the compact claim. It is vacuous when the limiting sum has empty interior.

## 3. Upper bound by finite dimensional descent

For the setup of §2, any polynomials $p_j$ bounded by one on $W(A_j)$ satisfy
$$
 \limsup_{j\to\infty}\|p_j(B_j)\|\le \Gamma_m(C_\lambda). \tag{2}
$$
We prove this for every such sequence by induction in $m$, which lets the subspaces, restrictions and polynomials vary freely along the sequence. For $m=1$ it is immediate. A scalar $B_j$ contributes at most one, so pass to a non-scalar subsequence testing the limsup, normalize as in §2 and extract its limit $T$. The polynomials $q_j(z)=p_j(d_j+r_j z)$ are bounded by one on $\mathcal E_j$.

Split $T$ into the interior spectral subspace for $E_{C_\lambda}(T)$ and the individual boundary eigenblocks. The latter are reducing as proved in §1. If the planar interior is empty, $T$ is normal and split into all its eigenspaces instead; there is no interior block. For large $j$, the corresponding disjoint spectral groups for $T_j$ have Riesz subspaces tending to the orthogonal limiting decomposition. In each Riesz subspace choose a basis by an isometry from its limiting summand converging to the original inclusion (polar-normalize the restricted Riesz projector). Concatenating these isometries gives a similarity of $T_j$ to the separate blocks, with condition number tending to one. Use individually orthonormal bases before applying the operator limits or the induction.

If the interior block exists, by §2 and Montel, a subsequence of the $q_j$ converges locally uniformly on $U_{C_\lambda}(T)$ to a function of modulus at most one. The Cauchy calculus on contours around the finite interior spectrum shows convergence of the interior-block evaluations to $f(T_{\rm in})$. That contribution is at most $\Psi_{C_\lambda}(T)\le\Gamma_m(C_\lambda)$. Each boundary eigenspace has dimension $m'<m$, since the corresponding eigenvalue is semisimple and $T$ is not scalar. The associated sequence of subblocks of $T_j$, unscaled by $d_j+r_j z$, is again a sequence of isometrically represented invariant restrictions of the **same original** $A_j$ and converges to $\lambda I_{m'}$. These subspaces are invariant in the parent restriction and hence in $A_j$. In this descent the far points $w_j^0$ from §2 are still those of the original full numerical ranges; there is no loss of cone at finer scales. Apply the induction hypothesis at that same $\lambda$ and then $\Gamma_{m'}\le\Gamma_m$. The joint similarity loss tends to one, proving (2). If no interior block exists, the same descent applies to all summands.

To prove the upper bound in (1), split $A$ into its interior spectral part (relative to $W(A)$) and its individual boundary eigenblocks. This is again orthogonal by the argument in §1; if $W(A)$ is flat, $A$ is normal and there is no interior branch. Along $A_j\to A$ the Riesz subspaces give an asymptotically orthonormal block similarity by the procedure just used. The boundary blocks are covered by (2). On the interior block, ordinary kernel containment $\operatorname{int}W(A)\subset\liminf\operatorname{int}W(A_j)$ on compacts follows from Hausdorff convergence and convexity, e.g. by the same triangle argument. Montel and contours show that any near-maximizing spectral evaluations there are bounded in the limit by $\psi(A)$, using the inward-dilation argument of §1 for the limiting function. Take the maximum of block bounds and use the similarity loss tending to one.

## 4. Sharp lower bound and continuity classification

The term $\psi(A)$ in (1) is a lower bound by scalar translations, which leave the ratio unchanged. For a boundary eigenvalue $\lambda$, replace its reducing block by $\lambda I+\epsilon T$ and keep the other block of $A$ fixed, where $T\in M_{m_\lambda}(\mathbb C)$ is arbitrary. We may suppose $T$ trace zero by translating $T$, since that also translates $E_{C_\lambda}(T)$ and preserves the relative ratio. Then $0\in W(T)$, and the whole perturbed numerical range after centering at $\lambda$ and scaling by $\epsilon^{-1}$ lies in $E_{C_\lambda}(T)$. Indeed its two convex pieces are $W(T)$ and the appropriately scaled old complementary numerical range, the latter in $C_\lambda$ because the old complement was a restriction of $A$; $W(T)+C_\lambda$ contains both pieces and is convex. If the complement is zero-dimensional, only the first piece is needed.

Every bounded holomorphic function on $U_{C_\lambda}(T)$, inwardly dilated about any point of this open convex set, is holomorphic on a neighborhood of that full scaled numerical range and bounded by one on the numerical range itself. Polynomial approximation then gives at least its norm on the interior block of $T$, and one lets the dilation approach the identity. The boundary-eigenvalue scalar blocks do not have to be evaluated by the undilated function. If there is no interior part we have at least the constant-one bound. Letting $\epsilon\downarrow0$ and then taking the supremum over $T$ proves the remaining lower bounds in (1). Lower semicontinuity of $\psi$ (also in Malman et al. Theorem 2.1) follows directly by evaluating each fixed polynomial and using Hausdorff continuity of $W$; together with (1) this determines continuity.

For a half-plane cone $C$, $E_C(T)$ is the translated closed half-plane whose supporting line meets $W(T)$: the vector component transverse to that line ranges from the extreme of $W(T)$ to infinity. The half-plane is spectral for any matrix with numerical range in it, by a Cayley map and von Neumann's inequality (positivity of the appropriate Hermitian part makes the Cayley transform a contraction). Use the interior restriction, whose spectrum avoids the boundary, and radial dilations in the disk if needed. Thus $\Gamma_m(C)=1$. If $C$ is proper and not a half-plane, choose a containing half-plane cone $H$; $C$ is properly contained in $H$ and some $v\in\operatorname{int}H$ has positive distance from $C$. Hence the unit-disk sum $\mathbb D+C$ is a strict subdomain of $\mathbb D+H$ (consider large multiples of $v$). The latter is the corresponding half-plane with boundary at distance one from zero. Strict Schwarz comparison gives normalized Riemann derivative of $\mathbb D+C$ at zero strictly larger than $1/2$. The $2\times2$ Jordan block with upper entry two has unit-disk numerical range, so its evaluation at that Riemann map has norm strictly larger than one. Pad to dimension $m$ to conclude $\Gamma_m(C)>1$ for $m\ge2$. In particular $(1)$ applied to a normal matrix, for which $\psi(A)=1$, gives the classification in §1: in a full planar spectral polygon the half-plane cones are exactly the relative interiors of boundary edges, while on a segment or a point every tangent cone is lower-dimensional.
