# A second boundary crossing: symmetry of facets and the three-dimensional characterization

Research draft. This is a companion to [the polytopality and symmetry theorem](PROOF.md), referred to as Part I. The ranked facet theorem and three-dimensional criterion have a [Lean proof with exact scope and replay instructions](../../../formalization/R403-LEAN-SCOPE.md).

**Theorem.** Let $K\subset\mathbb R^d$ be a convex body, $d\ge3$. If $L^2(K)$ admits a Riesz basis of real-frequency exponentials, then $K$ is a centrally symmetric polytope **with centrally symmetric facets**. In dimension three,
$$
 L^2(K)\text{ has an exponential Riesz basis}
 \quad\Longleftrightarrow\quad K\text{ is a zonotope}.
$$

Indeed the sufficiency is due to [Debernardi and Lev](https://arxiv.org/abs/1907.04561); in dimension three the stated symmetry condition includes all faces, equivalently the polytope is a zonotope. For $d\ge4$ the necessary condition is not asserted to imply that all two-faces are centrally symmetric or to be sufficient. The analogous necessity for *orthogonal* bases follows, in particular, from [Lev–Matolcsi](https://arxiv.org/abs/1904.12262) and the geometry of convex translational tiles.

We use Part I, in particular the stationary comparison of [Ortega-Cerdà, §§2–5](https://arxiv.org/pdf/2609.18426v2). A first crossing lets us exchange the two opposite facets by a partial isometry. On approaching a ridge from its two sides *within* the facet, that isometry can jump, since other facets are crossed too. We show that the jump is compact relative to a trace along the ridge. This is not based on finite multiplicity of the spectrum. The main estimate propagates a conditional matrix Gram bound through half-space multipliers, using a spectral splitting akin to Cotlar's identity.

## 1. Setup and trace conventions

By Part I, $K$ is a centrally symmetric polytope. Write $\Omega=\mathrm{int}\,K$, and retain $X,\mu,U_y,E,M_t,\gamma$ from Part I §1. Fix a two-dimensional subspace $G$ of $\mathbb R^d$, put $L=G^\perp$, and write $y=y_L+y_G$. We use $G$ here for a vector space, not the set of good parameters of Part I. We study parameters $p+s$, $s\in L$, for fixed $p\in\mathbb R^d$. On
$$
 \mathcal K=L^2(L_s;L^2(X,\mu))
$$
the twisted translations $T_y=e^{2\pi i s\cdot y}U_y$ have joint spectral variable $s+\theta$. Their spectral projections for Borel sets $D$ act fiberwise by $E(D-s)$. Write $M$ for the operator with fibers $M_{p+s}$.

Here are details of the semifinite algebra notation we use. After Fourier transformation in $s$ with kernel $e^{-2\pi i s\cdot x}$, the space $\mathcal K$ is the trace Hilbert space $L^2(N,\tau)$ of the crossed product
$$
 N=L^\infty(X,\mu)\rtimes L .
$$
In fact left multiplication by $b\in L^\infty(X)$ is ordinary multiplication in $\omega\in X$; the group unitaries $l_w$, $w\in L$, act by
$$
 (l_w f)(x,\omega)=f(x-w,\tau_w\omega).
$$
Here $\tau_w$ denotes the measure-preserving action as in Part I; $\tau$ without subscript denotes the trace. The canonical normal faithful semifinite trace is normalized by
$$
 \left\|\int b_w l_w\,dw\right\|_{2,\tau}^2
 =\int_L\|b_w\|_{L^2(X)}^2\,dw.
$$
This is the standard tracial Hilbert-algebra realization: on bounded compactly supported kernels the product and adjoint are
$$
 (b*c)(x,\omega)=\int b(w,\omega)c(x-w,\tau_w\omega)\,dw,\qquad
 b^*(x,\omega)=\overline{b(-x,\tau_x\omega)}.
$$
The adjoint preserves the Hilbert norm, convolution acts boundedly from each side and products are dense by group approximate identities. Thus the trace formula is equivalently obtained from the Hilbert-algebra theorem. The spectral projections of $l_w$ for a set of tangential frequencies of finite measure have trace that measure by Plancherel.

The normal action $\sigma_g$, $g\in G$, on $N$ applies $U_g$ to the coefficients of these kernels and fixes each $l_w$. It preserves the trace. In this representation
$$
 T_y f=l_{y_L}\sigma_{y_G}(f).
 \tag{1}
$$
For a subspace $J\subseteq G$, let $E_J$ denote the trace-preserving conditional expectation onto $N^J$, the fixed algebra under $\sigma|_J$; this notation with a subscript is distinct from the spectral measure $E$. The trace on the fixed algebra is semifinite since the finite-trace tangential spectral bands increase to $1$. On $L^2$ the expectation is orthogonal projection onto the invariants, and on $L^1$ it is given by restriction of normal functionals. In particular $E_J$ commutes with all $\sigma_g$, and for two different lines $\alpha,\beta$ in $G$,
$$
 E_\alpha E_\beta=E_G .
 \tag{2}
$$
Indeed the two commuting orthogonal projections on $L^2$ have this common range; the identity extends on the bounded algebras by normality and on $L^1$ by duality. We use the usual trace $L^p$ spaces, Hölder inequality, spectral truncation, and the standard left/right commutant theorem on the trace Hilbert space. Matrix amplifications always use the **unnormalized** matrix trace.

Put $B=N^G$. We work in the commutant $\mathcal A$ of right multiplication by $B$ on $\mathcal K$. All the $T_y$, their spectral projections, the left multipliers from $N$, and $M$ belong to $\mathcal A$, by (1) and Part I (1). Indeed $M$ is the strong integral of $e^{2\pi i p\cdot y}B_y T_y$ there.

## 2. Relative dimension

We record the trace on $\mathcal A$ explicitly. A right $B$-linear isometry of $qL^2(B)$ into $\mathcal K$ for a finite-trace projection $q\in B$ has range projection of trace $\tau(q)$, denoted from now on by $\mathrm{Tr}$ on $\mathcal A$.

To see the construction and its applicability in all corners, any nonzero right $B$-invariant closed subspace contains such a copy with $q\ne0$. Choose a nonzero vector $f$ therein. For $h=E_G(f^*f)\in L^1(B)_+$ take a nonzero spectral slice $q=1_{[\epsilon,\epsilon^{-1}]}(h)$; it has finite trace. Then $v=f h^{-1/2}q$ is in the subspace and $E_G(v^*v)=q$. The isometry is $qb\mapsto vb$ on the dense bounded vectors. A maximal orthogonal family gives an identification
$$
 \mathcal K\simeq\bigoplus_i q_i L^2(B)
$$
as right modules. By the commutant theorem $\mathcal A$ identifies with a corner of $\mathcal B(\ell^2)\,\overline\otimes\, B$, with its product trace. Partial isometries between copies preserve trace, giving the stated normalization for any such copy (or use the column of intertwining maps from $qL^2(B)$). All spaces are separable. In particular a projection of infinite trace contains arbitrarily large finite families of orthogonal copies in the sense that the sum of their traces is arbitrarily large. The corresponding vectors $f_i$, the images of $q_i$, satisfy
$$
 E_G(f_i^*f_j)=\delta_{ij}q_i .
 \tag{3}
$$
This follows by testing right multiples against one another.

A trace-compact operator means an element of the norm-closed ideal of $\mathcal A$ generated by finite-$\mathrm{Tr}$ projections. Equivalently the spectral projections of its absolute value above every strictly positive threshold have finite trace. For this equivalence, spectral truncation gives one implication; in the other, approximation in norm by operators supported on the right by finite projections gives an injection bounded below of each above-threshold subspace into a finite projection. Polar decomposition gives the trace comparison. Finite sums admit such finite right supports by subadditivity of dimension and polar decomposition.

For $g\in G$ let $u_g\in L^\infty(X)$ be a simultaneous eigenfunction of the normal action with frequency $g$ and modulus one on its essential support, zero elsewhere, with maximal support. As in Part I §4 use the phase on the first nonzero member of a dense sequence in the eigenspace, taking $u_g=0$ if the space vanishes. Set
$$
 e_g=|u_g|^2,\qquad \nu(g)=\int_X e_g\,d\mu .
$$
Here $e_g$ is invariant under $G$. The $g$-subspace of $\mathcal K$ for $T|_G$ is $u_g L^2(B)$, as follows on each $x$-section or by multiplication by $\bar u_g$. For a bounded Borel set $D\subset L$ and any translate $D+w$ within $L$, the joint spectral projection in the variable $s+\theta$ onto $g+w+D$ has trace
$$
 \mathrm{Tr}\,1_{g+w+D}(s+\theta)=|D|\,\nu(g).
 \tag{4}
$$
In fact the projection restricted to the normal eigenspace is the tangential band $Q=1_{w+D}(l)$ acting on that eigenspace. For the right $B$-linear map $J_g:L^2(B)\to\mathcal K$, $J_g f=u_g f$, one has $J_g^* h=E_G(\bar u_g h)$. The projection $J_gJ_g^*$ is precisely the full normal $g$-projection, which commutes with $Q$. Thus $QJ_g$ is a partial isometry onto the indicated joint subspace, with initial projection $J_g^*QJ_g$ equal to left multiplication by $\bar u_g Q u_g\in B$. Hence the desired trace is $\tau(\bar u_g Q u_g)=\tau(Q e_g Q)=|D|\nu(g)$, the last equality by the kernel formula applied to $e_g Q$. Note $\nu(0)=1$, and
$$
 \nu(g_1)+\nu(g_2)\le 1+\nu(g_1+g_2)
 \tag{5}
$$
by multiplying the two eigenfunctions on the intersection of their supports.

## 3. A conditional Gram estimate

Fix a line $\alpha\subset G$. For a row $F=(f_1,\ldots,f_k)$ in $L^2(N)$ put
$$
 X_F=E_\alpha(F^*F),\qquad c(F)=\|X_F\|_2^{1/2}.
$$
This positive Gram matrix belongs to $L^1$ and we allow $c(F)=\infty$. We use
$$
 \|E_\alpha(F^*H)\|_2\le c(F)c(H).
 \tag{6}
$$
Indeed the block Gram matrix is positive, so its off-diagonal is $X_F^{1/2} D X_H^{1/2}$ for a contraction $D$, giving (6) by Hölder. One may first compress by common spectral cutoffs making both diagonal blocks bounded (take the meet of their two below-cutoff projections); the compressions tend to the original matrices in $L^1$, and the $L^2$ bound passes to the limit. We use throughout that $L^2$ norm is lower semicontinuous under $L^1$ convergence, by testing against bounded $L^2$ vectors. Thus $c$ satisfies the triangle inequality by expansion and (6), and is lower semicontinuous for row $L^2$ convergence.

Left multiplication by $b\in N$ costs at most $\|b\|_\infty$ in $c$, by positivity; each $T_y$ preserves $c$ by (1). In particular the strong integral for $M$ gives
$$
 c(MF)\le \left(\int\|B_y\|\,dy\right)c(F),
$$
by approximating with finite sums. Operators act entrywise on rows throughout.

**Half-space estimate.** Every spectral half-space projection $P$ for $s+\theta$ satisfies $c(PF)\le Cc(F)$, with an absolute constant, independent also of row size. This includes either convention at the endpoint.

Choose $v\in\mathbb R^d$ and $h\in\mathbb R$ so the relevant one-parameter group is
$$
 S_t=e^{-2\pi iht}T_{tv}
$$
and the desired projection is for the positive half-line, with zero included or not. Write $\rho_t=\sigma_{t v_G}$, acting also on matrices. The key identity is
$$
 (S_t f)^* S_t g=\rho_t(f^*g).
 \tag{7}
$$

First let $F=F_++F_-$ have bounded $L^2$ entries in $N$, with compact $S$-spectra for the two rows strictly separated in order, $F_+$ above $F_-$ and $P F=F_+$. Then $F_-^*F_+$ has strictly positive $\rho$-spectrum, and $F_+^*F_-$ strictly negative. To justify this support rule, the continuous $L^1$-valued function $(t,u)\mapsto(S_t f)^* S_u g$ has distributional Fourier support in $(-\mathrm{spec}_S f)\times \mathrm{spec}_S g$, by testing tensor products and the spectral theorem. Its spectrum is compact, so restricting to the diagonal pushes its Fourier transform forward by addition (equivalently use Fourier inversion of compactly supported distributions). Apply (7). The products here are in $L^2$ as well; testing against bounded $L^2$ elements gives the same spectral support there. Applying $E_\alpha$ preserves this support.

For $Y=X_{F_+}$, $Z=E_\alpha(F^*F_+)$ and $Q_I$ the spectral projections of $\rho$, this proves the exact splitting
$$
 Y=Q_{(-\infty,0]} Z + Q_{(0,\infty)} Z^* .
$$
Thus $\|Y\|_2\le 2\|Z\|_2\le 2 c(F)c(F_+)$ and $c(PF)\le 2c(F)$.

To remove spectral separation, for a bounded $L^2$ row first multiply its $S$-spectrum by
$$
 \chi(\xi/j)-\chi(j\xi)+1_{\{0\}}(\xi),
$$
where $j\to\infty$ and $\chi$ is smooth, compactly supported and one near zero. The two smooth terms have uniformly bounded inverse Fourier $L^1$ norms. The zero projection is a strong limit of Cesàro averages. All three are thus uniformly bounded in $c$ by (1), (7) and lower semicontinuity. They preserve boundedness of entries, since each $S_t$ is isometric in operator norm; for the limit use closedness of bounded balls under $L^2$ convergence. The resulting row has the separated decomposition above: split the smooth difference, which vanishes near zero, into its two smooth one-sided pieces and assign the zero projection to the required side. The filtered rows have uniformly controlled $c$, even if the filtering increases it by a fixed factor. Pass to the $L^2$ limit by lower semicontinuity to obtain the stated absolute constant. Finally truncate any $L^2$ row on the left by $1_{[0,j]}(FF^*)$ to obtain bounded $L^2$ rows without increasing $X_F$ in positive order. Lower semicontinuity proves the general result.

## 4. Transverse blocks are trace-compact

Let $\mathcal D$ be the unital norm-closed star algebra generated by $M$ and the half-space spectral projections. It includes all Boolean combinations of polyhedral spectral cutoffs. Every finite polynomial $W$ in the generators satisfies
$$
 c(WF)\le C_W c(F)
 \tag{8}
$$
by §3, uniformly in row size.

For distinct lines $\alpha,\beta\subset G$, take the projections $R_\alpha,R_\beta$ onto **any single character** of each respective line for the action $T$. Let $Q$ be a finite-measure tangential spectral band of $l$. Then
$$
 Q R_\alpha W R_\beta\quad\text{is trace-compact for every } W\in\mathcal D .
 \tag{9}
$$

It suffices by norm closure to prove this for a finite polynomial. If an above-$\epsilon$ spectral subspace of the absolute value of this block had infinite trace, it would lie in $R_\beta$ and contain rows $F=(f_i)$ as in (3), with $m=\sum_i\tau(q_i)$ arbitrarily large. The products $f_i^* f_j$ are $\beta$-invariant, since all the vectors have the same $\beta$ character. By (2) and (3),
$$
 X_F=\mathrm{diag}(q_i),\qquad c(F)^2=\sqrt m .
$$
Put $H=R_\alpha W F$, $Z=QH$. By averaging along $\alpha$ against its character, $c(R_\alpha F')\le c(F')$ for every row, as in §3. All entries of $Z$ have the same $\alpha$ character since $Q$ commutes with $R_\alpha$. Thus
$$
 \|ZZ^*\|_2=\|Z^* Z\|_2=c(Z)^2\le C_W^2\sqrt m .
$$
But $ZZ^*$ is supported by $Q$ in $N$, so
$$
 \epsilon^2 m \le \tau(ZZ^*)\le \sqrt{\tau(Q)}\, C_W^2\sqrt m .
$$
This contradicts arbitrarily large $m$ and proves (9). Notice that the finite band has finite trace in $N$; we did not assume that it has finite trace in $\mathcal A$.

## 5. The second boundary limit

Fix a facet $F$ and a ridge $J_0$ of $K$ in that facet, using relative interiors. Take $p\in J_0$, $n$ the unit inward normal to $F$, and $m$ its unit inward normal to $J_0$ **within** $F$. Use
$$
 G=\mathrm{span}(n,m),\qquad L=G^\perp
$$
in the preceding sections, with coordinates in $G$ ordered as $(n,m)$. Measure positions from $p$. The opposite facet $F'$ is the central reflection of $F$. The normal coordinates of points of $F$ range between $(0,0)$ and $(0,b)$ for some $b>0$; those of $F'$ between $(a,c-b)$ and $(a,c)$ for some $a>0$ and $c\in\mathbb R$. Write
$$
 g_0=(0,0),\quad g_1=(0,b),\quad
 g_2=(a,c-b),\quad g_3=(a,c).
$$
Denote the upper ridge of $F$ by $J_1$, using the empty set if this support face in $F$ has smaller dimension. Let $J_2,J_3$ be the central reflections of $J_1,J_0$, respectively. Thus $J_i-p\subset g_i+L$.

We take the limits from Part I (2) at parameters
$$
 t=p+s+\epsilon m+\delta n,
$$
first $\delta\to0$ from either side, then $\epsilon\to0$ with sign $j\in\{+,-\}$. The two projections for each $j$ are of the form
$$
 P_j^{\rm in}=C_j+A_j,\qquad P_j^{\rm out}=C_j+D_j,\qquad
 \|P_j^{\rm in}-M\|,\ \|P_j^{\rm out}-M\|\le\gamma<1,
 \tag{10}
$$
with $C_j,A_j,D_j$ mutually orthogonal spectral projections in $\mathcal D$. The notation “in” corresponds to $\delta>0$ at the chosen facet. To see this, in the joint variable $\xi=s+\theta$ take the one-sided $\epsilon$-limits of
$$
 1_\Omega(p+\xi+\epsilon m),\qquad
 1_F(p+\xi+\epsilon m),\qquad
 1_{F'}(p+\xi+\epsilon m)
$$
for $C_j,A_j,D_j$, respectively. The limits exist, given by Boolean combinations of polyhedral tests by checking the finitely many inequalities at zero and then their slopes. At almost every fixed $\epsilon$ the first crossing is exactly Part I (3), since $(s,\epsilon)$ ranges over the whole supporting plane. Its fiber estimates therefore hold on $\mathcal K$ by Fubini. Then use strong convergence for the $\epsilon$-limit, with norm continuity of the comparison family (uniform in the translation parameter by its integral formula). This gives (10).

Write $R_i=1_{J_i-p}(s+\theta)$, using zero for an empty face. We have
$$
 A_+-A_-=R_0-R_1,\qquad D_+-D_-=R_2-R_3.
 \tag{11}
$$
Indeed any affine hyperplane with normal outside $G$ is joint spectral-null: at each $\theta$ it prescribes a null subset of $s\in L$, so apply Fubini with the control measure of Part I. Thus all that can contribute to the difference within each facet are its boundary faces parallel to $L$ of dimension $d-2$. Those in lower dimension lie in affine hyperplanes with normal outside $G$. At the lower ridge motion in positive $m$ enters the facet, and at the upper one it leaves. This proves (11), including the signs. By (4) the $R_i$ have finite trace.

The difference $C_+-C_-$ is supported spectrally on the union of the supporting planes of other facets, retaining only those with normal in $G$ **not** parallel to $n$. Indeed there is no change of the strict interior test across a plane parallel to the motion, and normals outside $G$ give null sets. Every retained plane lies at a single character for a line $\beta\subset G$ distinct from $\alpha=\mathbb R n$. All $A_j,D_j$ are supported in bounded tangential bands and at single characters for $\alpha$.

## 6. Trace comparison of the exchanges

As in Part I §3 there are partial isometries $V_j\in\mathcal D$ with
$$
 V_j^* V_j=A_j,\qquad V_j V_j^*=D_j.
$$
Specifically take the polar partial isometry of
$$
 S_j=D_j P_j^{\rm out} M
    (M P_j^{\rm out} M+I-M)^{-1}
     M P_j^{\rm in} A_j .
$$
As shown there, $S_j$ is an isomorphism of the indicated ranges, zero on the orthogonal complement of its initial space. This uses both bounds in (10); in particular the inverse exists and the positive spectrum of $S_j^*S_j$ is separated from zero. Hence all operations belong to the norm-closed algebra by continuous functional calculus.

We claim
$$
 V_+-V_-\quad\text{is trace-compact}.
 \tag{12}
$$
First compare $S_+$ and $S_-$. Changes of $A_j,D_j$ are trace-compact by (11); changing the inverse uses the ordinary inverse-difference identity. After telescoping, each remaining term with a change of $C_j$ is of the form
$$
 D_i W_1 (C_+-C_-) W_2 A_k,\qquad W_1,W_2\in\mathcal D .
$$
By the preceding description of the middle support, it is a finite sum of terms in which the middle difference is restricted to a single $\beta$ character (partition the union, breaking ties in a fixed order). The leftmost $D_i$ includes both an $\alpha$ character and a finite tangential band, so (9) proves trace-compactness. Therefore $S_+$ and $S_-$ agree modulo this closed ideal. The polar formula with a common continuous inverse square root away from the gap, assigned value zero at zero, proves (12).

For clarity, (12) forces the signed trace equality
$$
 \mathrm{Tr}(A_+-A_-)=\mathrm{Tr}(D_+-D_-).
 \tag{13}
$$
Consider
$$
 T=V_+^*V_-+(1-A_+)(1-A_-).
$$
Then $T-I$ is trace-compact by (11) and (12). An identity plus a trace-compact perturbation has equal finite kernel and adjoint-kernel traces: choose a finite-trace projection $q$ so that compression of the perturbation to $1-q$ has norm less than one, by the spectral-truncation criterion in §2. The lower diagonal block of $T$ there is invertible. Bounded invertible row and column operations reduce to this block and a single operator in $q\mathcal A q$; kernel dimensions and adjoint-kernel dimensions are preserved by polar decomposition. In the finite corner they agree, again by polar decomposition. Now $T$ maps the summands $A_-,1-A_-$ into $A_+,1-A_+$ respectively. Its kernel on the first has trace $\mathrm{Tr}(D_-(1-D_+))$ by the isometry $V_-$, and on the second $\mathrm{Tr}(A_+(1-A_-))$. For $T^*$ interchange the signs. All the $A_j,D_j$ commute, so equality gives (13).

## 7. Conclusion

By (4), (11), (13) and central reflection, writing $|J|$ for $(d-2)$-volume,
$$
 |J_0|(1+\nu(g_3))=|J_1|(\nu(g_1)+\nu(g_2)).
$$
Since $g_1+g_2=g_3$, (5) gives $|J_0|\le |J_1|$. In particular the opposite ridge in the same facet exists. Interchanging the roles gives equality. Thus the surface area measure of every facet in its own affine hull is even. Minkowski uniqueness in those hulls proves the asserted central symmetry. $\square$
