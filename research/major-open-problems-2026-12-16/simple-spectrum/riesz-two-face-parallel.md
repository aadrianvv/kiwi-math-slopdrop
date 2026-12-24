# Parallel target layers and polygon targets for the two-face relay

We extend the [two-face relay theorem](riesz-two-face-relay.md). The two anchor triangles $H,S$ and the square projection are unchanged. No target plane is parallel to $H$ or $S$, but the target planes may be **parallel to each other**. In the nonparallel-line hypothesis of that theorem, count each parallel class of target planes only once. Equivalently, writing $n_H,n_S,n_T$ for the various plane normals, require $n_H,n_S,n_T$ independent for each target, and $n_H,n_T,n_{T'}$ independent whenever $T,T'$ are nonparallel targets. The square kernel direction must be transverse to every target plane as before.

On each distinct target plane allow a bounded patch of positive area having a reference Riesz basis of sums of at most $d$ exponentials, with uniformly bounded coefficients and a bounded number of constituent frequencies per unit ball, counting all occurrences. Here $d$ is any fixed integer. We verify this condition below for arbitrary triangles and, more generally, arbitrary affinely rational polygonal regions. Different layers need not have the same size, shape or rationalizing affine chart. The conclusion is an exponential Riesz basis for surface measure on the entire union, as in the two-face theorem.

## 1. Polygon references via a two-point fibre

It suffices to work on a bounded polygonal region $P$ with lattice vertices. Triangulate into unimodular triangles. For instance, first triangulate with lattice vertices (join any holes by visibility diagonals and triangulate, or start with any finite rational triangulation and first clear denominators). Subdivide each lattice triangle along any additional lattice point in or on it until the triangles are unimodular; Pick's formula and induction on doubled area suffice.

For almost every point $u$ on $\mathbb R^2/\mathbb Z^2$, each unimodular triangle contains exactly one point projecting to the pair $\{u,-u\}$. This follows for the standard triangle by complementation in a unit square, and is preserved by integral unimodular affine maps. Thus over a measurable set $E$ of representatives of the almost-everywhere two-point orbits, the fibres consist of a fixed number $d_0$ of points
$$
          X_p=\sigma_p u+v_p,\qquad
          \sigma_p\in\{1,-1\},\quad v_p\in\mathbb Z^2.
$$
Use representatives $u$ in the unit square; the $v_p$ then range over a finite set. Integration on $P$ becomes integration on $E$ with counting measure in the fibres.

Take a sufficiently small generic vector $\beta\in\mathbb R^2$. For $j=0,\dots,d_0-1$ use the functions
$$
 e(j\beta\cdot X)\times
 \begin{cases}
  \cos(2\pi n\cdot X),&j\ \text{even},\\
  \sin(2\pi n\cdot X),&j\ \text{odd},
 \end{cases}
$$
where $n$ ranges over one of each pair $\{\pm n\}\subset\mathbb Z^2$, including zero only in the even case. On $E$ each corresponding cosine or sine list is orthogonal and complete with norms bounded above and away from zero, by even or odd extension to the torus. Taking the $d_0$ lists as separate inputs, the displayed functions implement their pointwise Vandermonde mixing with nodes $\sigma_p e(\beta\cdot X_p)$. The opposite-sign nodes are uniformly separated near $1,-1$ by smallness of $\beta$; same-sign nodes have ratios from the finite set $e(\beta\cdot(v_p-v_{p'}))\ne1$, by genericity. This gives uniform bounded inversion. There are only two exponentials per reference function and a bounded multiplicity of frequencies. An invertible affine change preserves these properties.

This is a finite-sum basis, not an exponential basis on the area of $P$. The fibrewise Vandermonde construction is akin to the lattice multitile argument of [Kolountzakis](https://arxiv.org/abs/1305.2632), here with the additional inversion and even/odd channels.

## 2. Transfer for a whole parallel class

Use §1 of the two-face theorem for one parallel class at a time. Fix the $x,y,z$ coordinates of that proof using one representative $T$. Write all the planes in this class as $z=t_l$, $1\le l\le h$, with distinct real $t_l$, and put $\rho_l=\rho+t_l$. The constants $a\ne0,b,c,d'$ in
$$
   s=ax+cy+z+\rho,\qquad t=bx+d'y+z+\rho
$$
are chosen as there: $a\ne b$, $c\ne d'$ and $ad'\ne bc$. In particular $z+ax$ has nonconstant restriction on all target planes.

We now give the replacements for §§2–3 of the two-face theorem. Use finitely many distinct positive integers $m_1,\ldots,m_J$ and small pairwise distinct real $\delta_j$ with $|\delta_j|<1/10$, to be specified in §3. For $-N\le n\le N$ write
$$
 U_{n,j}=K+2n+\delta_j,\quad V_j=L+m_j,\quad
 Z_{n,j}=U_{n,j}+V_j.
$$
Reserve $S$-readings at the **integer** square slots $(K+2n,L+m_j)$. Use for the model columns on $S$ the frequencies $(U_{n,j},V_j)$ and for the extra column $(K,L+1/2)$. Denote their matrix and extra vector of readings on this half by $P,b'$, and put $r=P^{-1}b'$.

Let $\nu=1/2$. For indices $i,j$ and $0\le u\le1$ write
$$
 F_{ij}(u)=\int_u^1 e((m_j-m_i)t)\,dt,\quad
 D(u)=\operatorname{diag}(e(\delta_j u)),\quad
 b_i^0(u)=\int_u^1 e((\nu-m_i)t)\,dt .
$$
The symbols on $0\le\theta\le1$ are
$$
 G(\theta)=\tfrac12\sum_{b=0}^1 F((\theta+b)/2)D((\theta+b)/2),
 \qquad
 b(\theta)=\tfrac12\sum_{b=0}^1 b^0((\theta+b)/2).
$$
As in the two-face theorem, $P$ is the finite Fourier compression of multiplication by $G$, $b'$ the truncation of the Fourier coefficients of $b$. Choose $\max_j|\delta_j|$ sufficiently small and the pairwise gaps of the $m_j$ sufficiently large. Then $G$ is uniformly close in operator norm to $(3/4-\theta/2)I$, since the diagonal of $F(u)$ is $1-u$ and off-diagonal entries are $O(1/|m_i-m_j|)$. We may take the error below $1/8$, so all compressions are uniformly invertible by accretivity. With
$$
       \kappa=\frac{(G^{-1}b)(0)-(G^{-1}b)(1)}{2\pi\mathrm i},
$$
we have $\|r\|_2=O(1)$ and
$$
   \sum_{1\le |n|\le N,\ 1\le j\le J}|r_{n,j}-\kappa_j/n|=O(1).
 \tag{1}
$$
This follows exactly by the smooth-symbol integration by parts and $O(N^{-1/2})$ inverse-truncation estimate of §2 of the two-face theorem, which does not require the perturbed symbol to be Hermitian. All frequencies $m_j,\delta_j$ will be fixed before $N$.

## 3. Spanning all parallel layers, including exact resonances

We can take $J=2h$ so the vectors
$$
          v_j=\big(\kappa_j e((m_j+\delta_j)\rho_l)\big)_{l=1}^h
 \tag{2}
$$
form a real basis of $\mathbb C^h$.

Here is the arithmetic and phase verification. Write $\epsilon_j\in\{0,1\}$ for the parity of $m_j$. Use a sequence of positive even integers $R\to\infty$ with $R\rho_l\to0$ modulo one simultaneously for all $l$. This follows by pigeonholing the points $(2n\rho_l)_l$ on the torus (if a single exact return occurs, use its multiples). Set $m_j=jR+\epsilon_j$. Then $m_j$ are comparable and their gaps tend to infinity. In the expression for $\kappa_j$, the off-diagonal entries of $G$ have size $O(1/R)$, while the entries of $b$ have size $O(1/R)$, so replacing $G$ by its diagonal contributes $O(1/R^2)$ to each component. With $w=e(\delta_j/2)$,
$$
  A=e(\nu)-1=-2,\qquad B_\epsilon=e(\nu)-(-1)^\epsilon e(\nu/2)=-1-(-1)^\epsilon\mathrm i ,
$$
the diagonal values of $G$ at $0,1$ are $(2+w)/4,w/4$ respectively, and the corresponding $b_j$ are $(A+B_{\epsilon_j})/[4\pi\mathrm i(\nu-m_j)]$ and $B_{\epsilon_j}/[4\pi\mathrm i(\nu-m_j)]$. Consequently
$$
    m_j v_j\longrightarrow
     \frac{1}{2\pi^2} \Phi_{\epsilon_j}(\delta_j)
          (e((\delta_j+\epsilon_j)\rho_l))_{l=1}^h,\qquad
    \Phi_\epsilon(x)=
       \frac{A-2B_\epsilon e(-x/2)}{2+e(x/2)} .
$$
The limiting family with both parities and arbitrarily small real $x$ spans $\mathbb C^h$ over the reals. Otherwise a nonzero real functional, written $v\mapsto\Re\sum_l c_l v_l$, would imply that for $Q(s)=\sum_l c_l e(s\rho_l)$,
$$
     \Re(\Phi_0(s)Q(s))=0,\qquad
     \Re(\Phi_1(s-1)Q(s))=0
$$
identically on the real line by real analyticity (each holds first on its own open interval). But at $s=0$ the two multipliers are $2\mathrm i/3$ and $-4+2\mathrm i$, not real multiples. Hence $Q$ vanishes near $0$, impossible for a nonzero combination of distinct exponentials. Choose $2h$ parameter pairs giving a basis, making the offsets pairwise distinct by a tiny perturbation. For sufficiently large fixed $R$ this proves (2) as well as all the bounds required in §2.

## 4. Scalar target data, vector gains

For a target reference slot on layer $l_0$, use its representation on that plane as
$$
     \sum_{i=1}^{d_1} a_i e(A_i x+B_i y),\qquad 1\le d_1\le d .
$$
In the parallel coordinates all coefficient magnitudes are uniformly bounded. Each index $(n,j)$ is assigned one of $1,\ldots,d_1$, or parked (assignment zero). We need
$$
 \sum_{(n,j)\ \mathrm{assigned}\ i}
 r_{n,j}\big(e((2n+m_j+\delta_j)\rho_l)\big)_{l=1}^h
   = \eta a_i \log N\, e_{l_0}+O(1)
 \tag{3}
$$
for a fixed sufficiently small $\eta>0$. By (2), for each $n>0$ the vectors
$\operatorname{diag}(e(2n\rho_l)) v_j$ form a real basis with uniformly bounded inverse. Express $\eta a_i e_{l_0}$ in it with real coefficients $b_{i,n,j}$ of size at most $1/(4d)$, by the choice of $\eta$. At each $n>0$ give assignment $i$ probability $1/(2d)+b_{i,n,j}$; at $n<0$ give it probability $1/(2d)$. Park the rest, including $n=0$. The constant part of the expectation is bounded by (1) and $\sum_{1\le|n|\le N}e(2n\rho_l)/n=O(1)$ (exact cancellation in the resonant case, geometric summation otherwise). The variable part gives (3) in expectation. Independent choices at different indices have bounded total variance since $\|r\|_2=O(1)$ and $h,d$ are fixed. Choose one deterministic realization with bounded error.

## 5. Raw implementation and assembly

Use §4 of the two-face relay with its labels $(n,m)$ replaced by $(n,j)$, $U,V,Z$ as in §2 above. For assignment $i$ use $(\widetilde A,\widetilde B,\widetilde C)=(A_i,B_i,0)$ and park as before with $\widetilde A$ a fresh large shift, $\widetilde B=B_1$, $\widetilde C=0$. Thus the two phases are
$$
  Y=\widetilde A x+\widetilde B y+Zz,\qquad
  Q=(aU+bV)x+\widetilde B y+Zz .
$$
They coincide on $H$. Their $Q$ trace on $S$ is $e(-Z\rho)e(Us+Vt)$; put $\Delta=\operatorname{diag}(e(-Z\rho))$. The extra phase is $Ks+(L+1/2)t+P_*y$. On $H$ the $Z$ coordinates of the different columns $Y$ are uniformly separated: $2n+m_j+\delta_j$ differ by nonzero integers within a fixed $j$, and by integers plus distinct tiny offsets otherwise. Thus the finite-minor argument gives $H$ readings with invertible matrix $J_H$ uniformly for fixed $N$.

Use the same change (4) of the two-face relay with $J_H$ and with the extra coefficient
$$
             z_*=\frac{u'}{\eta\log N\,e((K+L)\rho_{l_0})}.
$$
At zero reserved data, a nonparked $Y$ on layer $l$ contributes the factor $e(Zt_l)$ in addition to $e(A_i x+B_i y)$, with raw coefficient $r_{n,j} e(Z\rho) z_*$. Since $Z=K+L+2n+m_j+\delta_j$, (3) gives exactly the desired main term on $l_0$ up to $O(|u'|/\log N)$ coefficient errors, and only errors of this size on all other layers. In aggregate these errors are Bessel with synthesis norm $O(1/\log N)$ by the assumed bounded multiplicity of the planar constituent frequencies, unchanged up to fixed linear coordinate transformations and finite union across layers. The reserved-data term is bounded in terms of $N$ by the same reasoning.

The rest is §6 of the two-face theorem with the following explicit conventions. Nonparked $Y$'s are excepted from the raw Bessel check on the **whole** target class, precisely where the previous paragraph controls them. On the other planes they have step $2z$; the $Q$'s have step $2(z+ax)$ nonconstant on every plane. There are finitely many transverse labels and assigned phases independent of $N$. The same generic integral ray for $(K,L)$ avoids all forbidden directions: fixed shifts from $m_j,\delta_j$ make no difference. On $H$ and $S$ the two square reservation centres are still separated asymptotically, and all ignored contributions still tend to zero in the specified readings. The parking shifts still escape on every plane other than $H$, as does the extra $y$-shift outside $S$. Enumerate the slots of all classes and impose the two-direction Hilbert–Schmidt estimate and all spacing requirements as there. The same three-by-three block inversion, choosing $N$ before $\tau$, proves the claim.

The argument does **not** include parallel copies of the anchor planes, or target planes containing the direction of their hinge.
