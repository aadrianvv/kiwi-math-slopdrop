# Smooth transverse toral spectra: exact strip duality and a planar obstruction

Research draft. The duality below is a Fourier calculation, not a claim of priority. Its use here is to test **which spectra** can give bases, not to disprove the existence of Riesz bases on the test domains. We treat compact embedded $C^1$ transversals, allowing several components. We do not treat arbitrary section windows with boundary, self-intersecting parametrizations, general cut-and-project windows, or arbitrary spectra.

## 1. Setup and results

Write $\mathbb T^n=\mathbb R^n/\mathbb Z^n$ with probability Haar measure, $e(s)=\exp(2\pi i s)$, $n=d+k$, $V:\mathbb R^n\to\mathbb R^d$ of rank $d$. A **transverse toral set** in this note is
\[
 \Lambda_\theta=\{t\in\mathbb R^d:\theta+V^Tt\in Y\},
 \qquad \theta\in\mathbb T^n,
\]
where $Y\subset\mathbb T^n$ is a nonempty compact embedded $C^1$ manifold without boundary of dimension $k$ and
$T_yY\oplus V^T\mathbb R^d=\mathbb R^n$ for every $y\in Y$. For $k=0$ allow a finite nonempty set. The construction is motivated by the transverse sections arising in [Alon et al., *Higher dimensional Fourier quasicrystals from Lee–Yang varieties*](https://arxiv.org/abs/2407.11184), especially their transversality and summation construction in §§4–7. No assertion here requires that a transverse set be a Fourier quasicrystal.

Let $\Omega\subset\mathbb R^d$ be bounded measurable of positive measure. Put
\[
 I_u=\{m\in\mathbb Z^n:u-Vm\in\Omega\},\qquad
 \Gamma=V\mathbb Z^n.
\]
Give $Y$ the positive density $d\nu$ whose expression in any chart $s\mapsto y(s)$, lifted locally to $\mathbb R^n$, is
\[
 d\nu=|\det[Dy(s),-V^T]|\,ds.
\]
In particular this is generally not probability measure.

**Theorem A.** The following conditions are equivalent, with the same uniform bounds (using norms, not squared norms, on both sides).

1. For almost every $\theta$, $E(\Lambda_\theta)$ is a Riesz basis on $\Omega$ with uniform bounds.
2. For almost every $u$, the characters $e(m\cdot y)$, $m\in I_u$, form a Riesz basis of $L^2(Y,\nu)$ with uniform bounds.

In (1), “almost every” can be replaced by “every”. If $V^T\mathbb R^d$ is dense modulo $\mathbb Z^n$, it can also be replaced by “one”. For a single phase of a nondense action, apply the result on the translated orbit-closure torus, not to unrelated cosets.

**Theorem B.** Suppose $d=2$ and a polygon $\Omega$ admits one such basis. Then all rank-zero flags of $\Omega$ summed over $\Gamma$-orbits vanish, in the explicit sense of (6) below. Moreover
\[
 |\Omega|=\det(a,b)\quad\text{for some } a,b\in \operatorname{span}_{\mathbb Q}\Gamma.
 \tag{1}
\]
The stronger pre-projection conclusion is that after reduction to the orbit closure the area is the determinant applied to the image under $V$ of an integral bivector of rank two.

**Corollary.** For $r\ge5$ set $g_i=(\tau^i,\tau^{10r i})$, $1\le i\le r$, where $\tau>1$ is any transcendental number. Then the convex polygon
\[
 Z_r=\sum_{i=1}^r [0,g_i]
\]
admits no transverse toral Riesz basis with ambient dimension $n\le r-1$ (more generally if $\operatorname{rank}_{\mathbb Q}\Gamma\le r-1$). Taking $r=5$ gives a decagon excluding every smooth rank-four toral mechanism of the stated form. These polygons have exponential Riesz bases by [Debernardi–Lev](https://arxiv.org/abs/1907.04561); they are not lattice multitiles, as also follows at the end. No new existence or unrestricted nonexistence result is claimed.

## 2. Uniformity and strip duality

The map $(y,t)\mapsto y-V^Tt$ from $Y\times\mathbb R^d$ to $\mathbb T^n$ is locally a diffeomorphism. The sets $\Lambda_\theta$ are separated with one positive separation constant. Otherwise after translating the phase of each violating pair to put one hit at $0$, a subsequence contributes two distinct preimages tending to $(y,0)$ for some $y\in Y$, contradicting local injectivity. When $\theta_j\to\theta$, hits converge locally, with one nearby hit for each limit hit by the inverse function theorem and no others on compact regions away from limiting hits by compactness. In particular this convergence holds on balls with no hit on the boundary.

All separated frequency sets in question have a common Bessel bound on a fixed bounded box containing $\Omega$. For example majorize its indicator by a smooth compactly supported function and bound the Gram matrix row sums by rapid decay and packing. Uniform lower synthesis inequalities pass under the local limits by testing finite sums. Uniform lower analysis inequalities also pass: for any smooth compactly supported ambient function the sums of squared Fourier samples converge by local convergence and the uniformly small tails; for zero extensions of $L^2(\Omega)$ approximate on a common larger box and use its uniform Bessel bound. These two inequalities together give a Riesz basis by bounded-below synthesis and completeness. Hence a dense set of good phases with common bounds gives all phases. A single good phase supplies its whole orbit by frequency translation, with unchanged bounds.

For the ensemble, write
\[
 (\mathcal A f)(\theta,t)=\int_\Omega f(\theta,x)e(-t\cdot x)\,dx,\qquad t\in\Lambda_\theta.
\]
Its output norm is the $L^2$ norm in $d\theta$ with counting measure on each return set. By the ordinary change of variables on countably many injective patches (partitioning overlaps), it is also exactly the norm in $L^2(Y\times\mathbb R^d,d\nu\,dt)$ after putting $\theta=y-V^Tt$. There is no multiplicity factor omitted: the preimages of $\theta$ are precisely the pairs $(\theta+V^Tt,t)$ indexed by its hits. Each connected component of $Y$ is counted separately.

Expand $f(\theta,x)=\sum_m f_m(x)e(m\cdot\theta)$, with each $f_m$ extended by zero outside $\Omega$. In the new coordinates the analysis becomes
\[
 \sum_m e(m\cdot y)\int_{\mathbb R^d} f_m(x)e(-t\cdot(x+Vm))\,dx.
\]
Inverse Fourier transform in $t$ gives
\[
  \sum_{m\in I_u} f_m(u-Vm)e(m\cdot y).                 \tag{2}
\]
This holds first for finite Fourier sums in $\theta$ and then by boundedness and Plancherel. The input map to $c_m(u)=f_m(u-Vm)$ is unitary onto $L^2(du;\ell^2(I_u))$, the latter viewed as a coordinate subspace with zeros outside $I_u$.

Thus $\mathcal A$ is simultaneously the direct integral of the original analyses and, up to unitaries, the direct integral of the strip syntheses. Boundedness and being bounded below for an operator and its adjoint are fibrewise with uniform constants: test first on a countable dense family of measurable fibre sections multiplied by indicators of finite-measure base sets. Here one can use finitely supported rational vectors restricted to $I_u$, a fixed countable dense set in $L^2(Y,\nu)$, and analogously for $\Omega$ and the measurable local enumeration of returns from the above patches. Adjoint disintegration follows by testing the same sections in pairs. The bounded-below tests on both sides give exactly invertibility with uniform inverse bounds. This proves Theorem A.

For the single-phase reduction, $H=\overline{V^T\mathbb R^d}\subset\mathbb T^n$ is a connected subtorus with annihilator $\mathbb Z^n\cap\ker V$. This subgroup is primitive; use a unimodular change of coordinates so it is a coordinate sublattice. In the new dual labels $V$ has zero columns in those directions and the remaining integer columns still generate $\Gamma$, now with no integer kernel. Restrict $Y$ to $\theta+H$ and suppress the constant coordinates. This is a compact embedded transversal there: the tangent of the coset contains the flow directions, which complement $T_yY$ in the original space. It is nonempty for the good phase, and still yields the same set of returns. The effective ambient dimension is the rational rank of $\Gamma$.

## 3. Coordinates for every connected component

We now work after orbit-closure reduction; there are finitely many connected components $Y_i$ by compactness. For each there are an integral matrix $P_i$ of size $n\times k$ and a bounded $C^1$ periodic map $h_i:\mathbb T^k\to\mathbb R^d$ such that
\[
 y_i(s)= P_i s+V^T h_i(s)\pmod{\mathbb Z^n},\qquad
 \det[P_i,V^T]\ne0,
 \tag{3}
\]
parametrizes $Y_i$ diffeomorphically. In particular $d\nu=c_i\,ds$ there with $c_i=|\det[P_i,V^T]|$ constant.

Here are details, including the possible finite covering degree. Let $Q:\mathbb R^n\to\mathbb R^k$ be surjective with kernel $V^T\mathbb R^d$. It is invertible on every tangent space of $Y$. By compactness approximate it by a rational matrix with the same property and clear denominators to obtain an integral matrix $W$. The torus map induced by $W$ restricts on $Y_i$ to a local diffeomorphism onto the connected torus $\mathbb T^k$, hence a finite covering (open, compact image). Every connected finite cover of a torus is a torus with a lattice covering map, by lifting to its universal cover $\mathbb R^k$ and choosing a basis of the finite-index subgroup of deck transformations. Thus in some torus parametrization $t$ the lifted inclusion is $P_i t+g_i(t)$ with $P_i$ integral and $g_i$ periodic $C^1$; integrality follows from the constant integer increments of the lift. We do not require $P_i$ to be primitive.

The determinant of $Q(P_i+Dg_i(t))$ has constant nonzero sign and integral $\det(QP_i)$ over the unit cube. The integral identity follows by expanding the wedge of the constant plus exact one-forms: every term containing an exact factor integrates to zero on the torus by periodicity and Stokes (or smooth approximation in $C^1$). Thus $QP_i$ is invertible. Changing to $s=t+(QP_i)^{-1}Q g_i(t)$ gives a torus local diffeomorphism homotopic to the identity, hence one-to-one by covering degree. The remaining periodic term now takes values in $\ker Q$, yielding (3). The density formula follows by column subtraction. For $k=0$ the same expressions use one-point tori and empty matrices.

On component $i$ multiply the strip output by $c_i^{1/2}e(-u\cdot h_i(s))$ and take its Fourier series in $s$. Thus the strip synthesis in (2) becomes a matrix with rows $(i,j)$, $j\in\mathbb Z^k$, and columns $m\in I_u$:
\[
 c_i^{1/2}\int_{\mathbb T^k}
 e((P_i^Tm-j)\cdot s-(u-Vm)\cdot h_i(s))\,ds.
\]
There is a **fixed finite-range replacement**, still uniformly invertible for almost every $u$ on the same column spaces. Extend it by zero to all columns and write
\[
 A_{i,j;m}(u)=\mathbf1_\Omega(u-Vm)\,F_{i,j-P_i^Tm}(u-Vm),
 \qquad F_{i,l}=0\quad (|l|>R),                         \tag{4}
\]
with $F_{i,l}$ ordinary polynomials. Indeed the number of allowed columns of any fixed degree $P_i^Tm$ is uniformly bounded: subtracting two of them gives a vector of bounded $V$-image and zero $P_i^T$-image, hence bounded by (3). Thus synthesis by the bare characters $e(P_i^Tm\cdot s)$ has a common finite bound even with these repetitions. Expand $e(-x\cdot h_i(s))$ in powers on the bounded range $x\in\Omega$ as a sum of products of a polynomial in $x$ and a continuous periodic function of $s$. The products of their sup norms are summable by the usual exponential majorant. Each such operator term is a diagonal input multiplier followed by bare synthesis and an output multiplier, so truncation is small in operator norm, uniformly in $u$. Approximate each remaining continuous output multiplier uniformly by a trigonometric polynomial. There are finitely many components, so the combined error can be made less than half the original uniform lower bound. This proves the assertion by the Neumann criterion and uses no smooth Fourier decay assumption.

## 4. Diagonal trace and vertex jump identity

Write $\Pi_u$ for projection onto the permitted columns. Choose $C$ above the squared common upper bound of $A$ and fix a common positive lower bound for its restriction. Put
\[
 B_N=C^{-1}A^*\sum_{a=0}^N (I-AA^*/C)^a.
\]
On the original full column space and the whole output space, respectively,
\[
 \|B_N A-\Pi_u\|,\ \|AB_N-I\|\le \rho^{N+1}\quad\text{a.e. }u
 \tag{5}
\]
for some $\rho<1$, by the geometric-series identity and uniform lower bound on the invertible restriction. We need these finite polynomials in the matrix entries, not the pointwise inverse itself.

For a unit direction $v$ of a line and a perpendicular unit vector $w$, define the mixed-endpoint jump
\[
 J(f;x)=\lim_{\epsilon\downarrow0}
  \sum_{\sigma,\tau=\pm1}\sigma\tau
     f(x+\sigma\epsilon v+\tau\epsilon^2w).
\]
We prove
\[
  \sum_{x\in a+\Gamma} J(\mathbf1_\Omega;x)=0
    \quad\text{for every }a\in\mathbb R^2,\ v,w.        \tag{6}
\]
For piecewise polynomial functions on a locally finite line arrangement the limits use only interiors of cells: each of the four arcs misses every line for all sufficiently small positive $\epsilon$. At a point on at most one distinct line the sum is zero. Indeed a nonparallel line through the point selects sides by $\sigma$, and a parallel one by $\tau$; in either case a second sign sum cancels, and the polynomial within a cell has a unique limit there. Thus jumps are supported at intersections of pairs of nonparallel lines. For polygon indicators this is exactly the signed endpoint flag count for edges parallel to $v$, with one overall orientation convention. Changing values on the supporting lines does not change any limit.

For fixed $N$ define
\[
 C_{i,j,m}(u)=A_{i,j;m}(u)(B_N)_{m;i,j}(u),\quad
 f_N(u)=(B_N A)_{0,0}(u)=\sum_{i,j}C_{i,j,0}(u),
 \quad
 q_{i,j,N}(u)=(AB_N)_{i,j;i,j}(u)=\sum_m C_{i,j,m}(u).
\]
All sums are locally finite, by (3)–(4). For $g\in\mathbb Z^n$ the covariance
\[
 C_{i,j+P_i^Tg,m+g}(u+Vg)=C_{i,j,m}(u)
 \tag{7}
\]
follows by relabelling all intermediate rows and columns (rows of component $l$ shift by $P_l^Tg$). Put $K_i=\ker_{\mathbb Z}P_i^T$, $L_i=VK_i$, and choose a bounded half-open fundamental parallelepiped $D_i$ of $L_i$. It is a full lattice in $\mathbb R^d$ by (3), since $K_i$ is a rank-$d$ lattice in the complementary real kernel and $V$ maps this kernel invertibly. Let $J_i$ be a fixed finite set of representatives of $\mathbb Z^k/P_i^T\mathbb Z^n$. Each $q_{i,j,N}$ is $L_i$-periodic; for jumps we use its periodic definition on the full plane, not a truncation to $D_i$.

Cyclicity for this diagonal has two useful exact versions:
\[
 \begin{split}
 \int_{\mathbb R^d} f_N(u)\,du
   &=\sum_i\sum_{j_0\in J_i}\int_{D_i}q_{i,j_0,N}(u)\,du,\\
 \sum_{x\in a+\Gamma}J(f_N;x)
   &=\sum_i\sum_{j_0\in J_i}
       \sum_{x\in(a+\Gamma)\cap D_i}J(q_{i,j_0,N};x).   \tag{8}
 \end{split}
\]
For clarity, write $j=j_0+P_i^Tg$ with $g$ ranging over representatives modulo $K_i$. By (7) the summand $C_{i,j,0}(u)$ becomes $C_{i,j_0,-g}(u-Vg)$. The variable shift leaves Lebesgue measure or the given $\Gamma$-orbit unchanged. Partition the shifted variable as $u'=x+Vh$ with $x\in D_i$, $h\in K_i$; the summand becomes $C_{i,j_0,-g-h}(x)$. As $g,h$ vary, $-g-h$ runs once through $\mathbb Z^n$. The same calculation holds for the translation-covariant jump functional, evaluated before choosing representatives, so cutting a periodic cell creates no artificial boundary jumps. Only finitely many nonzero terms are moved: with $m=0$, only $|j|\le R$ is possible and support is bounded, while for fixed $j_0$ and bounded $x$ only bounded $m$ can occur, by the two simultaneous bounds on $Vm$ and $P_i^Tm$. The jump supports for these finitely many terms on compact sets are finite as detailed next.

Here is the uniform complexity bound despite a possibly dense projection $\Gamma$. On a fixed compact neighborhood of $\overline\Omega$ for $f_N$, or of $\overline D_i$ for the finitely many output diagonals in (8), each nonzero product in a matrix power traces a path of at most $2N+2$ matrix factors. Two successive input labels $m,m'$ sharing a row in component $l$ satisfy
\[
 |V(m-m')|\le\operatorname{diam}\Omega,\qquad
 |P_l^T(m-m')|\le2R.
\]
Thus $|m-m'|$ has a bound independent of $N,u$, by (3) and finiteness of the components. The first input label is $0$ or is bounded from the fixed output row and compact range of $u$ by (4). Therefore every relevant $|m|$ is at most $C'(1+N)$. The entire diagonal is polynomial inside cells of an arrangement of $O((1+N)^n)$ lines, the translates by these $Vm$ of the finitely many supporting lines of the polygonal pieces. This holds even if the number of products is exponential. There are at most $O((1+N)^{2n})$ intersection points, uniformly on the compact neighborhoods, including at seams. Almost-everywhere bounds in (5) hold throughout open cells by continuity. Thus the jump error from replacing each diagonal by its limiting function is at most $4\rho^{N+1}$ at each potentially contributing point. Multiplying by the polynomial count tends to zero, uniformly over every orbit, no matter how many orbit points are in a compact set. The input diagonal vanishes off $\overline\Omega$. Passing to the limit in (8) proves (6) and
\[
 |\Omega|=\sum_i [\mathbb Z^k:P_i^T\mathbb Z^n]\operatorname{covol}(L_i).
 \tag{9}
\]

## 5. A planar degree constraint

Take $d=2$ and choose an integral basis $a_i,b_i$ of $K_i$ oriented so that $\det(Va_i,Vb_i)>0$. In particular the sign in (9) is always positive. Let
\[
  z=\sum_i [\mathbb Z^k:P_i^T\mathbb Z^n]\,a_i\wedge b_i
    \in \bigwedge^2\mathbb Z^n .
\]
Two distinct components must satisfy
$\ker_{\mathbb R}P_i^T\cap\ker_{\mathbb R}P_j^T\ne\{0\}$. Otherwise $M=[P_i,-P_j]$ is surjective. With a linear right inverse $R$ the continuous map
\[
 z'\longmapsto -V^T\big(h_i(s)-h_j(t)\big),\qquad (s,t)=R z',
\]
takes a sufficiently large closed ball of $\mathbb R^n$ into itself because the functions are bounded and periodic. A fixed point, by Brouwer, gives equal lifted values in (3), contradicting disjointness. As the planes are rational they intersect over $\mathbb Q$ as well.

For completeness the rational 2-planes in question either share a line or all lie in one 3-space. If two are distinct, call their intersection $D$ and sum $U$. A third missing $D$ meets both in distinct lines, so lies in $U$. If there is such a third, every further plane containing $D$ meets that third outside $D$ and lies in $U$ too. If all planes coincide the first alternative holds. In the common-line case every bivector in the sum contains a common rational factor, and in a 3-space every bivector is decomposable over $\mathbb Q$ (eliminate using any nonzero coefficient). Equivalently every pair wedges to zero and $z\wedge z=0$. Hence $z$ is decomposable over $\mathbb Q$, and nonzero since its projected determinant is $|\Omega|>0$ by (9). Projecting its two rational factors gives (1). This proves Theorem B.

## 6. The nonlattice test

The $g_i$ in the statement are strictly angle ordered in a half-plane. They are $\mathbb Q$-independent, and so are all the $\det(g_i,g_j)$ with $i<j$, since the exponents $i+10rj$ for ordered pairs of distinct indices are all distinct and $\tau$ is transcendental. Put $G=\operatorname{span}_{\mathbb Q}\{g_1,\ldots,g_r\}$ and $H=G\cap\operatorname{span}_{\mathbb Q}\Gamma$. For a flag directed along $g_i$ take the normal pointing to the side of the later generators. The two parallel edges are
\[
 [a_i',a_i'+g_i],\quad [b_i',b_i'+g_i],\qquad
 a_i'=\sum_{j<i}g_j,\quad b_i'=\sum_{j>i}g_j.
\]
The mixed jumps are $+1,-1$ at the endpoints of the first and $-1,+1$ at those of the second. In the orbit of $a_i'$ a negative term must occur by (6). Thus for each $i$,
\[
 g_i\in\Gamma\quad\text{or}\quad
 \sum_{j>i}g_j-\sum_{j<i}g_j\in\Gamma.                    \tag{10}
\]
For any rational covector on $G$ annihilating $H$, write $c_j$ for its value at $g_j$. Whenever $c_i\ne0$, (10) gives $\sum_{j>i}c_j-\sum_{j<i}c_j=0$. Subtracting this equation for two consecutive nonzero entries shows they are negatives of one another. Thus every nonzero annihilator has coordinates in $\{0,\pm c\}$ for a single nonzero $c$ depending on it. The annihilator lies in finitely many rational lines; a vector space over an infinite field with this property has dimension at most one (two independent vectors give infinitely many distinct lines). Hence $\dim_{\mathbb Q}H\ge r-1$.

If the rational rank of $\Gamma$ is at most $r-1$, we have $\operatorname{span}_{\mathbb Q}\Gamma=H\subset G$. By (1), area is therefore the determinant of a simple bivector in $\bigwedge^2_{\mathbb Q}G$. But
\[
 |Z_r|=\sum_{i<j}\det(g_i,g_j).
\]
Indeed adding one segment increases area by its length times the orthogonal projection length of the previous sum, and projection lengths add. Since determinant is injective on $\bigwedge^2_{\mathbb Q}G$ by the independence already proved, the simple bivector must be $\sum_{i<j}g_i\wedge g_j$. Its square has coefficient $2(1-1+1)=2$ at $g_1\wedge g_2\wedge g_3\wedge g_4$, which is impossible. This proves the corollary. The same polygon cannot lattice multitile: summing its translates on a lattice to a constant directly gives (6) for that lattice by local finiteness, contradicting $\dim H\ge r-1>2$.

## 7. Comparison and scope

The jump argument proves the needed vertex balance **only for this compact transversal model**. It derives it from ordinary Fourier series and a norm-convergent polynomial inverse approximation, without passing to an ergodic stationary comparison space or using an assumption about the comparison on the full hull. It does not supersede a general stationary flag theorem where the latter is available. The extra area condition comes from the component degrees and embedded disjointness, not from the vertex balances alone. A general exponential Riesz basis need not have a compact smooth toral presentation at any rank; this proof excludes none of the presentations of rank $r$ or higher on the test polygon unless the effective orbit rank is at most $r-1$.

The method is related in motivation to cut-and-project duality and to the toral-transversality construction cited in §1. Whether a comparable strip equivalence or its consequences are already available in another formulation has not been exhaustively checked. The new negative test, if used, must be distinguished from both the classical existence theorem for zonotopes and from a nonexistence theorem for arbitrary bases.

The [Bohr almost periodic addendum](riesz-toral-ap.md) extends the same lower bound to the rational frequency rank of every Bohr almost periodic Riesz spectrum on these test polygons, by arbitrarily small perturbation rather than an exact smooth parametrization.
