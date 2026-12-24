# A scalar maximum for the polygon constant and the Liu–Zong limits

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Use the notation of [*The logarithmic constant for inequivalent convex lattice polygons*](PROOF.md) (the main proof) and [*Arithmetic dominance and the typical lattice width at fixed area*](ROW-EXCESS.md) (the arithmetic addendum). In particular $\mathfrak c$ is the constant in the logarithmic count at area $A$, using the scale $A^{1/3}$ and natural logarithms. We first reduce that constant to a scalar maximum, and only afterwards count centrally symmetric polygons.

## 1. Statements

Put $Z=\zeta(3)/\zeta(2)$, and define the strictly decreasing bijection $G:(0,\infty)\to(0,\infty)$ and its inverse $Q$ by
$$
G(q)=\sum_{n\ge1}\varphi(n)[-\log(1-e^{-nq})],\qquad Q=G^{-1}.
$$
Define
$$
R(a)=\sqrt a\int_0^1 Q(a t(1-t))\,dt,\qquad a>0.
$$

**Theorem 1.** There is an interior maximum and
$$
\boxed{\displaystyle
\mathfrak c=3\left(2\max_{a>0} R(a)^2\right)^{1/3}.}
\tag{1}
$$
In the main proof's variational formula the same supremum is obtained using only centrally symmetric row densities and no deterministic edges.

For the next statement write $\kappa(2,w)$ for the number of affine lattice classes of full-dimensional convex lattice polygons with exactly $w$ lattice points, including the boundary. A star denotes the corresponding count for centrally symmetric polygons. Write $v^*(2,m)$ for the starred count at area $m/2$.

**Theorem 2.** In [Liu and Zong, *On the classification of convex lattice polytopes*, Problem 1](https://arxiv.org/pdf/1103.0103#page=11) and [Remark 2](https://arxiv.org/pdf/1103.0103#page=8), the limits are
$$
\boxed{\displaystyle
\lim_{w\to\infty} w^{-1/3}\log\kappa(2,w)=\mathfrak c,\qquad
\lim_{\substack{w\to\infty\\w\ {\rm odd}}} w^{-1/3}\log\kappa^*(2,w)=\frac{\mathfrak c}{2},\qquad
\lim_{\substack{m\to\infty\\m\ {\rm even}}}m^{-1/3}\log v^*(2,m)=\frac{\mathfrak c}{2^{4/3}}.}
\tag{2}
$$
The paper takes $w$ odd in the starred case. This is the lattice-center convention: for central symmetry the lattice points pair off except for the center if it is integral. With arbitrary centers in $\tfrac12\mathbb Z^2$, even cardinalities are also possible, and the same starred cardinality limit holds on even $w$. The starred area limit is the same under either convention.

## 2. A two-chain upper bound

We use the row reference measure $\omega=\sum_{n\ne0}(\varphi(|n|)/|n|)\,dx\,\delta_n(dy)$ and the entropy $\mathcal E(r)=(1+r)\log(1+r)-r\log r$. Take admissible closed data
$$
M=\rho\omega+\sum_j\delta_{a_j}
$$
in the main proof. Divide the nonhorizontal edges into the upwards and downwards chains. For either chain push the measure $|y|\,dM(x,y)$ to the scalar slope coordinate $u=x/y$. The resulting measures $\mu_+,\mu_-$ have the same total mass $H$ by closure. It is positive since the area is positive. Write $F_\pm(u)=\mu_\pm((-\infty,u])$.

**Area.** Within each chain the slope coordinate decreases in counterclockwise order. Two ordered edges with coordinates $u>u'$ contribute $(u-u')|y|\,|y'|$ to the determinant sum. Hence the internal area contribution is
$$
\frac12\iint_{u>u'}(u-u')\,d\mu_\pm(u)d\mu_\pm(u')
=\frac12\int_{\mathbb R} F_\pm(u)(H-F_\pm(u))\,du
\tag{3}
$$
by writing $u-u'$ as the length of the interval between them. Let $l_+,l_-$ be the total positive and negative horizontal edge lengths. In cyclic order the four block vectors are
$$
(l_+,0),\quad (X,H),\quad (-l_-,0),\quad (Y,-H),
\qquad X+Y=l_--l_+.
$$
Their pairwise determinant sum in order equals $H(l_++l_-)$. Thus the full area is the sum of (3) over the two chains plus $H(l_++l_-)/2$. In particular the sum of the two chain integrals without the factors $1/2$ is at most $2$.

**Entropy.** On one chain use the row densities $r_n(u)=\rho(nu,n)$ on the upwards chain, or $r_n(u)=\rho(-nu,-n)$ on the downwards chain, for $n\ge1$. The density of the absolutely continuous part of the corresponding $\mu$ is
$$
m(u)=\sum_{n\ge1}n\varphi(n)r_n(u).
$$
The entropy density in $u$ is $\sum_n\varphi(n)\mathcal E(r_n(u))$. For any $q>0$ the geometric-series inequality gives
$$
\sum_n\varphi(n)\mathcal E(r_n(u))\le q\,m(u)+G(q),
\tag{4}
$$
with equality when $r_n=(e^{nq}-1)^{-1}$ for every $n$. Choose $q=Q(\lambda F(u)(H-F(u)))$ for $\lambda>0$ wherever $0<F(u)<H$. The entropy is zero almost everywhere on the rest. Since $F$ has only finitely many jumps and is absolutely continuous between them,
$$
\int_{\{0<F<H\}} Q(\lambda F(u)(H-F(u)))\,m(u)\,du
\le \int_0^H Q(\lambda v(H-v))\,dv.
$$
This is change of variables on the continuity intervals, omitting the nonnegative contributions of the ranges skipped by jumps. One can truncate the integrand before using the substitution and then increase the truncation.

By (3), the total entropy of both chains is bounded above by
$$
2\left(\lambda+\int_0^H Q(\lambda v(H-v))\,dv\right)
=2\left(\lambda+\frac{R(\lambda H^2)}{\sqrt\lambda}\right).
\tag{5}
$$
No symmetry is assumed here. Let $R_*=\sup_{a>0}R(a)$. Using the arithmetic addendum's result that the row supremum equals $\mathfrak c$, then minimizing in $\lambda$, gives
$$
\mathfrak c\le 3(2R_*^2)^{1/3}.
\tag{6}
$$

## 3. Attainment of the scalar maximum and sharpness of the bound

All defining series for $G$ and its derivatives converge locally uniformly for $q>0$. At infinity $G(q)\sim -G'(q)\sim e^{-q}$. As $q\downarrow0$, one has $q^2 G(q)\to Z$. Indeed
$$
\sum_{n\ge1}\varphi(n)e^{-nx}
=\sum_{j\ge1}\mu_{\rm Mob}(j)\frac{e^{-jx}}{(1-e^{-jx})^2}.
$$
After multiplication by $x^2$ the summands are dominated by $1/j^2$ and the sum tends to $1/\zeta(2)$. Expanding the logarithms in $G$ and using domination by a constant times $\sum j^{-3}$ proves the assertion.

Consequently $Q(z)\sim\log(1/z)$ and $-zQ'(z)\to1$ as $z\downarrow0$, while $\sqrt z\,Q(z)\to\sqrt Z$ as $z\to\infty$. These estimates justify continuity and differentiation of $R$ on compact positive intervals by domination near the two endpoints of integration. They give
$$
\lim_{a\downarrow0}R(a)=0,\qquad
\lim_{a\to\infty} R(a)=\pi\sqrt Z,
$$
by dominated convergence using the boundedness of $\sqrt z\,Q(z)$ and $\int_0^1[t(1-t)]^{-1/2}dt=\pi$. The strict lower bound $\mathfrak c>3(2\pi^2 Z)^{1/3}$ proved in the arithmetic addendum, together with (6), implies $R_*>\pi\sqrt Z$, so it is attained at an interior $a_*$.

Write $I(a)=R(a)/\sqrt a$. At the maximum, $I(a_*)+2a_* I'(a_*)=0$. Set
$$
\lambda=(R_*/2)^{2/3},\qquad H=\sqrt{a_*/\lambda},\qquad
q(v)=Q(\lambda v(H-v)),\qquad
w(v)=-Q'(\lambda v(H-v))\quad (0<v<H).
$$
In particular $w(v)>0$. The choice of $H,\lambda$ gives
$$
\int_0^H v(H-v)w(v)\,dv
=-H^3 I'(a_*)=\frac{R_*}{2\lambda^{3/2}}=1.
\tag{7}
$$
The increasing function $u(v)=\int_{H/2}^v w(z)\,dz$ maps $(0,H)$ onto $\mathbb R$ because $w$ has reciprocal endpoint singularities. Write $v=F(u)$ for its inverse.

On the upwards chain take $r_n(u)=(e^{nq(F(u))}-1)^{-1}$, and on the downwards chain take its central reflection. The upwards mass density is
$$
\sum_{n\ge1} n\varphi(n)r_n(u)=-G'(q(F(u)))=\frac1{w(F(u))}=F'(u).
$$
Thus the chain has mass $H$ and cumulative function $F$ exactly as required. Its total edge length is finite since
$$
\int_0^H |u(v)|\,dv
=\int_0^H\min(v,H-v)w(v)\,dv\le \frac2H.
$$
The associated measure on edge space also has finite mass because $|y|\ge1$. The two chains are negatives and hence closed as a pair, with no horizontal edges. Equation (3) is valid by finite first moments. By (7) the two half-contributions sum to area one. Equality holds in (4), the substitution skips nothing, and (5) now equals $3(2R_*^2)^{1/3}$.

These densities need not themselves be step data. Truncate to finitely many row pairs and bounded intervals in the horizontal edge coordinate away from zero. On each row use finer and finer interval partitions, with the infimum of the density on each piece, and impose central reflection on the paired row. The same values on thin rectangular cells about the chosen rows, with horizontal boundaries at noninteger heights, are admissible step densities. They converge almost everywhere from below in the sense of pointwise domination, and the entropies converge by domination by the finite entropy just computed. Total first moments converge in the weighted $L^1$ sense, so the areas converge by the bound $|\det(z,z')|\le |z|\,|z'|$. In fact each area is at most one by the nonnegative internal determinant formula for the two chains and absence of horizontal contributions. They are positive from some point on. This proves sharpness of (6) within the main proof's class, including the symmetric restriction claimed in Theorem 1.

## 4. Counting the starred upper bound

The entropy comparison above concerns a geometric density, not the number of independent choices in a symmetric polygon. A centrally symmetric polygon has exactly equal multiplicities of each pair of opposite primitive directed edges. Conversely such a closed list gives a centrally symmetric polygon by angular ordering.

Let $H^*(A)$ count centrally symmetric classes of area exactly $A$, allowing any center for an upper bound. In the box and truncation proof of the main proof, §5, take the cutoffs invariant under reflection through the origin and partition the retained cells in opposite pairs $U,-U$. There are equal numbers of slots in each pair and identical total multiplicities in a realizing symmetric polygon. Thus the stars-and-bars logarithm is paid only once for each pair. The tail bound is unchanged. For clarity, for cell masses $m_U$ and the limiting reference measure $\omega$ in the applicable regime, the analogue of (9) in that proof is
$$
\limsup_{A\to\infty} A^{-1/3}\log H^*(A)
\le \epsilon+\frac12\sum_{\omega(U)>0}\omega(U)\mathcal E(m_U/\omega(U)).
$$
The thin regime has zero rate as before. The same construction from a realizing polygon, retaining discarded vectors as atoms, gives area within $\epsilon$ of one. In fact it stays closed by symmetry. Rescaling to area at most one bounds the sum by $\sqrt{1+\epsilon}\,\mathfrak c$. Let $\epsilon\downarrow0$.

By Pick's theorem a polygon of cardinality $w$ has area below $w$, and there are at most $2w$ possible half-integer areas. The just-proved upper bound and the unrestricted main proof give the corresponding upper constants in (2). For $v^*(2,m)$ the extra factor $2^{-1/3}$ is due to the convention $A=m/2$.

## 5. Lower counts at prescribed cardinality and at starred area

Start from symmetric step densities of entropy arbitrarily near $\mathfrak c$ supplied by §3. They avoid a fixed open sector around each horizontal ray. Use the row scaling of the main proof: $T^3=w$ for cardinality and $T^3=A$ for area, $S_x=T^2$, $S_y=T$. Edges in physical coordinates are normalized by dividing the two coordinates by $S_x,S_y$.

We spell out the modifications to the exact-area construction in §4 of the main proof. Add a tiny pair of opposite vertical vectors, one marked as a reserve for the nonsymmetric construction, and a small opposite pair $\pm(b,0)$ of baselines. All nonbaseline vectors miss the sectors $|y|<\gamma|x|$ for some $\gamma>0$. The new area $A_0$ is positive and at most $1+2\epsilon$ for sufficiently small added vectors. Choose $0<\kappa<\gamma/1000$ with $\kappa b^2<\epsilon$, and multiply density and edge lengths as in that proof by
$$
c=\sqrt{(1-\kappa b^2)/A_0}\ge1/2.
$$
The resulting entropy is at least $(1-O(\epsilon))$ times the original entropy.

Use opposite refinements into small cells, assigning to each its prescribed total multiplicity rounded down. In the unrestricted construction make the choices in opposite cells independently; for the starred construction make choices in just one per pair and reflect exactly in the other. The primitive-slot and composition estimates in the main proof give normalized logarithms tending to the scaled entropy in the first case and **half** of that entropy in the second. Use physical baselines $\pm(B,1)$, $B$ a nearest integer to $cbS_x$. In the unrestricted case round one vertical vector and choose the other by exact closure as in the main proof. In the starred case round the vertical pair symmetrically, giving automatic closure.

For symmetry about a lattice point it remains to enforce parity. The center of a centrally symmetric polygon with one vertex at the origin is half the sum of a half-cycle of edges, containing one from each opposite pair, counted with multiplicity. Modulo two their signs do not matter. If necessary add one extra pair $\pm e$ with $e$ chosen from
$$
(1,1),\quad(1,2),\quad(0,1)
$$
to set this sum to zero modulo two, or to a prescribed nonzero parity for an even cardinality. These pairs have vanishing normalized lengths and lie outside the spare sectors for large $T$.

The same cell-moment and angular-sector estimate as in §4 of the main proof ensures, uniformly over assignments for sufficiently fine fixed cells and then sufficiently large $T$, that the preliminary polygon $P_0$ satisfies
$$
\tfrac12\kappa b^2 T^3 \le T^3-|P_0|\le \tfrac32\kappa b^2 T^3 .
\tag{8}
$$
Here $|P_0|$ denotes **area**. Only the two baselines are in $|y|<(\gamma/2)|x|$ in normalized coordinates. The reserve perturbation stays near the prescribed vertical vector. All normalized lengths are bounded in total.

**Exact cardinality.** Attach a triangle along the positive baseline, in coordinates relative to its starting point, with apex
$$
(\lfloor B/2\rfloor,-h),\qquad h=\lfloor 8\kappa b S_y/c\rfloor,
$$
and attach the opposite reflected triangle along the opposite baseline in the starred case. The absolute slopes of the new edges in normalized coordinates are at most $3(h+1)S_x/(B S_y)\le24\kappa/c^2+o(1)<\gamma/2$. Thus the new edges are in strict angular order in the respective free sectors. Each triangle increases the area by $(hB+\lfloor B/2\rfloor)/2=(4\kappa b^2+o(1))T^3$. The enlarged polygon $P_1$ is convex, and clipping along the replaced baseline lines recovers $P_0$. Indeed the original supporting lines except for the replaced ones remain supporting lines of $P_1$ by angular order, and all old vertices are retained.

Both polygons have physical perimeter $O(T^2)$, so by Pick's theorem their cardinalities differ from their areas by $O(T^2)$. By (8) the desired cardinality $w=T^3$ lies strictly between their cardinalities for large $T$. While the current hull has too many lattice points, remove a vertex outside $P_0$ from its set of lattice points and take the convex hull of those remaining. Such a vertex exists unless the hull equals $P_0$. Exactly one lattice point is lost since a vertex is not in the convex hull of the rest. For the starred problem remove an opposite pair at each step. The center remains fixed and both extreme points are lost; the parity was chosen for precisely this purpose. Thus one reaches an intermediate lattice polygon of cardinality exactly $w$.

**Exact starred area.** Here $T^3=A=m/2$ is an integer. The preliminary centrally symmetric polygon has integer area: its signed edge list consists of one half-cycle and its negative in the same order, so the cross determinant sum is zero and the two internal contributions to doubled area coincide. Set $D=A-|P_0|\in\mathbb N$. Apply the three-edge chain of the main proof, §4, to the positive baseline with prescribed added *doubled* area $D$, and use the opposite reflected chain on the other baseline. Explicitly take
$$
h=\left\lfloor D/(1.4 B)\right\rfloor,\quad
m'=\operatorname{nearest\ integer}\big((D-0.7B)/h-B\big),\quad
x_2=D-h(B+m'),\quad x_1=x_2-m'.
$$
The intermediate vertices are $(x_1,-h),(x_2,-h)$ in the baseline coordinates. By (8), $h\asymp S_y$ and $h/B\to0$, so $x_1/B\to0.3$, $x_2/B\to0.7$. Absolute normalized slopes are at most $4(h+1)S_x/(B S_y)<\gamma/2$ for large $T$. The added doubled area per chain is $h(B+x_2-x_1)+x_2=D$. Together the two chains give area exactly $A$, preserving the chosen center.

**Recovery.** In either construction the final polygon contains $P_0$ and is contained in the enlargement by the caps, so clipping along the specified original baseline lines recovers $P_0$. After translating one vertex to the origin, all coordinates are $O(T^2)$, and there are only polynomially many positions of baseline endpoints and auxiliary vectors. Given those and $P_0$, subtracting the auxiliary directed-edge multiplicities recovers the cell assignments. Each equivalence class has polynomially many placements in the same box, by fixing images of three affinely independent vertices. Thus all losses cost $O(\log T)$ in log count. Letting the scaled entropy approach $\mathfrak c$ proves (2).
