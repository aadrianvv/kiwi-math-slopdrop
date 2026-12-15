# A non-contraction criterion for snowflakes of arbitrary metric spaces

Proposed proof, not externally reviewed. Uses the Euclidean interface construction from the [modulus threshold](PROOF.md) and strengthens the [doubling criterion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/sard-doubling-targets/SNOWFLAKES.md). The proof is given for the full metric scope here so that no doubling step has to be inferred.

Let $(Y,\rho)$ be a bounded metric space with at least two points, $d\ge2$ an integer, and $0<\theta<1$. Put
$$
D_{d,\theta}(Y)=\inf_F\{\operatorname{diam}F(Y):
 F:Y\to\mathbb R^d,\ |F(y)-F(z)|\ge\rho(y,z)^\theta\ \forall y,z\in Y\}.
$$
Set the value to $+\infty$ if no bounded such map exists. **No continuity or upper distortion bound is imposed on $F$.** Define, with closed balls in the original metric,
$$
\mathcal G_{d,\theta}(Y)=\sup_{\mu}\int_0^{\operatorname{diam}Y}
  t^{\theta-1}\int_Y \mu(B(y,t))^{-1/d}\,d\mu(y)\,dt ,
\tag{1}
$$
where the supremum is over **finitely supported probability measures**. Reciprocal powers need only be evaluated on the support.

**Theorem.** For every bounded metric space, without any doubling or regularity assumption,
$$
D_{d,\theta}(Y)\asymp_{d,\theta} \mathcal G_{d,\theta}(Y).
\tag{2}
$$

Thus there is an intrinsic necessary and sufficient condition for [Altaf and Csörnyei, *On the modulus of continuity of functions whose image has positive measure, and metric embeddings into* $\mathbb R^d$ *without shrinking*, Problem 3, p.4](https://arxiv.org/pdf/2504.06488#page=4) for **any prescribed distance given by a fixed snowflake power strictly between zero and one of a metric**. They treat a bounded-growth framework including the scalar Sard and homogeneous Cantor cases. We use their perimeter theme, but no bounded target branching or target-boundary condition. This is not a solution for unrestricted distance functions or of their general array Problem 4. For example, the theorem also applies to any bounded ultrametric $\sigma$ as the prescribed distance (take $\rho=\sigma^2$ and $\theta=1/2$). The same formula at $\theta=1$ would fail on a $d$-cube: equally weighted uniform grids make (1) unbounded, although the identity works.

The non-doubling issues are different in the two directions. In the lower bound, a net of all points need not give a bounded-overlap cover. We use only points where the test probability is locally doubling, and compare missing scales with finer ones. For the upper bound we build a tree **from the leaves up**, choosing centers by subtree mass. The test probability used to pay for the tree is then built from the excess masses of all its nodes. A binary packing step makes the Euclidean box construction independent of the branching numbers.

## 1. Normalization

Scale $\rho$ so that $\operatorname{diam}Y=1$; both sides of (2) scale by the same factor. Write
$$
p=1/\theta,\quad q=(d-1)/d,\quad B=128,\quad
r_i=B^{-i},\quad W_i=r_i^p \qquad(i\ge0).
$$
For a finite probability $\mu$ put
$$
a_i(y)=r_i\,\mu(B(y,16W_i))^{-1/d},\qquad
A_i=\int a_i\,d\mu,\qquad H_{j,N}=\sum_{i=j}^N A_i.
\tag{3}
$$
Here and below “finite probability” means finitely supported. Uniformly in $\mu$, $\sum_{i\ge0}A_i$ is comparable to the integral in (1) for that measure. Split at $16W_i$: the ball factor is between the endpoint values and the weight integral on successive bands is comparable to $r_i$, with the initial interval $[16W_1,1]$ contributing at least a fixed positive constant and $A_0=1$.

## 2. Lower bound: good centers and interfaces

Let $X$ be a finite nonempty subset of $Y$ and $F$ satisfy the distance lower bound on $X$. With $C_d=100\sqrt d$, write $K=C_d F(X)$ and $f:K\to X$ for the inverse of $C_d F$. Thus
$$
\rho(f(x),f(x'))\le (|x-x'|/C_d)^p .
$$
Take any probability $\mu$ supported on $X$. Choose $N$ large enough that $16W_N$ is strictly below every positive distance in $X$. We claim, for every $0\le j\le N$,
$$
V_j(K):=|\{x:\operatorname{dist}(x,K)\le C_d r_j\}|
\ \ge\ c\, H_{j,N}(\mu)^d.
\tag{4}
$$
Volume is $d$-dimensional. Constants are uniform in $X,F,\mu,N$; in particular the same terminal cutoff is valid for every subset of $X$.

Fix $P=(2B)^d$. Call $y$ in the support good at level $i$ if
$$
\mu(B(y,16W_i))\le P\mu(B(y,W_i/4)).
$$
Every support point is good at $N$. At a bad level $i<N$, since $16W_{i+1}\le W_i/4$,
$$
a_i(y)\le B P^{-1/d}a_{i+1}(y)=\tfrac12 a_{i+1}(y).
$$
Thus, writing $G_i$ for the good points,
$$
\sum_{i=j}^N a_i(y)\mathbf 1_{G_i}(y)\ge\tfrac12\sum_{i=j}^N a_i(y).
$$

At each level $i$ choose a maximal $W_i$-separated net $Z_i$ of the good points only. Use strict separation $>W_i$. Its $W_i$-balls cover the good points, and its $4W_i$-balls have overlap at most $P$ **everywhere in $Y$**. Indeed for centers whose enlarged balls contain a common point, the disjoint balls of radii $W_i/4$ all lie in the $16W_i$-ball about any of those centers. Apply goodness at the center with smallest small-ball mass. Write
$$
K_z=K\cap f^{-1}(B(z,W_i)),\qquad m_z=\mu(B(z,W_i)),\qquad z\in Z_i .
$$
For $i<N$,
$$
\sum_{z\in Z_i} r_i m_z^q\le P B A_{i+1}.
\tag{5}
$$
In fact, for $y\in B(z,W_i/4)$ one has $\mu(B(y,16W_{i+1}))\le m_z$, and the small ball has mass at least $m_z/P$. Integrate on the disjoint small balls.

Use the truncated Whitney construction in [§2 of the modulus note](PROOF.md) with $\omega(t)=(t/C_d)^p$ and dyadic levels $7j$ through $7N$, taking target cuts only at levels $7i$ ($j\le i\le N$), with the centers $Z_i$ above. Fix an integer $L\ge1$ with $C_d B^{-L}\le1$. Here are the precise estimates we use:
$$
|E_{i,z}|\ge V_{i+L}(K_z),\qquad
\sum_{i=j}^N r_i\,\mathbb E\sum_{z\in Z_i}P_{\partial}(E_{i,z})\le C V_j(K).
\tag{6}
$$
For clarity, the construction labels each maximal dyadic cube by the image of a nearest point of $K$. At level $7i$ take the union of cubes of side $\le r_i$ with labels within $TW_i$ of $z$ for $T$ uniform on $[3,4]$. It contains the $r_i$-neighborhood of $K_z$, giving the first bound. In the estimate for exposed face areas $P_{\partial}$, the only target overlap used is that of the $4W_i$-balls at a label. No covering of bad points is needed. An interior interface of larger side $h\le r_i$ is separated with probability at most $h^p/W_i$ for any relevant center. The total charge over coarser cuts, per unit cube volume, is bounded since
$$
\sum_{i:\,r_i\ge h} (r_i/h)(h^p/W_i)
=\sum_{i:\,r_i\ge h}(h/r_i)^{p-1}\le C_p .
$$
Exterior faces occur only for cubes of side $r_i$. This gives the stated area estimate exactly as in that note.

## 3. Lower bound: local tail induction

Write $g_i(y)=a_i(y)$ on good points and $0$ otherwise. We have $a_i\le r_i m_z^{-1/d}$ on $B(z,W_i)$, so
$$
\int\sum_{i=j}^N g_i^d\,d\mu\le\sum_{i=j}^N r_i^d\# Z_i\le C V_j(K).
\tag{7}
$$
For the last inequality use Euclidean isoperimetry: $E_{i,z}$ contains a ball of radius $r_i$, hence has boundary area at least $c_1 r_i^{d-1}$. Apply the area estimate.

Prove (4) by induction on $N-j$, for all finite sets and all such probabilities simultaneously. For $j=N$ use (7) and terminal goodness. Write $H=H_{j,N}$ and
$$
T_i(y)=\sum_{\ell=i+L}^N a_\ell(y)
$$
with empty sums zero. Let $\mu_z$ be the normalized restriction of $\mu$ to $B(z,W_i)$, a probability supported on $f(K_z)$. Since $\mu_z(B(y,t))\le\mu(B(y,t))/m_z$,
$$
H_{i+L,N}(\mu_z)\ge m_z^{1/d}\int T_i\,d\mu_z
$$
if $i+L\le N$. Applying (6), the induction hypothesis on $K_z$ (with its own test probability), and isoperimetry, we get
$$
P_{\partial}(E_{i,z})\ge c_2 c^q m_z^q
            \left(\int T_i\,d\mu_z\right)^{d-1}.
$$
For $w_{i,z}=r_i m_z^q$, summing over $j\le i\le N-L$ and $z\in Z_i$ yields
$$
\sum_{i,z}w_{i,z}\left(\int T_i\,d\mu_z\right)^{d-1}
\le C c^{-q} V_j(K),\qquad
\sum_{i,z}w_{i,z}\le C H ,
$$
the second estimate by (5). Cover the good points and then use Hölder:
$$
\begin{aligned}
\int\sum_i g_i T_i\,d\mu
&\le\sum_{i,z}w_{i,z}\int T_i\,d\mu_z\\
&\le C H^{(d-2)/(d-1)}(c^{-q} V_j(K))^{1/(d-1)} .
\end{aligned}
\tag{8}
$$
For $d=2$ the last step just uses the first estimate on the weighted sums. By (7) and interpolation on the product of counting measure and $\mu$,
$$
\int\sum_i g_i^2\,d\mu\le C H^{(d-2)/(d-1)} V_j(K)^{1/(d-1)} .
\tag{9}
$$
All unqualified scale sums run from $j$ through $N$. In $(\sum_i g_i)^2$ the pairs fewer than $L$ indices apart are bounded in total by $2L\sum_i g_i^2$, and the remainder by $2\sum_i g_i T_i$. By the pointwise good-scale bound, Jensen and (8)–(9), for $0<c\le1$,
$$
H^2\le 4\int\Big(\sum_i g_i\Big)^2\,d\mu
\le C H^{(d-2)/(d-1)}(c^{-q} V_j(K))^{1/(d-1)}.
$$
Hence $V_j(K)\ge c_3 c^q H^d$, closing the induction for sufficiently small fixed $c$ since $q<1$.

Given a bounded non-contraction on $Y$, apply (4) with $j=0$ on the support of an arbitrary finite probability. The $C_d$-neighborhood of its dilated image has volume $O_d((\operatorname{diam} F(Y))^d)$ since $\operatorname{diam}F(Y)\ge1$. Let $N\to\infty$ and take the supremum. This proves necessity in (2).

## 4. Upper bound: building and paying for a tree

Take a finite nonempty $X\subset Y$. Choose $N$ such that the points of $X$ are pairwise more than $W_N$ apart. They are the leaves of level $N$; the center of each leaf is its point. All nodes have a number $C_v$ and mass $M_v$ given recursively by
$$
C_v=r_i+\Big(\sum_{w\text{ child of }v} M_w\Big)^{1/d},
\qquad M_v=C_v^d
\quad(v\text{ at level }i),
\tag{10}
$$
with an empty sum zero.

Given the nodes of level $i+1$, group them into parents as follows. Choose a remaining child of largest mass and make its center the center of a new level-$i$ parent $v$. Assign to $v$ **all** remaining children whose centers are within $W_i$ of this center; remove them and repeat. The chosen child $w(v)$ has largest child mass in its group. The level-$i$ centers have mutual distances $>W_i$, and there is one root since $W_0=1$. Every descendant center of a level-$i$ node lies within $2W_i$ of its center by geometric summation.

Give each node $v$ an excess
$$
e_v=M_v-\sum_{w\text{ child of }v}M_w
=C_v^d-(C_v-r_i)^d .
$$
Put an atom of mass $e_v$ at its center $z_v$, adding coincident atoms. This defines a measure $\nu$ on $X$. The mass contributed by a whole subtree rooted at $v$ is exactly $M_v$. In particular $\nu(X)=M_{\rm root}=M$, and
$$
r_i M_v^q\le e_v\le d r_i M_v^q,\qquad
S:=\sum_{i=0}^N r_i\sum_{v\text{ at }i} M_v^q
\quad\text{satisfies}\quad S\le M\le d S .
\tag{11}
$$

We estimate $S$ by (1) for the **single** probability $\mu=\nu/M$. Write $S_i=r_i\sum_{v\text{ at }i}M_v^q$ and $S_{N+1}=0$.

First take $0<\eta<1/2$. If a nonterminal $v$ has both $e_v<\eta M_v$ and $M_{w(v)}<\eta M_v$, then
$$
\sum_{w\text{ child of }v} M_w^q
\ge (1-\eta)\eta^{-1/d}M_v^q.
$$
The total contribution of such nodes to $S$ is at most $2B\eta^{1/d} S$, which is at most $S/4$ for a sufficiently small fixed $\eta$. Every other node, including each leaf, has
$$
\nu(B(z_v,W_i/32))\ge\eta M_v,
\tag{12}
$$
since either its own atom suffices or its chosen child's whole subtree is within $2W_{i+1}\le W_i/32$ of the center.

Next use the disjoint balls $U_v=B(z_v,W_i/8)$ at any one level $i$. A subtree rooted at level $i+1$ can have center atoms in at most one such ball: its center set has diameter at most $4W_{i+1}$, whereas the balls are separated by at least $3W_i/4$. Atoms from levels $\ell\le i$ are each in at most one ball as well. By subadditivity of the $q$-power,
$$
\sum_{v\text{ at }i}\nu(U_v)^q
\le\sum_{w\text{ at }i+1} M_w^q+
  \sum_{\ell=0}^i\sum_{u\text{ at }\ell}e_u^q ,
$$
where the first sum is empty at $i=N$. Multiplying by $r_i$ and summing gives an upper bound $(B+B/(B-1))S$, since $e_u\le M_u$. Thus the nodes with $\nu(U_v)>H_0 M_v$ contribute at most $S/4$ for a sufficiently large fixed $H_0$.

The remaining nodes, satisfying both (12) and $\nu(U_v)\le H_0 M_v$, account for at least half of $S$. For $y\in B(z_v,W_i/32)$ we have $B(y,16W_{i+2})\subset U_v$. Using the disjointness at level $i$,
$$
\begin{aligned}
r_{i+2}\int \nu(B(y,16W_{i+2}))^{-1/d}\,d\nu(y)
&\ge B^{-2}\eta H_0^{-1/d}\,r_i
       \sum_{\substack{v\text{ remaining}\\\text{at }i}}M_v^q .
\end{aligned}
$$
Summing and normalizing $\nu$ to $\mu$ yields
$$
M\le dS\le C M^q\sum_{i\ge0} A_i(\mu)
\le C' M^q\mathcal G_{d,\theta}(Y).
$$
Consequently $C_{\rm root}=M^{1/d}\le C'\mathcal G_{d,\theta}(Y)$.

## 5. Packing nodes of arbitrary degree

We give the details, since simply leaving one gap per child across the entire parent face does not give a uniform bound.

Write $D_v=C_v-r_i/2$ at level $i$. We will assign axis-parallel boxes of volume $D_v^d$, starting with a cube of side $D_{\rm root}$. There is a fixed $\beta>0$ depending only on $d,B$ such that at every parent the children fit in the assigned box with pairwise distance at least $\beta r_i$. Aspect ratios are unrestricted.

To prove this, fix a parent at level $i$ and form an auxiliary binary tree with leaves its children $w$, of weights $M_w$. Give each auxiliary node $u$ total leaf weight $m_u$. Split each non-singleton group into two so that every **non-leaf** child has mass at most $2m_u/3$. If a weight exceeds $2m_u/3$, isolate it. Otherwise use a weight in $[m_u/3,2m_u/3]$ if available, or accumulate weights smaller than $m_u/3$ until their sum reaches $m_u/3$.

For any auxiliary subtree,
$$
\sum_{u\text{ internal in subtree}} m_u^q
\le C_* \sum_{w\text{ leaf in subtree}} M_w^q .
\tag{13}
$$
Indeed, distribute $m_u^q$ among descendant leaves proportionally to $M_w$. On each leaf's chain of internal ancestors, $m_u^{-1/d}$ grows geometrically toward the leaf and is at most $M_w^{-1/d}$.

Set $T_w=D_w$ for auxiliary leaves and
$$
T_u=\beta r_i+(T_{u_1}^d+T_{u_2}^d)^{1/d}
$$
at internal nodes. We claim $T_u^d\le m_u$. For a leaf the spare volume is at least
$$
M_w-D_w^d\ge\tfrac12 r_{i+1} M_w^q.
$$
At an internal node, assuming the claim for proper descendants and $\beta\le1/B$, the increment $T_u^d-T_{u_1}^d-T_{u_2}^d$ is at most $d2^{d-1}\beta r_i m_u^q$, by the mean value theorem and $m_u^{1/d}\ge r_{i+1}$. Sum these increments through the subtree, using (13). They fit within the spare leaf volumes as soon as $d2^{d-1} C_* \beta\le1/(2B)$. This proves the claim by induction.

At the auxiliary root the resulting volume is at most $\sum_w M_w=(C_v-r_i)^d\le D_v^d$. Place a subbox of this volume inside the parent. At an internal auxiliary node cut perpendicular to a longest side of its box. The face area is at most $T_u^{d-1}$, and the spare volume
$$
T_u^d-(T_u-\beta r_i)^d\ge \beta r_i T_u^{d-1}
$$
allows two slabs with the prescribed volumes and a gap $\beta r_i$. Continuing gives all child boxes and the asserted separation. For one child simply take a subbox, without a gap.

Select a point in each terminal box. Two distinct leaves splitting at level $i$ have original distance at most $4W_i$ and their assigned points are separated by $\beta r_i$. Dilation by $4^\theta/\beta$ therefore produces a non-contraction, since $W_i^\theta=r_i$. This works inside a cube of side at most $C\mathcal G_{d,\theta}(Y)$ uniformly over finite $X$.

Finally if (1) is finite, take the product of copies of a single closed cube of this side indexed by $Y$. The closed constraints on pairs have the finite intersection property by the finite constructions. Compactness supplies a map on the entire set. This proves (2), including the infinite case.
