# A dimension-one Cantor subset of the sphere with the full distance interval at every point

**Theorem.** There is an antipodally symmetric compact Cantor set $X\subset S^2$ of Hausdorff and upper box dimension exactly one such that
\[
\{|x-y|:y\in X\}=[0,2]\quad\text{for every }x\in X.
\]
In fact the examples can have any prescribed Hausdorff dimension $s\in[1,2]$, and have zero spherical area if $s<2$. Dimension one is necessary for the full pinned interval, by the Lipschitz distance-to-$x$ map.

**Scope and prior.** The distance-spectrum definition of metric homogeneity is from [Grünbaum–Kelly 1968, pp.183–186](https://faculty.washington.edu/moishe/branko/BG61%20Metrically%20homogeneous%20sets.pdf), and [Croft–Falconer–Guy §G2, printed p.169 (1991)](https://dokumen.pub/unsolved-problems-in-geometry-unsolved-problems-in-intuitive-mathematics-1nbsped-9781461269625-9781461209638.html) asks for a full compact-set classification in $d\ge3$. The theorem supplies a sharp dimensional phenomenon within the three-dimensional case, not the classification. Their planar result excludes an infinite compact Cantor example in ambient dimension two. The relevant [Simon–Taylor pinned-distance theorem](https://arxiv.org/abs/1707.01420) gives nonempty interior of each pinned distance set for sufficiently thick plane Cantor products, not a common full interval. Here one product factor may have dimension zero and thickness zero. The mechanism replaces gap-lemma thickness by a uniform budget on the Bernoulli mass lost to the exceptionally short gaps of the other factor.

## 1. A graph-hitting budget

Let $I_0=[-1/10,1/10]$ have length $W$. Choose a two-end Cantor set $A\subset I_0$: each stage-$j$ cylinder interval has common length $\ell_j$, with $\ell_0=W$, $0<\ell_{j+1}<\ell_j/2$, and the two children retain the two endpoints. For the dimension-one example take $\ell_j=W 2^{-j(j+1)}$. In particular
\[
\ell_j/\ell_{j-1}^2\longrightarrow\infty . \tag{1}
\]
On each cylinder $I$ use its conditional fair Bernoulli probability $\mu_I$, an atomless probability supported by $A\cap I$.

Construct a second end-Cantor set $B$ by removing at stage $l\ge1$ a middle interval of relative length $\epsilon_l$ from every current interval, with $0<\epsilon_l\le 2^{-l-2}$. Its level-$k$ interval length $b_k$ always satisfies
\[
\tfrac12 W2^{-k}\le b_k=W2^{-k}\prod_{l\le k}(1-\epsilon_l)\le W2^{-k}. \tag{2}
\]
The following choice is possible for any specifications made **in advance**, for every $k\ge0$, of a finite family $\mathcal I_k$ of $A$-cylinders and a number $m_k>0$: for each $I\in\mathcal I_k$, every monotone graph $f:I\to J$ into any level-$k$ cylinder $J$ of $B$ with
\[
|f(t)-f(t')|\ge m_k |t-t'|
\]
has some $t\in A\cap I$ such that $f(t)\in B\cap J$. One may also add finitely many specifications for $k=0$ (use the union of the families and the minimum lower bound).

Indeed at stage $l$ impose the following only for the finitely many families $k<l$. Choose $\epsilon_l$ so small that each $\mu_I$, $I\in\mathcal I_k$, gives mass at most $2^{-2l-5}$ to every interval of length at most $\epsilon_l W2^{-(l-1)}/m_k$. This is possible uniformly over intervals for finitely many atomless compact probabilities. Explicitly one can use intervals shorter than the minimum positive separation between distinct depth-$(2l+5)$ descendants inside every specified $A$ cylinder, so each meets at most one descendant. The imposed upper bounds involve only prechosen data and $l$, not any future value of a $B$-gap length or cylinder. The preimage of any stage-$l$ gap has diameter at most the specified length. Summing over the at most $2^{l-1}$ stage-$l$ gaps and over $l>k$ loses strictly less than unit mass. All points of $J\setminus B$ are in those gaps. This proves the graph-hitting assertion, uniformly over all continuous graphs satisfying the same inequality.

## 2. Small spherical circles at every pin in a tile

Use the stereographic chart $\Psi(u)=(2u_1,2u_2,1-|u|^2)/(1+|u|^2)$ and the tile $\Psi(A\times B)$. Let $u\in A\times B$ and let $r>0$ denote a requested Euclidean chord distance from $\Psi(u)$. In chart coordinates that spherical circle satisfies
\[
|v-u|^2=t(1+|v|^2),\qquad t=\tfrac14 r^2(1+|u|^2),
\]
hence is a circle of center $c=u/(1-t)$ and radius $R=\sqrt{t(1+|u|^2-t)}/(1-t)$ for $r$ small. Uniformly on the tile, $|c-u|\le C r^2$ and $0<C_1r\le R\le C_2r$.

Choose a fixed small $h>0$ and let $j$ be the first stage with $\ell_j\le hr$; let $I$ be that cylinder containing $u_1$. Inside the child on the other side of $u_1$, take the grandchild at the far end of $I$, denoted $I'$. For every $v_1\in I'$ the distance to $u_1$ is between $\ell_j/4$ and $\ell_j$ (each child has length at most half its parent, and every grandchild length at most a quarter). By (1) and $hr<\ell_{j-1}$, the ratio $\ell_j/r^2$ tends uniformly to infinity as $r\to0$. Choose a common $r_0>0$ so small that for $0<r\le r_0$ all these $v_1$ satisfy $\ell_j/8\le |v_1-c_1|\le2\ell_j<R/2$. This uses $h$ small enough for the final inequality. The two circle branches
\[
v_2=f_\pm(v_1)=c_2\pm\sqrt{R^2-(v_1-c_1)^2}
\]
are strictly monotone on $I'$ and each has derivative in absolute value at least $C_3\ell_j/r$, with a uniform $C_3>0$. Here the center in the two coordinates is denoted $(c_1,c_2)$, distinct from the constants $C_i$. The vertical shifts $f_\pm(v_1)-u_2$ have their indicated signs and magnitudes bounded by $C_4 r$ uniformly, by the radius and center estimates and smallness of $r_0$.

Fix $D_0>4C_4$ and decrease $r_0$ so $D_0r_0<W$. Take the largest $k$ with $b_k\ge D_0 r$ and take the level-$k$ interval $J$ containing $u_2$. Choose the sign whose side of $u_2$ in $J$ is longer. That side has length $\ge b_k/2$, so the whole graph on $I'$ takes values in $J$. By (2) and the maximal choice of $k$,
\[
\frac{W2^{-k}}{4D_0}<r\le\frac{W2^{-k}}{D_0}.
\]
Thus for each $k$ the possible $j$ come from a finite range determined only by $A,h,D_0,r_0$ and this dyadic bracket, not by any $\epsilon_l$. The family $\mathcal I_k$ may be all their level-$(j+2)$ cylinders. The lower derivative bounds $C_3\ell_j/r$ have a positive common lower bound $m_k$ on this finite list and dyadic bracket. These specify the families of §1 before $B$ is built. That assertion gives a point of the tile at the requested distance $r$ from the pin. Distance zero is the pin itself.

## 3. Large spherical circles by finitely many rotations

Use all spherical chord circles with center $\xi\in S^2$ and chord radius $r\in[r_0,\sqrt2]$. It suffices to hit all such circles, even when the center is not in the eventual set. Fix an $A$ point $a_*$ in the interior of $I_0$ that is approached by arbitrarily small cylinder intervals, for instance the inner endpoint of the left first-stage cylinder, and fix the chart location $(a_*,0)$. For any circle in the family, a rotation takes one chosen point and oriented tangent of the circle to that chart location with slope one. Since the family of circles so aligned is compact and none degenerates ($r_0>0$ and $r\le\sqrt2$), the local implicit graph theorem gives a common small horizontal interval about $a_*$ on which all the resulting graphs have slope in $[3/4,4/3]$ and range compactly inside $I_0$. Equivalently apply the implicit theorem to $\xi\cdot\Psi(v)=1-r^2/2$: the $v_2$ derivative on the prescribed tangent frame is nonzero, bounded away from zero over this compact aligned family.

Fix one $A$ cylinder $I_*$ inside that interval, leaving room at both ends of the graph domain. Add the specification $I_*$, lower slope $1/2$, and target the root interval $I_0$ to level $k=0$ in §1. Keeping any particular rotation fixed, a neighborhood of its original circle parameters still gives graphs on $I_*$ with these relaxed bounds and ranges inside $I_0$. Compactness of $S^2\times[r_0,\sqrt2]$ gives a finite subcover by those neighborhoods, i.e. finitely many rotations such that every requested circle in this entire family hits an inverse-rotated tile. This uses the stable graph budgets, not the persistence of any chosen particular intersection point. Fix $B$ with all specifications from §§2–3.

Let $X$ be the union of these finitely many inverse-rotated tiles and their antipodes. A pin in $X$ belongs to at least one tile or its antipode and so has all distances in $[0,r_0]$ by §2. Section 3 gives its distances in $[r_0,\sqrt2]$. Antipodal symmetry gives the remaining interval, since $|x-(-y)|^2=4-|x-y|^2$ for points on the unit sphere; in particular the distance exactly two is attained.

Each tile is compact, perfect and totally disconnected. A finite union of these closed sets is still totally disconnected: any nontrivial compact connected subset of the union would by Baire have a nonempty relative open set in one tile. A proper small clopen neighborhood there, using the zero-dimensional compact tile and staying inside that relative open set, separates the connected subset, a contradiction. Thus $X$ is a Cantor set.

For the specified lengths in dimension one, $A$ has upper box dimension zero: at scales $\ell_j\le d<\ell_{j-1}$ use $2^j$ intervals and $-\log\ell_{j-1}\asymp j^2$. The box dimension of $A\times B$ is at most one by product covers, unchanged as an upper bound by these finite bi-Lipschitz images and their union. The pinned full interval gives Hausdorff dimension at least one. More generally, for $1<s<2$ choose the fixed contraction ratio $2^{-1/(s-1)}$ for $A$, and for $s=2$ choose any positive-length end-Cantor $A$ with common level lengths comparable to $2^{-j}$. Both choices still satisfy (1). The corresponding $A$ has Hausdorff and upper box dimension $s-1$. The always positive length of $B$ by (2) and a product Frostman measure give dimension of the tile at least $s$ (take exponents below $s-1$ on $A$), while product covers give the upper bound. The resulting union contains a tile and therefore has the stated dimension $s$.
