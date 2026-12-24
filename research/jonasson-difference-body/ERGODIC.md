# One stationary ergodic point process tests difference-body inclusion

Research draft. Proposed proof, pending independent review. Companion to [the strong difference-body counterexamples](PROOF.md); only the simplex application uses that paper.

For a convex body $A\subset\mathbb R^n$ put $DA=A-A$. Percolation means that $\bigcup_{x\in X}(x+A)$ has an unbounded connected component, as in [Jonasson, *Ann. Probab.* **29** (2001), pp. 626–628](https://projecteuclid.org/journals/annals-of-probability/volume-29/issue-2/Optimization-of-Shape-In-Continuum-Percolation/10.1214/aop/1008956687.pdf#page=3). For locally finite $X$ this is equivalent to an infinite component in the graph on $X$ with edge differences in $DA$. Indeed the translates of the compact body form a locally finite family of closed connected sets, so a graph component gives a connected union closed and relatively open in the whole union. An infinite component is unbounded.

**Theorem.** Given a convex body $K$ in dimension $n\ge2$ and any intensity $\lambda>0$, there is a stationary, translation-ergodic, simple point process $X$ of intensity $\lambda$ with the following property. Almost surely, **simultaneously for every convex body $A$**, 
$$
 X\text{ percolates with grain }A\quad\Longleftrightarrow\quad DK\subseteq DA.
 \tag{1}
$$
When the inclusion holds, the graph is even connected.

Thus the comparison of percolation probabilities for $K$ versus $A$ over all stationary ergodic laws of a fixed positive intensity is equivalent to difference-body inclusion. Sufficiency follows by edge inclusion under every law, necessity by (1).

**Application.** [Jonasson's Theorem 1.3](https://projecteuclid.org/journals/annals-of-probability/volume-29/issue-2/Optimization-of-Shape-In-Continuum-Percolation/10.1214/aop/1008956687.pdf#page=5) in the plane includes a comparison uniform over all point-process laws. In each $n\ge3$, take a body $K_d$ from (2) of [the companion](PROOF.md). The higher-dimensional simplex comparison fails: at any prescribed $\lambda>0$ there is one stationary ergodic process for which $K_d$ percolates almost surely and every equal-volume simplex fails to percolate, simultaneously almost surely. The process is **not** assumed Poisson or invariant under all volume-preserving affine maps. This does not settle the analogous Poisson critical-intensity question; compare [Roy–Tanemura (2002)](https://doi.org/10.1239/aap/1019160949) on the strict planar and three-dimensional regular-polytope comparisons.

## 1. Nested grids and steps

Choose $0<\rho<R$ with $[-\rho,\rho]^n\subset\operatorname{int} DK\subset[-R,R]^n$. Use a sequence $v_k\in\operatorname{int} DK$, $k\ge1$, such that

* $(v_k)_1\ge \rho/k$;
* every member of a countable dense subset of $\{v\in\operatorname{int} DK:v_1>0\}$ occurs infinitely often.

For example enumerate the dense set with repetitions and schedule successive terms at increasing indices large enough for the first condition, filling gaps with $\rho e_1$. If $DA$ does not contain $DK$, some repeatedly scheduled $v$ is missed by $DA$, since $DA$ is closed and symmetric and $DK$ is the closure of its interior.

Take $L_0\ge\max(1,4R)$ to be specified later and
$$
 q_k=\lceil 20(1+R/\rho)(k+1)^2\rceil,\qquad L_k=q_k L_{k-1}\quad(k\ge1).
$$
At level $k$ use the coordinate grid of side $L_k$ with offset $z_k\in\mathbb R^n/L_k\mathbb Z^n$. Require $z_{k+1}=z_k\bmod L_k\mathbb Z^n$ and take the Haar probability on the compact group of these compatible offsets. Equivalently start with a uniform offset and lift uniformly at each step among the $q_{k+1}^n$ possibilities. This law is stationary and ergodic under translations: the image of $\mathbb R^n$ is dense in the group since it covers each finite-level projection. Invariance under a dense subgroup extends to invariance under all group translations in $L^2$ by continuity, which gives ergodicity.

Use closed grid cells, with the parent relation determined by interiors. A level-$k$ cell $C$ for $k\ge1$ retains exactly the $(q_k-2)^n$ interior children of level $k-1$, deleting the outermost layer. A cell **survives** if each ancestor retains its child in the lineage up to that cell. Thus a surviving parent has exactly its retained children surviving. Conditionally on the base grid, any specified base cell survives with probability
$$
 p_*=\prod_{k\ge1}(1-2/q_k)^n>0
 \tag{2}
$$
by successive uniform lifts. Surviving base centers have intensity $c=p_*L_0^{-n}$. Some cell survives almost surely by ergodicity and positive probability. Also every two cells have a common ancestor almost surely: in any fixed bounded box the probability of a level-$k$ grid boundary meeting it is $O_{\rm box}(1/L_k)$, summable in $k$. Use integer boxes exhausting space. These conclusions hold on an event independent of the test body $A$.

## 2. The point sets in the cells

The following finite constructions use a fixed template translated to each level-$k$ cell. A base cell contributes its center as its only point and its designated endpoint. For a higher cell $C$, write $a=L_{k-1}$ and in cell coordinates take $C=[0,L_k]^n$. For $x\in C$ let $b_C(x)$ be its $\ell^\infty$ distance to the cell boundary. The **core** $b_C\ge a$ is tiled by the retained children. The **outer band** $b_C\le a/2$ is separated from the core by the **moat** $a/2<b_C<a$. For a base cell let the outer band mean the whole cell.

Start a bridge at
$$
 p_C=(L_k-a,L_k/2,\ldots,L_k/2)
$$
on the core boundary. Include consecutive points
$$
 p_C+jv_k,\qquad 0\le j\le m_k=\left\lceil\frac{a}{2(v_k)_1}\right\rceil,\quad j\in\mathbb Z.
$$
The last point is the designated endpoint of $C$ in its outer band. Indeed the first-coordinate distance to the right face there is between $a/2-R$ and $a/2$, hence at least $a/4$. In all other coordinates the displacement along the whole bridge is at most $R(ak/(2\rho)+1)< L_k/2-a$ by the choice of $q_k$. Thus the entire bridge stays inside $C$, touching the core only at its start.

Connect the designated endpoints of all retained children to $p_C$ by chains in the core that use only the children's outer bands, with successive $\ell^\infty$ distances at most $\rho$. This is possible with at most $C_{n,\rho}q_k^n L_k$ points. For clarity, the grid of faces of retained children is connected and contains $p_C$. From each child endpoint move to a nearest face inside its band, then within the face to a vertex, and follow grid edges to a vertex of a face containing $p_C$. Finish within that face. These paths have length $O_n(L_k)$ per child and can be subdivided into $O_{n,\rho}(L_k)$ steps per child, since each whole coordinate run along grid edges can be subdivided as a single segment. Here $n\ge2$ is used. Make any choices of paths consistently in cell coordinates. These connecting chains and the bridge form the points contributed by $C$.

Let $X_0$ be the set union of the contributions of all surviving cells at all levels, counting coincidences just once. Two features are essential:

1. All points in the subtree of a surviving cell are connected to its endpoint by differences in $DK$, by induction on its level.
2. In the open moat of any surviving cell the **only** points of $X_0$ are bridge points of that very cell. Descendants are in the core. A parent uses only the child's outer band inside the child, and more remote ancestor constructions avoid the child's interior, since the child lies in its parent's core. Other cells can meet that cell only on its boundary unless they are ancestors or descendants.

The construction is measurable and translation equivariant. At each level the count is bounded by counting translates of the finite template in **all** grid cells of that level. The expected number per unit volume, counting repetitions for this upper bound, is the template size divided by $L_k^n$, by uniform offsets. Since $m_k+1=O_{\rho}(kL_{k-1}+1)$, the process has finite intensity $\lambda_0$ with
$$
 0<c\le\lambda_0\le L_0^{-n}+
 C_{n,\rho}\sum_{k\ge1}\frac{q_k}{L_{k-1}^{\,n-1}}.
 \tag{3}
$$
In particular it is almost surely locally finite. The series converges and the right side tends to zero as $L_0\to\infty$. Fix $L_0$ with $\lambda_0<\lambda$.

## 3. Exact intensity

We may add any finite cluster to each of a selection of surviving base centers, within $\ell^\infty$ distance $\min(\rho,L_0/4)$ of that center. The selection below tunes the intensity and preserves ergodicity. Choose an integer $M$ with $Mc>\lambda-\lambda_0$ and fix $M$ distinct offsets in this neighborhood excluding the center, avoiding coincidences with $X_0$ in every such base cell. This is possible since only a finite level-1 template in one of finitely many relative positions can add other points in the interior of a surviving base cell. Clusters from distinct cells are disjoint.

Take an independent uniform circle variable $\theta$ and augment the group action of translation by $t$ by adding $\sqrt2\,t_1/L_0$ to $\theta$ modulo 1. The image of translations is still dense in the product group: at any fixed grid level $k$ further translations by multiples of $L_k e_1$ preserve that projection and rotate the circle by multiples of an irrational number. Hence the augmented action is ergodic by the same argument as in §1. Select the surviving base center $x$ if
$$
 \left\{\theta-\sqrt2\,x_1/L_0\right\}<(\lambda-\lambda_0)/(Mc),
$$
where braces denote fractional part. This rule is equivariant and each conditional selection probability given the grids is the displayed right side. Adding the selected clusters gives a stationary ergodic simple process $X$ of intensity exactly $\lambda$. Neither feature in §2 is changed, treating clusters as part of the base contributions.

## 4. Testing all grains at once

On the probability-one event above, $X$ is unbounded since an infinite lineage has bridges of unbounded length. Any two contributing cells share a surviving ancestor. Consequently $DK\subseteq DA$ implies connectivity by feature 1.

Otherwise choose a missed step $v$ as in §1. Let $D$ bound the $\ell^\infty$ norm on $DA$. Given any $x\in X$, choose a contributing cell and an ancestor $C$ at a level $k$ with $v_k=v$ and $a/2>2D$. The point $x$ lies in the core of $C$. No $DA$-edge can join distinct bridge points since a nonzero integer multiple of $v$ in $DA$ would imply $v\in DA$ by symmetry and convexity. Any graph path from $x$ to outside $C$ would need at least two successive points in the open moat: extend $b_C$ by zero outside the cell, a 1-Lipschitz function in the sup norm, and consider the last visit to $b_C\ge a$ before a first visit to $b_C\le a/2$. This is impossible by feature 2. The component of $x$ is bounded. This proves (1) without intersecting any uncountable collection of probability-one events.
