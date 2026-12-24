# Jockusch's edge bound for cubical polytopes by link rigidity

Research draft. Proposed proof, pending external review.

**Priority note (14 December 2026).** The numerical edge and higher-face bounds, including the strengthened bipartite inequality for closed cubical homology manifolds and its mod-two sphere specialization, were previously proved and formalized by Caius Folkerts. See the [6 December Palomar record](https://delphi.science/r/palomar/PALOMAR-2026-12-06-000027) and [the pinned Lean statement inventory](https://github.com/caiusfolkerts/cubical_lower_bound/tree/99eebcc7ea45b1bc2638160db1100941a4ff77a9#main-results). The normalized rigidity system and propagation argument also agree with [Folkerts's paper, §2](https://github.com/caiusfolkerts/cubical_lower_bound/blob/99eebcc7ea45b1bc2638160db1100941a4ff77a9/paper.pdf), and the facet augmentation is an immediate combination of his Lemma 2.1 and Kalai–Nevo–Novik Lemma 6.8. We retain this proof as a companion, not as a new solution, new method, or separately ranked result. The proposed converse equality classification for dimensions at least four is stated separately in [EQUALITY.md](EQUALITY.md) and its [dimension-four companion](FOUR.md).

## 1. Statements

**Theorem 1.** Every convex cubical $D$-polytope, $D\ge3$, with $V$ vertices and $E$ edges satisfies
$$
 \boxed{\displaystyle E\ \ge\ \frac{D+1}{2}V-2^{D-1}.}             \tag{1}
$$
This is the edge lower-bound conjecture of Jockusch in the form [Kalai–Nevo–Novik, Conjecture 1.10, p. 4](https://arxiv.org/pdf/1312.0209#page=4) (KNN); see also [Jockusch, *The lower and upper bound problems for cubical polytopes*](https://doi.org/10.1007/BF02189315). The constant is sharp already for the cube. For $D\ge4$ the inequality is $g^c_2\ge0$ with Adin's long cubical $h$-vector, since $g^c_2=2E-(D+1)V+2^D$. This is not a claim about all higher $g^c_i$.

For $D=3$, counting edge-facet incidences and using Euler gives $E=2V-4$. In all that follows take $D\ge4$ and put $d=D-1$. The argument works more generally on any finite pure $d$-dimensional cubical complex $X$ with the common-face intersection property, ridge-connected facets, and vertex links which are simplicial $(d-1)$-pseudomanifolds without boundary with ridge-connected facets. Here ridge-connected means connected by steps between facets sharing a codimension-one face. These conditions hold in particular on boundaries of cubical $D$-polytopes, and on cubical homology spheres with the link conditions. We need **no** realization as a subcomplex of a standard cube.

**Theorem 2.** For every such $X$, (1) holds. If its graph is bipartite, with classes $A,B$, then
$$
 \boxed{\displaystyle E\ge
 \max\{D|A|+|B|,\ |A|+D|B|\}-2^{D-1}.}                          \tag{2}
$$
Moreover, for either choice of the order of the classes and **any prescribed facet**, one can add $2^{D-1}-D$ bipartite edges within that facet so that the resulting graph is $(1,D)$-rigid in the sense of KNN.

The polytope graph here is bipartite: the cochain equal to one on edges is closed over $\mathbb F_2$ because the two-faces are squares, and is a coboundary because the boundary sphere has $H^1=0$. The same holds for cubical $\mathbb F_2$-homology spheres. Thus this also gives the $(1,D)$ part of [KNN Problem 6.1, p. 18](https://arxiv.org/pdf/1312.0209#page=18), without requiring $D$ even. KNN already give the facet augmentation and the stacked-polytope case (Lemma 6.8 and Proposition 6.7). The ingredient here is propagation to the full complex by *ordinary* rigidity on vertex links. We do not settle the $(2,D-1)$ part or Problem 6.2 by this proof. See also [Klee, Theorem 3.6](https://arxiv.org/pdf/0910.0042#page=8) for the cubical four-sphere case of the edge inequality.

## 2. Propagation

Choose a generic vector $a_z\in\mathbb R^D$ at each vertex $z$. Introduce unknowns $y_z\in\mathbb R$ and $\alpha_z\in\mathbb R^D$ for every vertex, and impose
$$
 y_z=a_z\cdot\alpha_w\qquad\text{for each directed edge }w\to z.       \tag{3}
$$
Each undirected edge gives two equations. Importantly, the vector in a row is indexed by the **target only**. We call a vertex zero if both its unknowns vanish.

**Lemma.** If all vertices of one facet are zero, then all vertices are zero.

Fix a facet $F$ all of whose vertices are zero, and $v\in F$. Index the vertices of the simplicial link $L=\operatorname{lk}_X(v)$ by neighbors $w$ of $v$. Its facet coming from $F$ is a set $P$ of $d$ such neighbors. Every edge $wu$ of $L$ gives a square of $X$ with cyclic order $v,w,z,u$. Write $z=z(wu)$. These opposite vertices are distinct as the link edge varies: two squares containing $v$ and the same opposite vertex intersect in a common face containing that diagonal, hence must be equal.

For all $w\in L$, (3) first gives $y_w=0$ since $\alpha_v=0$. In addition we have
$$
 \begin{aligned}
 a_v\cdot\alpha_w&=0 &&(w\in L),\\
 a_{z(wu)}\cdot(\alpha_w-\alpha_u)&=0 &&(wu\in E(L)),\\
 \alpha_w&=0 &&(w\in P).
 \end{aligned}                                                      \tag{4}
$$
The second equation compares the two arrows into the same vertex $z(wu)$.

For generic parameters this homogeneous system has only the zero solution. To check full column rank it suffices to exhibit one specialization for this fixed pair $(F,v)$. Place the vertices of $L$ generically at points $p_w\in\mathbb R^d$. Set $a_v=e_D$ and
$$
 a_{z(wu)}=(p_w-p_u,0),
$$
choosing either orientation of each link edge. This is a consistent specialization because the $z(wu)$ are distinct and none equals $v$. The first equations force the last coordinate of every $\alpha_w$ to vanish. The second are now exactly the ordinary infinitesimal bar equations for the placement $p$, with the vectors in $\mathbb R^d$ given by the first $d$ coordinates of the $\alpha_w$.

By Fogelsanger's rigidity theorem, the link graph is generically rigid in $\mathbb R^d$: see [Cruickshank–Jackson–Tanigawa, Theorem 3.14, p. 14](https://arxiv.org/pdf/2204.02503#page=14). Indeed the simplicial $(d-1)$-pseudomanifold is a simplicial circuit over $\mathbb F_2$, since every ridge occurs twice and any nonempty cycle of facets must contain all facets by ridge connectivity. Here $d-1\ge2$. At a generic placement the only infinitesimal motions are translations plus skew-symmetric linear maps. A motion vanishing on the $d$ affinely independent points of $P$ is zero: its skew part annihilates a $(d-1)$-space, and a skew-symmetric matrix cannot have rank one. This proves the rank assertion.

The requisite nonzero minors are polynomials in the $a_z$. There are only finitely many pairs $(F,v)$, so one generic choice works simultaneously, even though the specializations used to verify them vary. Consequently every neighbor of every vertex of $F$ is zero. All vertices in a ridge-adjacent facet either belong to $F$ or are adjacent to a vertex of the shared ridge, by the graph of a cube. Propagation along facets proves the lemma.

## 3. Counting and the bipartite matrix

Prescribe a facet $F$. On the solution space of (3) impose the extra conditions
$$
 y_v=0,\qquad b_v\cdot\alpha_v=0\qquad(v\in F)
$$
with $b_v$ generic. Each $v\in F$ has $d$ neighbors $z$ within that cube, giving $d$ equations $a_z\cdot\alpha_v=0$. These $d$ vectors together with $b_v$ are independent. The whole facet is therefore zero, so the lemma gives only the zero solution. The nullity of (3) is at most the number $2\cdot 2^d=2^D$ of extra scalar conditions. There are $(D+1)V$ unknowns and $2E$ rows, proving (1).

In a bipartite graph the system splits into two independent systems, according to the class containing the source of each arrow. In the system from $A$ to $B$ the unknowns are $\alpha_w$ on $A$ and $y_z$ on $B$, and only $2^d$ of the extra scalar conditions occur. Interchanging the sides gives the same bound, proving (2).

By [KNN Definition 3.2 and Proposition 3.3, pp. 7–8](https://arxiv.org/pdf/1312.0209#page=7), the system from $A$ to $B$ is the bipartite $(1,D)$-rigidity system after rescaling: the row indexed by $wz$ in their notation has equation $a_z\cdot u_w+\lambda_w t_z=0$ with generic nonzero $\lambda_w$, so take $\alpha_w=u_w/\lambda_w$ and $y_z=-t_z$. Rigidity is nullity $D$.

## 4. Augmentation on any facet

Here is a direct verification of the needed facet step, also following from [KNN Lemma 6.8](https://arxiv.org/pdf/1312.0209#page=20). On $F$ each class has $m=2^{D-2}\ge D$ vertices. On its original graph the $dm$ rows from $A$ to $B$ are independent: at each source in $A$ the $d$ vectors of its targets are independent, and the source blocks are disjoint. On the complete bipartite graph between those two facet classes the kernel is exactly
$$
 \alpha_w=t\quad (w\in F\cap A),\qquad y_z=a_z\cdot t\quad(z\in F\cap B),
 \qquad t\in\mathbb R^D,
$$
since the $m$ target vectors span $\mathbb R^D$. Extend the original rows to a basis of this full row space by adding
$$
 (Dm+m-D)-dm=2^{D-1}-D
$$
edges. These are nonedges of the original complex, since an edge between vertices of $F$ must lie in $F$ by the intersection property. The choice works generically by the nonvanishing of a basis minor.

A motion of the augmented graph restricts to the displayed form on $F$. Subtract the same motion with this $t$ on the whole graph. Set all unknowns of the other directed system to zero. The resulting solution of (3) vanishes on $F$, hence everywhere by the lemma. The augmented bipartite kernel is therefore precisely $D$-dimensional, as claimed.


## 5. All the numerical face bounds

Jockusch's original [§4, Remark 3](https://link.springer.com/content/pdf/10.1007/BF02189315.pdf#page=4) notes that the edge inequality implies the higher numerical face inequalities by the usual argument of Perles. For clarity, write \(d=D-1\). Each vertex link of a convex cubical \(D\)-polytope is a simplicial \(d\)-polytope boundary. For \(j\le d-2\), the simplicial lower-bound theorem gives the per-link bound
\[
 f_j(\operatorname{lk}(v))\ \ge\
 \binom d j f_0(\operatorname{lk}(v))-j\binom{d+1}{j+1}.
\]
In top degree the corresponding bound is \(f_{d-1}\ge(d-1)f_0-(d+1)(d-2)\). These are the affine face counts of a stacked simplicial \(d\)-polytope as its number of vertices varies. Sum over the links, use \(\sum_v f_0(\operatorname{lk}(v))=2E\) and \(\sum_v f_{i-1}(\operatorname{lk}(v))=2^i f_i\), and substitute (1). Thus for \(1\le i\le D-2\),
\[
 f_i\ \ge\ 2^{-i}\left[
 \left(\binom D i+\binom{D-1}{i-1}\right)V
 -2^D\binom{D-1}{i-1}\right],
\]
and \(f_{D-1}\ge 2^{2-D}(D-1)V-2(D-2)\). The case \(D=3\) also follows directly by Euler and quadrilateral face incidence. A cube attains these bounds. Capping along a facet adds \(2^{D-1}\) vertices and increases each \(f_i\) by the corresponding affine slope times \(2^{D-1}\): for \(i<D-1\) count the new cube faces not in the glued facet, and for \(i=D-1\) the increment is \(2(D-1)\). Hence these bounds are attained by the original stacked examples at the stated multiples of \(2^{D-1}\). No characterization of equality is asserted.
