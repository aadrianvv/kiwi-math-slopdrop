# Degree-independent approximation of maximum induced spectral expansion

Research manuscript. This is a deterministic algorithmic application of bounded, tapered eigenvector embeddings. It is independent of every stochastic estimation result. The input is given explicitly, not by a sublinear-query oracle.

## 1. The guarantee

Let $G=(V,w)$ be any undirected graph on $n\ge2$ vertices with nonnegative rational edge weights. For $S\subseteq V$, $|S|\ge2$, let $\lambda(S)$ denote the second-smallest eigenvalue of the positive unnormalized Laplacian on the induced graph $G[S]$, with counting measure. Both external edges and their diagonal contributions are discarded. For $2\le s\le n$ integral set
$$
 \Lambda_s=\max_{|S|\ge s}\lambda(S),\qquad \delta=s/n .
$$

**Theorem.** There is an absolute $c>0$ and a deterministic polynomial-time algorithm returning a set $B$ such that
$$
 |B|\ge\max(2,3s/8),\qquad
 \lambda(B)\ge c\,\delta\,\Lambda_s .
 \tag{1}
$$
One list of polynomially many candidate sets works for all $s$. Polynomial time includes bit complexity for rational inputs; the polynomial here is large.

For comparison [Oveis Gharan–Rezaei, Theorems 1.3–1.4](https://arxiv.org/pdf/1511.02786#page=6) give on $\Delta$-regular graphs, at the same size fraction up to rounding, bounds of order $\delta^2\Lambda_s^2/(\Delta\log^2\delta)$ and $\Lambda_s/(\log^2\delta\exp(O(\Delta/\Lambda_s)))$ in the small-$\delta$ regime. Our guarantee depends linearly on the optimum and has no degree or boundary penalty. Oveis Gharan–Rezaei already note weighted extensions (p. 3), so this is not a first weighted algorithm. Our factor can be weaker than the latter for small $\delta$ and $\Lambda_s$ comparable with $\Delta$. We do not claim a polylogarithmic dependence on $1/\delta$, a sharp factor, or a result on the integrality gap of their SDP.

For a vector map $X$ write
$$
 \mathcal E_A(X)=\sum_{\{i,j\}\subseteq A}w_{ij}\|X_i-X_j\|^2,
 \qquad \mathcal E=\mathcal E_V.
$$
In the proof we repeatedly use
$$
 \lambda(S)\sum_{i\in S}\|X_i-\overline X_S\|^2
 \le\mathcal E_S(X)\le\mathcal E(X),
 \tag{2}
$$
where $\overline X_S$ is the arithmetic mean. This follows coordinate by coordinate and applies to any finite family in a Hilbert space.

Related but different problems are treated by [Oveis Gharan–Trevisan](https://arxiv.org/abs/1309.3223) (global higher normalized eigenvalues and inner conductance), [Ghoshal–Louis, Theorem 4.2](https://arxiv.org/pdf/2205.11328#page=15) (low-threshold-rank promises and subgraph collections), and [Peng–Shen, Theorem 1.1](https://arxiv.org/pdf/2611.04766#page=5) (bounded-degree promise testing). The statement here is the direct bicriteria optimization guarantee for the unnormalized induced gap.

## 2. A taper for coordinates with different stopping indices

At step $r$ each active vertex receives a real coordinate $f_{ir}$. Its load after that step is $q_{i,r}=\sum_{\ell\le r}f_{i\ell}^2$, starting with $q_{i,0}=0$. It is active exactly when its previous load is less than one, and later coordinates are set to zero after inactivation. The sequence of steps is finite and may end while many vertices are active. Assume every final load $q_i$ is at most $M\ge1$. Set
$$
 F_i=(f_{ir})_r,\quad
 G_i=((1-q_{i,r-1})_+ f_{ir})_r,\quad
 u_i=(1-q_i)_+ .
$$
For two vertices let $D_{ij}$ be the sum of $(f_{ir}-f_{jr})^2$ over their common active prefix. Then
$$
 \|G_i-G_j\|^2\le(1+2M)^2D_{ij},\qquad
 |u_i-u_j|^2\le4M D_{ij}.
 \tag{3}
$$
Indeed at the end of any part of the common prefix the absolute load difference is at most $2\sqrt M\sqrt{D_{ij}}$ by Cauchy–Schwarz on the two prefixes. Before the common prefix ends each tapered coordinate difference is bounded by
$$
 |f_{ir}-f_{jr}|+2\sqrt M\sqrt{D_{ij}}\,|f_{jr}|.
$$
If there are later steps, relabel so that $i$ became inactive first. Thereafter its coordinates vanish, and the taper for $j$ can never exceed the absolute load difference at the end of the common prefix. Thus the same coordinate bound holds on the tail with the first term omitted. Taking Euclidean norms proves (3), including the last assertion by the same prefix argument.

Left-endpoint sums for decreasing functions also give
$$
 \langle G_i,F_i\rangle\ge\int_0^{q_i}(1-x)_+\,dx
                 \ge q_i/(2M),\qquad
 \|G_i\|^2\ge\int_0^{q_i}(1-x)_+^2\,dx .
 \tag{4}
$$
In particular $q_i\ge1/2$ implies $\|G_i\|^2\ge7/24$. These inequalities do not require the coordinates to be centered.

## 3. One node of the algorithm

A node is a set $A$ of size $m\ge2$. Starting at $V$, the algorithm constructs a finite tree of such nodes. At $m=2$ record $A$ and its exact gap, and make no children. Otherwise run the following procedure in $A$.

Use the load scheme of §2. While the active set $B\subseteq A$ has size at least $m/2$, take a zero-sum vector on $B$ with Rayleigh quotient
$$
 \lambda(B)\le\rho_B\le2\lambda(B)
$$
for the induced Laplacian. Record $B$ and $\rho_B$. Rescale the vector to have maximum absolute coordinate $1/4$ and use it as the next coordinate on the active set. The loads never exceed $M=17/16$ and their total increases by at least $1/16$ per step, so at most $17m$ steps occur. In §7 we specify rational computation. When the loop ends, write $G^A$ for the resulting tapered map and $Q=\sum_{i\in A}q_i$. Then $m/2\le Q\le M m$, since at least $m/2$ vertices became inactive.

Whenever all recorded quotients at this node are at most $\gamma$,
$$
 \mathcal E_A(G^A)\le10\gamma Q\le11\gamma m,\qquad
 \|G_i^A\|\le\sqrt M .
 \tag{5}
$$
Indeed the first part of (3) charges each pair only while both vertices were active, hence uses only the induced energies defining the quotients, and $(1+2M)^2<10$. External weights can be arbitrarily large.

Every coordinate of the untapered map $F$ has zero sum over $A$. Therefore (4) and Cauchy–Schwarz give
$$
 \sum_{i\in A}\|G_i^A-\overline G_A^A\|^2
 \ \ge\ Q/(4M^2)\ \ge\ (32/289)m .
$$
In particular no closed ball of radius $1/8$ centered at a point $G_z^A$ contains more than $49m/50$ vertices, counted with multiplicities. Otherwise the mean squared distance to that center would be at most $1/64+4M/50<32/289$.

## 4. A polynomial tree of overlapping balls

At each nonterminal node use the distances of $G^A$. For a center $i\in A$ write $B_i(r)$ for its closed ball in $A$. Let $r_j=4^{-j}/8$ and $p_j=|B_i(r_j)|/m$. Choose the **first** $j\ge0$ for which
$$
 p_{j+1}\ \ge\ n^{-m/(50n)} p_j^{25},
 \tag{6}
$$
and set $r(i)=r_j$. Such $j$ exists: previous failures for $j\ge1$ imply
$$
 1/n\le p_j < n^{-(m/(50n))25^{j-1}} .
$$
Consequently, with the absolute number $a=\log_{25}4<1/2$,
$$
 r(i)\ge\sigma_m:=\frac1{32}\left(\frac{m}{50n}\right)^a .
 \tag{7}
$$
The inequality also holds for $j=0$.

Process all centers in decreasing order of $r(i)$, breaking ties by vertex order. Select a center if its core $B_i(r(i)/4)$ is disjoint from the cores already selected. For every selected center $z$, make $B_z(r(z))$ a child if its size is at least two. Singleton balls need no recursion. The two properties of this rule are:

* **Coverage with an interior margin.** For every vertex $i$ there is a selected $z$ with $r(z)\ge r(i)$ and $\|G_i^A-G_z^A\|\le r(z)/2$. This follows from intersecting cores if $i$ was skipped, and holds trivially if selected. Thus the ball $B_i(\sigma_m/4)$ lies inside the radius-$3r(z)/4$ ball about $z$.
* **Polynomial size.** Each child size $m'$ satisfies $m'\le49m/50$ by §3. Disjoint cores and (6) give $\sum_{\rm children}(m'/m)^{25}\le n^{m/(50n)}$. For the potential $W(m)=(m/n)^{25}n^{m/n}$ this implies
$$
 \sum_{\rm children} W(m')\le W(m).
$$
Since $W(n)=n$, $W(m)\ge n^{-25}$ and the depth is $O(\log n)$, the tree has polynomially many nodes, even counting repeated sets on different branches.

The small factor $n^{-m/(50n)}$ in (6) is useful: it costs only a polynomial in tree size while allowing radii large enough that along **every** path
$$
 \sum_{\text{nodes on path}}\frac{m}{\sigma_m^2}
   \le C_0 n .
 \tag{8}
$$
Indeed the summands are a constant times $n(m/n)^{1-2a}$ and the sizes decrease geometrically.

## 5. A path certificate immune to large boundary weights

The algorithm simply builds the tree and records the sets from §3. The maps below are only for its analysis. Fix $s$, take a maximizing set $S$ of size $s_*\ge s$ and put $\lambda=\lambda(S)=\Lambda_s$. If $\lambda=0$ there is nothing to prove. Let $\gamma$ be the largest recorded quotient for sets of size at least $\max(2,3s/8)$. These include all recorded sets at nodes of size $m\ge3s/4$.

Consider a path $A_0=V,A_1,\ldots,A_d$ whose node sizes satisfy $m_j\ge3s/4$. Each transition $j<d$ uses a selected center $z_j$ and radius $r_j'$ at $A_j$ to reach its child. We will construct paths with the additional invariant
$$
 \text{at least }s_*/2\text{ vertices of }S\text{ lie in the radius-}3r_j'/4
 \text{ ball at that transition.}
 \tag{9}
$$
This invariant holds vacuously at depth zero. Nodes on the path before the last are nonterminal.

Run a **new** load scheme from §2 on all vertices, with one coordinate per transition. Use notation $\ell_{i,j}$ for the load after $j$ transitions, initially zero. If $\ell_{i,j}<1$, define the next coordinate by
$$
 f_{i,j+1}=\min\left(1,\left(4\,\frac{\|G^{A_j}_i-G^{A_j}_{z_j}\|}{r_j'}-3\right)_+\right).
 \tag{10}
$$
Set it to zero if already inactive. This is well defined: every still-active vertex is in $A_j$, by induction, because leaving a child forces the coordinate in (10) to be one. A vertex may become inactive even while still in the child. Final loads are at most two. Let $P_i$ be the tapered coordinates and $u_i=(1-\ell_{i,d})_+$ the final taper of this second scheme. Thus $u$ vanishes off $A_d$.

By (3) with $M=2$, Lipschitz continuity of (10) on its active set, (5), (7) and (8),
$$
 \mathcal E(P)+\mathcal E(u)
 \le 33\cdot16\sum_{j<d}(r_j')^{-2}\mathcal E_{A_j}(G^{A_j})
 \le C_1\gamma n .
 \tag{11}
$$
In fact the common active prefix for a pair uses only edges internal to the corresponding nodes. No estimate on the edges from a child to its complement is needed. Nor is (11) multiplied by a factor for each prior transition.

By (9), each coordinate of $P$ is zero on at least half of $S$. Cauchy–Schwarz applied to the remaining entries of each coordinate gives
$$
 \sum_{i\in S}\|P_i\|^2
 \le 2\sum_{i\in S}\|P_i-\overline P_S\|^2
 \le 2C_1\gamma n/\lambda .
 \tag{12}
$$
By (4) at most $(48/7)C_1\gamma n/\lambda$ vertices in $S$ have $\ell_{i,d}\ge1/2$. The bound is on cumulative losses along the path, not on losses per level.

## 6. Extending the path and proving the approximation

At a nonterminal current node $A=A_d$ let $m=|A|$. To detect distances on the scale $\sigma_m$ without paying for all previous boundaries again, use a unit-vector map $\Psi$ of the points $G^A_i$ with inner products
$$
 \langle\Psi(x),\Psi(y)\rangle
        =\exp(-\|x-y\|^2/\sigma_m^2).
$$
It exists by the expansion of $\exp(2\langle x,y\rangle/\sigma_m^2)$ into nonnegative multiples of tensor powers, followed by the factors $\exp(-\|x\|^2/\sigma_m^2)$ and $\exp(-\|y\|^2/\sigma_m^2)$. The finite Gram matrix suffices. This map is never computed by the algorithm.

Put $H_i=u_i\Psi(G^A_i)$ on $A$ and zero elsewhere. On internal pairs,
$$
 \|H_i-H_j\|^2
  =(u_i-u_j)^2+2u_i u_j(1-e^{-\|G^A_i-G^A_j\|^2/\sigma_m^2}).
$$
On crossing pairs only the first term remains. Thus
$$
 \mathcal E(H)
 \le\mathcal E(u)+2\sigma_m^{-2}\mathcal E_A(G^A)
 \le C_2\gamma n
 \tag{13}
$$
by (5), (8) and (11), for an absolute $C_2\ge C_1$. Crucially the cost of the past taper is **not** multiplied by $\sigma_m^{-2}$.

Suppose for contradiction that $\gamma<c_0(s/n)\lambda$ with $c_0=1/(10000 C_2)$, enlarging $C_2$ to at least one. From (2), (12) and (13), the number of vertices of $S$ that either have $\ell_{i,d}\ge1/2$ or have $\|H_i-\overline H_S\|>1/32$ is at most
$$
 ((48/7)C_1+1024 C_2)\gamma n/\lambda < s_*/8 .
$$
All remaining vertices belong to $A$ and their $u_i$ exceed $1/2$. For any two of them $\|H_i-H_j\|\le1/16$. The displayed distance identity then forces
$\|G_i^A-G_j^A\|<\sigma_m/4$, since $\tfrac12(1-e^{-1/16})>1/256$.

Choose any one of these vertices. By the coverage property of §4 some selected center has all of them in its radius-$3r(z)/4$ ball. This gives a child containing more than $7s_*/8$ vertices of $S$, hence of size at least two and at least $3s/4$. It maintains (9). Starting at the root, the construction thus continues at every nonterminal node. If a node of size two is reached, (12) alone guarantees that it contains more than $7s_*/8$ vertices of $S$. Necessarily $s_*=2$ and that node is $S$ itself, already recorded, contrary to the assumption on $\gamma$. Otherwise continuation contradicts the strict geometric decrease in sizes. This proves $\gamma\ge c_0(s/n)\lambda$.

Return the eligible recorded set of largest quotient. Since its actual gap is at least half the quotient, (1) follows with $c=c_0/2$.

## 7. Rational implementation

For an active set $B$ of size $b\ge2$, if its induced graph is disconnected, use a rational nonzero zero-sum contrast constant on each component; its quotient is zero. If connected and $w_{\min},w_{\max}$ are the least positive and greatest internal weights, its gap is between $w_{\min}/b^2$ and $b w_{\max}$. For the lower bound use a path from the smallest to the largest coordinate of a unit zero-sum vector, whose range is at least $1/\sqrt b$, and Cauchy–Schwarz. The upper bound follows by comparison to the complete graph.

Use a rational basis of the zero-sum space, for instance the differences with the last coordinate vector. Test positivity in that basis of $L_{w[B]}-\tau I$ (by congruence), starting with $\tau=w_{\min}/(2b^2)$ and doubling until the form is not positive semidefinite. The failed test gives a nonzero rational vector with quotient below $\tau$, while the previous test ensures $\tau\le2\lambda(B)$. For clarity the tests can eliminate positive diagonal pivots by completing squares. A negative diagonal gives a witness immediately; a zero diagonal with nonzero off-diagonal gives a negative direction on the two corresponding coordinates, and an isolated zero row is discarded. Back substitution lifts a negative direction through the eliminated squares. All entries have polynomial bit lengths by the minor-ratio formulas for Schur complements and linear solves after clearing denominators. The number of doublings is polynomial in the input length. Normalize by the maximum absolute entry and divide by four.

Thus each local vector is computed from the original rational induced graph, not from approximate coordinates accumulated through the tree. Sums of its squared entries over at most $17m$ steps, taper entries and squared distances have polynomial bit lengths. Ball membership uses squared rational distances and radii. Test (6) exactly by raising both sides to the integer power $50n$. Its first successful index is $O(\log n)$ by §4. With the tree bound in that section, this proves deterministic polynomial bit complexity.
