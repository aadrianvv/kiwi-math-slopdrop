# A sparse band for almost regularity of spanning-tree maximizers

This is an independent companion to [DENSE](DENSE.md), §1 of which gives the historical context. No dense-regime theorem or numerical replay is used here.

**Theorem.** There are absolute constants $D_*>0$ and $c_*>0$ such that, for every $n$ and every integer $m$ with
$$
                        D_*\le d:=2m/n\le c_*n,
$$
**every** simple graph on $n$ vertices and $m$ edges maximizing the number of spanning trees has maximum and minimum degrees differing by at most one.

Thus in particular the result holds along every sequence with $d\to\infty$, $d=o(n)$. Equivalently, to prove the stated theorem it suffices to exclude such a sequence of counterexamples: if no constants worked, one could take $D_*=j,\ c_*=1/j$ successively. The proof does not give optimized constants or claim overlap with any separate dense band. Bounded small average degrees and arbitrary intermediate positive densities are not covered.

The key is to control the Green matrix **entrywise** without assuming a spectral gap. A local boundedness argument uses resistance centroids. Then an exchange of two edges, only one of which is prescribed, forces an averaged Green matrix to be uniformly small.

## 1. Basic resistance bounds

Take a tree-optimal graph along a sequence as above. We may assume $n\ge100d$, $d\ge1000$. There are connected graphs of this order and size, so the optimizer is connected. Write $d_i$ for its degrees, $A$ for the adjacency matrix of the original graph, $D=\operatorname{diag}(d_i)$, $L=D-A$ for the Laplacian, $P=D^{-1}A$ for the transition matrix and $p=d/n$. Constants in all error terms are absolute and estimates indexed by vertices or fixed-size edits are uniform.

Put $R_{ij}=(\mathbf e_i-\mathbf e_j)^TL^+(\mathbf e_i-\mathbf e_j)$, where $L^+$ is the inverse off the constants and zero on them. For an edge $e$ and nonedge $f$, use their endpoint differences $a,b$, respectively. The ratio of spanning-tree counts after replacing $e$ by $f$ is
$$
       (1-R_e)(1+R_f)+(a^TL^+ b)^2\le1.
$$
Indeed this is the two-column determinant lemma on the orthogonal complement of constants, using the matrix-tree theorem; it also applies if the edited graph is disconnected. Write $\lambda=\min_{e}R_e$ over edges. Since $\sum_e R_e=\operatorname{tr}(L^+L)=n-1$, we have $\lambda\le 2/d<1$ and
$$
                 R_f\le \frac{\lambda}{1-\lambda}\le\frac{2}{d-2}
                     \quad\text{for every nonedge }f.             \tag{1}
$$

For any probability vector $\nu$ choose vectors $r_i$ realizing these squared distances with $\sum_i\nu_i r_i=0$: take the columns of $(L^+)^{1/2}$ and subtract their $\nu$-centroid. Write
$$
           v_i=\sum_jP_{ij}r_j,\qquad w_i=r_i-v_i,\qquad M_i=\|r_i\|^2 .
$$
Then
$$
 \langle w_i,r_j\rangle=\frac{\mathbf1_{i=j}-\nu_i}{d_i},
 \qquad
 \langle w_i,w_j\rangle=\frac{\mathbf1_{i=j}}{d_i}
                     -\frac{A_{ij}}{d_i d_j}.
 \tag{2}
$$
This follows from $LL^+=I-\mathbf1\mathbf1^T/n$ and the centering. In particular
$$
 \begin{aligned}
 M_i &=\|v_i\|^2+(1-2\nu_i)/d_i,\\
 R_{ij}&=1/d_i+1/d_j-2A_{ij}/(d_i d_j)+\|v_i-v_j\|^2
                                              \qquad(i\ne j),\\
 \sum_jP_{ij}R_{ij}&=1/d_i+(PM)_i-\|v_i\|^2 .
 \end{aligned}                                                      \tag{3}
$$
The last line is the variance identity at the neighbor centroid.

Over all nonedges the average of $1/d_i+1/d_j$ is at least $2/d$: its sum is $(n-1)\sum_i1/d_i-n\ge n(n-1-d)/d$. Hence (1)–(3) imply
$$
                            \lambda\ge2/(d+2).                       \tag{4}
$$
For a minimum-degree vertex write $d_i=d-u$. The average degree of its $q=n-1-d_i$ nonneighbors (excluding itself) is at most $d+u(d_i+1)/q$. By convexity and (1), (3),
$$
 \frac{2}{d-2}\ge\frac1{d-u}+\frac1{d+u(d_i+1)/q}
                \ge\frac2d+\frac{u}{d^2}\left(1-\frac{d_i+1}q\right).
$$
Thus $u\le5$ in our range.

## 2. Bounding all degrees and centroids

First center at the uniform measure $\nu$ on the set $S=\{i:d_i\le d+10\}$, of size at least $n/2$ by the minimum-degree bound and the mean. For nonadjacent $i,j\in S$ we have
$$
 \|v_i-v_j\|^2\le 2/(d-2)-2/(d+10)\le25/d^2.
$$
Any two vertices of $S$ have a common nonneighbor in $S$ other than themselves, since $|S|>2(d+10)+2$. Their $v_i$ therefore have diameter at most $10/d$. Moreover
$$
 \left\|\sum_i\nu_i v_i\right\|^2=\left\|\sum_i\nu_i w_i\right\|^2
                \le \sum_i\nu_i^2/d_i\le 2/[n(d-5)]
$$
by (2). In particular $\|v_i\|\le11/d$ on $S$.

If $M_i$ is maximal, (3)–(4) give
$$
      2/(d+2)\le1/d_i+M_i-\|v_i\|^2=2(1-\nu_i)/d_i .
$$
Thus $d_i\le d+2$, so **this maximizing vertex belongs to $S$**. Consequently
$$
    \max_i M_i\le 1/(d-5)+121/d^2\le1/d+127/d^2 .
$$
Applying the last line of (3) at an arbitrary vertex gives
$$
  1/d_i\ge2/(d+2)-\max M\ge1/d-131/d^2 .
$$
Hence $d-5\le d_i\le d+200$ for all $i$ and $\|v_i\|\le19/d$ by (3).

For the rest of the proof recenter at the stationary probability $\pi_i=d_i/(nd)$. This shifts every $v_i$ by a common vector of norm at most $19/d$, since the previous $\pi$-centroid of the $r_i$ equals that of the $v_i$ by $\pi^TP=\pi^T$. Define
$$
          G_{ij}=\langle r_i,r_j\rangle,\qquad
          K_{ij}=d^2\langle v_i,v_j\rangle,\qquad K=d^2PGP^T .
$$
Then $K$ is positive semidefinite, $K\pi=0$, and $|K_{ij}|\le38^2$. These bounds do not assume any mixing rate.

## 3. A Green matrix identity

Write $J=\mathbf1\mathbf1^T$ and $C=d^2PD^{-1}P^T$. From (2),
$$
 \begin{aligned}
 (I-P)G&=D^{-1}-J/(nd), \qquad PG=GP^T,\\
 G_{ij}&=\frac{\mathbf1_{i=j}}{d_i}+
                 \frac{A_{ij}}{d_i d_j}-\frac2{nd}+\frac{K_{ij}}{d^2},\\
 K&=C-pJ+PK=C+PC-2pJ+PKP^T .
 \end{aligned}                                                       \tag{5}
$$
For the second line expand $r_i=v_i+w_i$. For the third use $(I-P)K=d^2P(I-P)GP^T$ and $PK=KP^T$. In particular $C_{ij}=|N(i)\cap N(j)|/d+O(1/d)$ uniformly by §2, and $PC$ has nonnegative entries. Since the final matrix in the third line is positive semidefinite (namely $PKP^T$), writing $\xi=p+1/d$ gives
$$
       K_{ii}\ge1-O(\xi),\qquad
       (PK)_{ii}=K_{ii}-C_{ii}+p\ge-O(\xi).                       \tag{6}
$$
For a uniformly chosen oriented edge $(u,v)$, its initial vertex is distributed as $\pi$, and given $u$ its other endpoint has row law $P_{u\cdot}$. Hence
$\mathbb E K_{uv}=\sum_u\pi_u(PK)_{uu}\ge-O(\xi)$.

## 4. A two-edge test and uniform decay

For a change of graph supported on at most four vertices, with Laplacian increment $\Delta$ of bounded entries, the spanning-tree ratio is $\det(I+G\Delta)$: the determinant on the constants complement is unchanged by the translation used to center the embedding. More explicitly, if $U$ has orthonormal columns spanning that complement, $U^TGU=U^TL^+U$, $\Delta=UU^T\Delta UU^T$, and one uses $\det(I+XY)=\det(I+YX)$. The determinant reduces further to the principal matrices on the support by the same identity. There $G=I/d+O(1/d^2)$ by (5) and §2, in fixed dimension. Thus the ratio is positive for large $d$ and optimality gives
$$
 0\ge d^2\log\frac{\tau'}{\tau}
       = d^2\operatorname{tr}(G\Delta)-\tfrac12\operatorname{tr}\Delta^2
                                                      +O(1/d).     \tag{7}
$$
Indeed the error inside the unscaled logarithm is $O(d^{-3})$ by the trace series and the fixed-support entry estimate. This argument handles simultaneous deletion and addition; no successive inverse bounds are needed.

Fix any edge $ij$. Choose a uniformly random oriented edge $(u,v)$. When all four vertices are distinct and $iu,jv$ are nonedges, replace $ij,uv$ by $iu,jv$. The diagonal increment vanishes, $\operatorname{tr}\Delta^2=8$, and the first term on the right of (7) is
$$
                       4+2(K_{ij}+K_{uv}-K_{iu}-K_{jv})+O(1/d),
$$
by the original adjacency entries in (5). The inadmissible orientations have probability $O(p)$, since each endpoint marginal is $\pi$, every point mass is $O(1/n)$ and the two forbidden neighborhoods have size $O(d)$ each. Using uniform boundedness of $K$ to include those orientations, (7) yields
$$
 K_{ij}+\mathbb E K_{uv}\le \mathbb E(K_{iu}+K_{jv})+O(\xi)=O(\xi)
$$
by $K\pi=0$. Thus $K_{ij}\le O(\xi)$ on **every** edge by (6).

Consequently $(PK)_{ii}\le O(\xi)$ for every $i$. By (5)–(6),
$$
           K_{ii}=1+O(\xi),\qquad
           0\le(PKP^T)_{ii}\le O(\xi).
$$
Cauchy–Schwarz in the Gram representation of $K$ gives
$$
 |(PK)_{ij}|\le\sqrt{(PKP^T)_{ii}K_{jj}}=O(\sqrt\xi)
                    \qquad\text{for all }i,j .                    \tag{8}
$$
In particular $K_{ij}=C_{ij}+O(\sqrt\xi)$, so $K_{ij}\ge-O(\sqrt\xi)$ everywhere as well.

## 5. Excluding a degree gap

Suppose $d_x-d_y\ge2$. Let $R=N(x)\setminus(N(y)\cup\{y\})$, with $h=|R|\ge d_x-d_y$. For every $z\in R$, remove $xz$ and insert $yz$. The first term on the right of (7) is now
$$
 d_x-d_y+K_{yy}-K_{xx}+2+2(K_{xz}-K_{yz})+O(1/d)
$$
and $\operatorname{tr}\Delta^2=6$. Here $d^2(1/d_y-1/d_x)=d_x-d_y+O(1/d)$ by §2. Therefore
$$
                1\le d_x-d_y-1\le 2(K_{yz}-K_{xz})+O(\xi).          \tag{9}
$$
If $h/d\to0$ on a subsequence, the symmetric difference of the neighborhoods has size at most $2h+2$. Consequently $|C_{yz}-C_{xz}|=o(1)$ uniformly by the codegree estimate. Equation (8) now contradicts (9).

Otherwise we may take a subsequence on which $h/d$ stays bounded below by a positive constant. For $i=x,y$, (8) gives
$$
             \sum_{z\in N(x)} K_{iz}=d_x(PK)_{xi}=O(d\sqrt\xi).
$$
Each summand is at least $-O(\sqrt\xi)$, so the sum over $R$ is at most $O(d\sqrt\xi)$ and at least $-O(d\sqrt\xi)$. Averaging (9) over $R$ is again impossible since $\xi\to0$. This excludes every counterexample sequence and proves the theorem.
