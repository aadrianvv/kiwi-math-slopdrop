# Sharp symmetric flatness in dimensions at most five

Research draft. Proposed proof, not externally reviewed. This argument uses the classical classification of low-dimensional secondary cones; the seven finite ray calculations are independently replayable with the accompanying standard-library Python verifier.

## 1. Statement

Let $U\subset\mathbb R^n$ be an origin-symmetric convex body and $\Lambda$ a full lattice. Write
$$
\mu(U,\Lambda)=\max_t\min_{z\in\Lambda}\|t-z\|_U,\qquad
\lambda_1(U^\circ,\Lambda^*)=\min_{0\ne v\in\Lambda^*}h_U(v),
$$
where $h_U$ is the support function. We write $\mu_2,\lambda_{1,2}$ for the Euclidean case.

**Theorem.** For $1\le n\le5$,
$$
\boxed{\quad\mu(U,\Lambda)\,\lambda_1(U^\circ,\Lambda^*)\le n/2.\quad}
\tag{1}
$$
Equality holds if and only if $U$ is a scalar multiple of the convex hull of a lattice basis and its negatives.

Equivalently, the maximal lattice width of a hollow centrally symmetric body in these dimensions is $n$, attained only by translates of the corresponding dilated cross-polytopes. Indeed $t+rU$ is hollow if and only if $r\le d_U(t,\Lambda)$, and its lattice width is $2r\lambda_1(U^\circ,\Lambda^*)$. In particular this proves [Tao's 2010 conjecture](https://mathoverflow.net/questions/34599/polar-body-of-a-convex-body-that-avoids-a-lattice) in these dimensions: if $\operatorname{int}U+\mathbb Z^n$ does not cover, then $\mu\ge1$ and the closed polar contains a nonzero element of $(2/n)\mathbb Z^n$.

The proof establishes the stronger **Euclidean** estimate
$$
\mu_2(\Lambda)\,\lambda_{1,2}(\Lambda^*)\le\sqrt n/2
\tag{2}
$$
in precisely these dimensions. In fact (2) fails in every larger dimension. This obstruction is to our auxiliary estimate only, **not** to (1).

The one-dimensional statement is immediate. The two-dimensional symmetric bound and its equality cases were already given by [Averkov–Wagner, Theorem 2.4](https://arxiv.org/pdf/1003.4365#page=4). The argument below treats those cases uniformly with dimensions three through five.

## 2. Compatible quadratic forms

For a positive semidefinite matrix $R$ with rational kernel, write $R[x]=x^t R x$ and
$$
m(R)=\max_{x\in\mathbb R^n}\min_{z\in\mathbb Z^n} R[x-z].
$$
The extrema exist, by quotienting out the kernel: after an integral unimodular basis change $R=R'\oplus0$ with $R'$ positive definite. Indeed the integral kernel lattice is primitive and a basis extends to an integral basis.

We use Voronoi's second reduction theorem. For clarity, the inputs are as follows.

* The closures of the cones of Delaunay triangulations form a rational polyhedral fan covering the positive definite matrices, with each ray positive semidefinite and of rational kernel. If $S$ is a simplex of such a triangulation, let $\ell_{S,R}$ interpolate $R$ affinely on its vertices. For $R$ in the closed cone,
$$
R[z]\ge\ell_{S,R}(z)\qquad(z\in\mathbb Z^n).
\tag{3}
$$
This is the empty-sphere condition, linear in the entries of $R$. Conversely the inequalities for all simplices put a positive semidefinite form into the closed cone: add a small positive multiple of an interior form to make all inequalities strict away from the simplex vertices. The faces correspond to coarsenings. See [Dutour Sikirić, Garber, Schürmann and Waldmann (DGSW), §3, Theorems 3.2 and 3.4](https://arxiv.org/pdf/1507.00238#page=4).
* A positive definite form is **rigid** when the cone for its Delaunay subdivision has dimension one. Up to scaling and integral change of basis, the only such forms in dimensions at most four are the unit form in dimension one and the root lattice $D_4$ in dimension four. See [Vallentin, *Sphere Coverings, Lattices, and Tilings (in Low Dimensions)*, following Definition 3.3.6](https://mediatum.ub.tum.de/doc/602017/00000011.pdf#page=42) and [§4.4.1, p. 51, “Extreme Rays”](https://mediatum.ub.tum.de/doc/602017/00000011.pdf#page=57).
* There are exactly **seven** inequivalent rigid positive definite forms in dimension five. See [Baranovskii and Grishukhin (2001)](https://www.sciencedirect.com/science/article/pii/S0195669801905104), [Vallentin §4.5.2, pp. 63–64](https://mediatum.ub.tum.de/doc/602017/00000011.pdf#page=69), and the later complete classification [DGSW, Table 1, dimension-one row](https://arxiv.org/pdf/1507.00238#page=12). The verifier uses Vallentin's representatives and also verifies rigidity and inequivalence itself. It relies on the **published count**, not on an independent rerun of the classification.

Here a ray of rank $k$ in any of our closed triangulation cones reduces to a rigid form in dimension $k$. To see this, write its generator as $R=R'\oplus0$ as above. By (3), the interpolating affine function is constant in the kernel directions, since it is bounded above along full integer lines parallel to them. Thus each simplex projects onto a spanning set of vertices in a single Delaunay cell for $R'$: the projected affine function is a supporting plane below the lifted lattice, with equality at the projected vertices. If $R'$ were not rigid, it would be the average of two nonproportional forms in the same relatively open secondary cone. Every projected simplex would still lie on one lower supporting plane for each form. Lifting back, both forms satisfy (3), contrary to extremality.

Now let $Q$ be positive definite and choose one closed triangulation cone containing it. Decompose
$$
Q=\sum_a R_a
$$
into positive multiples of that cone's ray generators. We claim
$$
m(Q)\le\sum_a m(R_a).
\tag{4}
$$
This need not be inferred from separate nearest-point choices. Given $x$, take a **single** simplex $S$ containing it and use its barycentric coefficients to choose a random vertex $X$ with $\mathbb E X=x$. For each $R=R_a$ write $\ell_{S,R}(z)=2c^t R z+b$; this is possible by the kernel argument above. By (3) and equality on vertices, $R[X-c]$ is identically $\min_{z\in\mathbb Z^n} R[z-c]$. Hence
$$
\mathbb E R[X-x]=\mathbb E R[X-c]-R[x-c]\le m(R).
$$
Summing for that same $X$ and then taking the maximum over $x$ proves (4).

## 3. Ray certificates and the trace bound

For every ray above we prove a decomposition
$$
R=\sum_j c_j v_jv_j^t,\qquad
c_j>0,\quad 0\ne v_j\in\mathbb Z^n,\qquad
4m(R)\le\sum_j c_j .
\tag{5}
$$
This property is preserved under positive scaling, unimodular changes of coordinates, and adjoining a zero block.

For the rank-one unit form use $m=1/4$. For $D_4=\{z\in\mathbb Z^4:\sum z_j\text{ even}\}$ use the four coordinate functionals on a basis of $D_4$, with coefficients one. To see $m\le1$, first round all coordinates to nearest integers. Let $a\le1/2$ be the largest absolute error. If the rounded sum is odd, change the rounding in such a coordinate to the other neighbor; the new squared error is at most $4a^2+1-2a\le1$. If the sum is even the cost is at most $4a^2$.

For rank five the following are exact. Here the index is that of Vallentin, and the number of vertices refers to the Dirichlet–Voronoi cell.

| Ray | Vertices | $4m(R)$ | $\sum c_j$ |
|---|---:|---:|---:|
| 1 | 42 | 5 | 5 |
| 2 | 96 | 6 | 6 |
| 3 | 180 | $26/3$ | 9 |
| 4 | 192 | 7 | $15/2$ |
| 5 | 282 | 11 | 12 |
| 6 | 342 | 13 | 14 |
| 7 | 366 | 12 | 13 |

The integer data and full verification algorithm are in §6 and the accompanying file. In particular (4) and (5) produce, for any $Q$ under consideration, a decomposition
$$
Q=\sum_j c_j v_j v_j^t,\qquad 4m(Q)\le\sum_j c_j .
\tag{6}
$$
For $\Lambda=B\mathbb Z^n$ take $Q=B^tB$, so $m(Q)=\mu_2(\Lambda)^2$. Put $w_j=B^{-t}v_j\in\Lambda^*\setminus\{0\}$. Conjugating (6) gives $I=\sum_j c_j w_j w_j^t$, whence
$$
n=\sum_j c_j|w_j|^2
\ge \lambda_{1,2}(\Lambda^*)^2\sum_j c_j
\ge4\lambda_{1,2}(\Lambda^*)^2\mu_2(\Lambda)^2.
$$
This proves (2). In equality, the shortest dual vectors span the space.

## 4. John reduction and rigidity

By a simultaneous linear transformation of $U,\Lambda$, put $U$ in symmetric John position. The inclusions and their duals are
$$
B_2^n\subseteq U\subseteq\sqrt n B_2^n,\qquad
n^{-1/2}B_2^n\subseteq U^\circ\subseteq B_2^n.
$$
Thus $\mu(U,\Lambda)\le\mu_2(\Lambda)$ and $\lambda_1(U^\circ,\Lambda^*)\le\sqrt n\,\lambda_{1,2}(\Lambda^*)$. This and (2) give (1).

For equality scale the lattice so $\lambda_{1,2}(\Lambda^*)=1$. Then $\mu(U,\Lambda)=\mu_2(\Lambda)=\sqrt n/2$ and $\lambda_1(U^\circ,\Lambda^*)=\sqrt n$. For every unit dual lattice vector $w$ we have $h_U(w)=\sqrt n$, so $\sqrt n\, w\in U$. Use the contact decomposition from John's theorem:
$$
I=\sum_i a_i u_i u_i^t,\qquad a_i>0,\quad |u_i|=h_U(u_i)=1,\quad \sum_i a_i=n .
$$
Each $|\langle w,u_i\rangle|\le1/\sqrt n$, with equality for every $i$ by the decomposition. For any two nonparallel unit dual vectors $w,w'$ put $b=w\pm w'$. Now $|\langle b,u_i\rangle|$ is either zero or $2/\sqrt n$. Consequently
$$
\sqrt n\le h_U(b)\le\sum_i a_i|\langle b,u_i\rangle|
=\tfrac{\sqrt n}{2}|b|^2
=\sqrt n(1\pm\langle w,w'\rangle).
$$
Using both signs proves orthogonality. Since these vectors span, after rotation $\Lambda^*\supseteq\mathbb Z^n$ and its only unit vectors are the signed coordinate vectors.

Suppose $q=[\Lambda^*:\mathbb Z^n]>1$. Pick a uniformly random class from this quotient and represent it by $v$ with coordinates in $[-1/2,1/2]$. Every nonzero class has $|v|^2>1$. On the other hand each coordinate modulo one is uniform on some subgroup of order $m$. Summing squares, its mean squared distance to the integers equals $(m^2-1)/(12m^2)$ for odd $m$ and $(m^2+2)/(12m^2)$ for even $m$, hence is at most $1/8$. Thus
$$
(q-1)/q < \mathbb E|v|^2\le n/8.
$$
Only $n=5$, $q=2$ remains. The nonzero class then has all five coordinates equal to $1/2$ modulo one, since its squared length must exceed one.

In this last case $\Lambda$ consists of the integer vectors of even coordinate sum. For any point with Euclidean distance $\sqrt5/2$ from $\Lambda$, the error of a nearest lattice approximation has all coordinates $\pm1/2$: ordinary coordinate rounding with largest error $a\le1/2$ costs at most $5a^2$ in squared distance, or $5a^2+1-2a$ if the parity must be changed, both strictly below $5/4$ for $a<1/2$. Apply this to a point attaining $\mu(U,\Lambda)$. Its nearest Euclidean error $y$ satisfies $\|y\|_U=|y|=\sqrt5/2$. Since $B_2^5\subseteq U$, the common boundary point $y/|y|$ has supporting unit normal $y/|y|$, giving $h_U(y)=|y|$. But $y\in\Lambda^*\setminus\{0\}$, contradicting $h_U(y)\ge\sqrt5$.

Hence $\Lambda^*=\Lambda=\mathbb Z^n$. At any point attaining $\mu(U,\Lambda)$, the Euclidean bound requires that all coordinates are half-integers. Each sign vector $s$ gives a nearest error $s/2$, and the same supporting-plane argument gives $h_U(s)=\sqrt n$. Thus $U\subseteq\sqrt n B_1^n$, with reverse inclusion by the points $\pm\sqrt n\, e_j\in U$. Conversely the standard cross-polytope and standard lattice give equality by taking the half-integral center.

## 5. Why (2) stops here

Let $L$ be the root lattice $E_6$ in the basis with Gram matrix $A$ having diagonal 2 and off-diagonal $-1$ on edges $12,23,34,45,36$, zero elsewhere. Direct elimination gives $\det A=3$ and $(A^{-1})_{11}=4/3$. Thus the first dual basis vector $u$ has squared length $4/3$, and represents a generator of $L^*/L$ of order three. Since $L$ is even, all squared lengths in $\pm u+L$ are congruent to $4/3$ modulo 2. Hence $\lambda_{1,2}(L^*)^2=4/3$ and $d_2(u,L)^2=4/3$. For $n\ge6$ take
$$
\Lambda=L\oplus(\sqrt3/2)\mathbb Z^{n-6}.
$$
Its dual squared minimum is still $4/3$ and its squared covering radius is at least $4/3+3(n-6)/16$. Their product is at least $16/9+(n-6)/4>n/4$. This refutes (2) above dimension five and says nothing negative about (1).

## 6. Exact verification of the rank-five table

Run `python3 verify_rays.py` with Python 3.9 or later, without optimization. Only integers and rational numbers are used.

1. The lower triangles in `M` give the seven symmetric matrices. Gaussian elimination checks positive pivots and forms $A=R^{-1}$. In `CERT` each word denotes a vector by its entries $-1,0,1$, with coefficient one except that all coefficients for $R_4$ are $1/2$. The verifier checks the full matrix identities (5).
2. In coordinates $y=2Rx$, the Dirichlet–Voronoi cell of zero is cut out by $v\cdot y\le R[v]$ for all integral $v\ne0$, and $4R[x]=A[y]$. Start with the box from $v=\pm e_i$. Cut by the remaining selected inequalities: take all $0\ne v\in[-2,2]^5\cap\mathbb Z^5$ with $R[v]$ at most $2,4,5,4,9,10,10$ for the respective matrices. Even an **outer** approximation gives a valid upper bound on $4m(R)$ by maximizing $A[y]$ on its vertices.
3. At each cut retain all feasible vertices, adding the intersection with every edge whose endpoints are strictly on opposite sides. The polytope stays full dimensional since zero satisfies every inequality strictly. Incidence masks record all equalities. A pair of vertices forms an edge exactly when their common tight constraints are satisfied at equality by no other vertex: those constraints define their smallest common face. At least four constraints must be common for an edge in dimension five. With homogeneous vertex coordinates and positive denominators the intersection is an integer linear combination with coefficients the opposite absolute homogeneous slacks. Its tight constraints are exactly the common ones and the new cutting plane.
4. To check that the resulting vertices are the actual cell vertices, let $H$ be the computed maximum of $A[y]$. Any missing violated or tight normal at any vertex would satisfy $R[v]\le v\cdot y\le\sqrt{R[v]H}$, so $R[v]\le H$ and $v_i^2\le A_{ii}H<16$; the last bounds are checked. Enumerate these candidates in $[-3,3]^5$, checking every vertex and collecting its tight normals. This proves equality with the genuine cell. The seven vertex counts are distinct, proving inequivalence.
5. For an additional verification of rigidity, every form $S$ with the same Delaunay subdivision must admit, at each old Voronoi vertex $y$, an unknown vector $y'$ with $v\cdot y'=S[v]$ for all the tight normals found at $y$: these lattice points together with zero are cospherical for $S$. Use the 15 independent quadratic coefficients (doubling the off-diagonal matrix entries). Modulo the prime 1009, the five columns of each local vector variable have full rank, and after eliminating them the global system in the quadratic coefficients has rank 14. Equivalently the full integer system has rank at least $5N+14$ over the rationals for $N$ vertices, by a nonzero minor modulo 1009. Thus its solution space has dimension at most one; it contains the given form and corresponding centers, so each ray is rigid. Together with the cited count of seven this also guards against an accidental substitution of inequivalent non-rigid matrices.
