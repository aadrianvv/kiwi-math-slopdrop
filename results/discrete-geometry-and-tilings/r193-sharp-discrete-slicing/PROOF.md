# Sharp order in Koldobsky's discrete slicing problem, in every codimension

> **Review status:** Proposed proof; literature and mathematical assessment in [R193](../../../review/reports/r193.md). Not formally verified.

## Statement

Let $G_\Lambda(S)=\#(S\cap\Lambda)$. A lattice subspace is a linear subspace spanned by lattice vectors.

**Theorem.** Let $n\ge2$, let $\Lambda$ be a full-rank lattice in $\mathbb R^n$, and let $K$ be an origin-symmetric convex body such that $K\cap\Lambda$ spans $\mathbb R^n$. Put
$$
 v=\left(\frac{\operatorname{vol}_n(K)}{\det\Lambda}\right)^{1/n}.
$$
For each $1\le j<n$ there is an $(n-j)$-dimensional lattice subspace $H$ such that
$$
 \boxed{\quad G_\Lambda(K)\le (C n v)^j\,G_\Lambda(K\cap H).\quad} \tag{1}
$$
One may take $C=6\cdot2^{16}$. We do not optimize the absolute constant. If $D_{n,j}$ denotes the best factor in place of $(Cn)^j$ before $v^j$, then
$$
             \left(\frac{n}{2e}\right)^j\le D_{n,j}\le (Cn)^j.
$$
Indeed the standard crosspolytope $\operatorname{conv}\{\pm e_i\}$ with $\Lambda=\mathbb Z^n$ has volume $2^n/n!$ and $2n+1$ lattice points, of which at most $2(n-j)+1$ lie in any such subspace. This gives the lower bound by $n!\ge(n/e)^n$.

In particular the optimal hyperplane constant has order $n$. The question, posed by Koldobsky in 2013, originally asked for a dimension-dependent bound; existence was already proved. The issue here is **sharp growth**, not a first finiteness proof or the exact numerical optimum.

### Comparison

* [Alexander–Henk–Zvavitch, arXiv:1511.02702, pp. 2 and 9–10](https://arxiv.org/pdf/1511.02702#page=9) state the question and prove a bound of the form $C_0^n n^j v^j$ for general origin-symmetric bodies (Theorem 8 of that version) and $(C_0 n)^j v^j$ for unconditional bodies (Theorem 9). Our first reduction uses their successive-minima approach.
* [Regev, arXiv:1608.04945, pp. 1 and 3](https://arxiv.org/pdf/1608.04945) explicitly asks for order $n$ and proves a hyperplane fraction at least $\min(1,c n^{-1}\operatorname{vol}(K)^{-1/(n-1)})$ in the standard lattice. This gives the desired order for $\operatorname{vol}(K)\le A^{n^2}$ with any fixed $A>1$, allowing the constant to depend on $A$. Regev uses a random dual normal from a discrete Gaussian. We use differences of two uniform dual points, with an estimate excluding an entire previously selected subspace.
* [Freyer–Henk, arXiv:2303.15976, Corollary 1.2 and the following paragraph](https://arxiv.org/pdf/2303.15976#page=2) obtain a polynomial hyperplane bound in unrestricted volume and suggest linear order. We impose no upper bound on the volume and no unconditionality.

## 1. The product test

Apply a linear change of coordinates to take $\Lambda=\mathbb Z^n$, without changing $v$. Set $T=nv$ and let $a_1\le\cdots\le a_n$ be the successive minima of
$$
 K^\circ=\{u:h_K(u)\le1\},\qquad h_K(u)=\max_{x\in K}u\cdot x.
$$
Every $a_i\ge1$: each nonzero integer functional is nonzero on some lattice point of $K$, and we have symmetry. By Minkowski's second theorem and Kuperberg's reverse volume-product bound (see [Freyer–Henk, (2.1) and (2.3)](https://arxiv.org/pdf/2303.15976#page=3)),
$$
 \prod_{i=1}^n a_i\le\frac{2^n}{\operatorname{vol}(K^\circ)}
 \le (2/\pi)^n n!\operatorname{vol}(K)\le T^n. \tag{2}
$$
Thus $T\ge1$. Write $k=n-j$ and $P=\prod_{i\le j}a_i\le T^j$, by monotonicity of the geometric means of the initial products.

Independent integer normals attaining the first $j$ minima take at most $\prod_{i\le j}(2\lfloor a_i\rfloor+1)\le3^jP$ joint values on $K\cap\mathbb Z^n$. Let $H$ be their common kernel. Each nonempty fiber of lattice points is contained in a coset of the rank-$k$ lattice $\Gamma=H\cap\mathbb Z^n$. Partition this coset modulo $2\Gamma$. Within one class choose a point $x_0$ of the fiber and map each point $x$ of that class in the fiber to $(x-x_0)/2$. This gives an injection into $K\cap\Gamma$ by symmetry and convexity. Hence
$$
 G_{\mathbb Z^n}(K)\le 2^k3^jP\,G_{\mathbb Z^n}(K\cap H). \tag{3}
$$
This suffices if $j\ge n/2$ or $P\le 2^{-n}T^j$. We may therefore assume
$$
 j<n/2,\qquad P>2^{-n} T^j.
$$
For $1\le r\le j$ put $B_r=\prod_{i\le r}(a_i/T)$. By (2) and the ordering, the geometric mean from $r+1$ to $j$ is at most that from $r+1$ to $n$ when $r<j$. Thus
$$
 2^{-n}<B_j\le B_r (1/B_r)^{(j-r)/(n-r)}
       =B_r^{(n-j)/(n-r)}.
$$
It follows, also for $r=j$, that
$$
      \prod_{i\le r}a_i\ \ge\ 4^{-n} T^r\qquad (0\le r\le j). \tag{4}
$$
This controls every short initial product with just one exponential loss, not an exponential loss per direction.

## 2. Moderate volume: collisions outside a subspace

Suppose first $T\le16^n$. Let $D=2^{16}$, $R=D T$, and
$$
 S=RK^\circ\cap\mathbb Z^n,\qquad N=|S|.
$$
A translate of $(R/2)K^\circ$ contains at least its volume in lattice points by averaging over a unit cell. Subtracting one of them embeds those points into $S$. Therefore
$$
 N\ge (R/2)^n\operatorname{vol}(K^\circ)\ge D^n
$$
by the same volume-product bound as in (2).

**Low-rank count.** If $W$ is a lattice subspace of dimension $r<j$, then
$$
 |2RK^\circ\cap W\cap\mathbb Z^n|\le
 \prod_{i=1}^r\max(1,8R/a_i)\le 4^n(8D)^r. \tag{5}
$$
For the first bound, let $\Gamma=W\cap\mathbb Z^n$ and refine residue classes of our finite set modulo $2^\ell\Gamma$ to classes modulo $2^{\ell+1}\Gamma$, starting at $\ell=0$. Within a current class, subtract a fixed member and divide by $2^\ell$. The differences lie in $(4R/2^\ell)K^\circ\cap\Gamma$, whose span has dimension at most $\#\{i\le r:a_i\le4R/2^\ell\}$. A rank-$s$ group has at most $2^s$ images modulo $2\Gamma$ since the image factors through its own quotient by doubles. Hence each current class has at most $2^s$ children with $s$ bounded by the indicated dimension. Eventually all points are separated. Each index with $a_i\le4R$ contributes a factor $2^{1+\lfloor\log_2(4R/a_i)\rfloor}\le8R/a_i$, and the others contribute one. The second bound uses (4) for the initial segment with $a_i\le8R$.

Take independent uniform $U,V$ in $S$. For each $x\in K\cap\mathbb Z^n$ the integer $U\cdot x$ has at most $2\lfloor R\rfloor+1$ possible values. Cauchy–Schwarz gives
$$
 \mathbb P\big((U-V)\cdot x=0\big)\ge\frac1{2\lfloor R\rfloor+1}
 \ge \frac1{3R}.
$$
On the other hand, conditionally on $U$, (5) bounds the number of $V$ for which $U-V\in W$. Since $r\le j-1\le n/2-1$,
$$
 \mathbb P(U-V\in W)
 \le\frac{4^n(8D)^r}{D^n}
 \le\frac1{8D}\left(\frac{4\sqrt8}{\sqrt{D}}\right)^n
 \le\frac1{8D\,16^n}\le\frac1{8R}.
$$
This includes the diagonal event $U=V$ even for $W=\{0\}$. Consequently each $x$ has probability at least $1/(6R)$ of being annihilated by $U-V$ with $U-V\notin W$.

Start with $W=\{0\}$. Sum this last probability over the lattice points of $K\cap W^\perp$. Some difference outside $W$ annihilates at least a $1/(6R)$ fraction of those points. Add it to the span $W$ and repeat. After $j$ steps the orthogonal complement is a lattice $k$-plane satisfying (1). The argument never assumes that the surviving points span their current subspace.

## 3. Large volume: successive central restrictions

We record elementary facts for an origin-symmetric convex body $A$ in a $d$-dimensional Euclidean space and a full lattice $\Delta$ in that space. Put $h=\min_{0\ne u\in\Delta^\star}h_A(u)$, where $\Delta^\star$ is the dual lattice. Take a minimizing $u$, necessarily primitive. Set $E=u^\perp$, $\Gamma=E\cap\Delta$, $A'=A\cap E$.

For $d\ge2$ the minimum in the restricted space satisfies
$$
 \min_{0\ne w\in\Gamma^\star}h_{A'}(w)\ge h/2. \tag{6}
$$
In fact $\Gamma^\star$ is the orthogonal projection of $\Delta^\star$: extend a basis of $\Gamma$ by an element of $\Delta$ pairing to one with $u$, then extend any integer homomorphism on $\Gamma$ to this basis. For a nonzero $w$ take a lift $z\in\Delta^\star$. The identity
$$
 h_{A'}(w)=\inf_{t\in\mathbb R} h_A(z+tu)
$$
is the norm-preserving extension theorem for the functional $w$ on the subspace, with the norm having unit ball $A$. For any $t$, rounding it to a nearest integer $q$ gives
$$
 h\le h_A(z+qu)\le h_A(z+tu)+h/2
$$
because $z+qu$ projects to the nonzero $w$. This proves (6).

In particular the covering radius $\mu(A,\Delta)$, the least $\mu$ with $\Delta+\mu A$ equal to the space, satisfies
$$
 \mu(A,\Delta)\le\frac{2^d-1}{2h}. \tag{7}
$$
The one-dimensional formula is immediate. In general move a target point to the nearest integer level of the functional $u$ at cost at most $1/(2h)$ in the norm of $A$, using a vector of $A$ attaining $h$. This level contains a lattice point by primitivity. Subtract it, then use induction with $A'$ and $\Gamma$; by (6) the extra cost is at most $(2^{d-1}-1)/h$. This elementary exponential estimate suffices in the present range.

Two further comparisons will be useful. For $\mu=\mu(A,\Delta)<1$,
$$
 (1-\mu)^d\frac{|A|_d}{\det\Delta}
 \le G_\Delta(A)\le
 (1+\mu)^d\frac{|A|_d}{\det\Delta}. \tag{8}
$$
Indeed, assign each point to a nearest lattice point in the norm of $A$, breaking ties in a translation-invariant order (e.g. lexicographic in lattice coordinates). These measurable cells are translates of one fundamental region contained in $\mu A$. Cells for lattice points of $A$ cover $(1-\mu)A$ and lie in $(1+\mu)A$. Also
$$
 \frac{|A|_d}{\det\Delta}\le
 2h\,\frac{|A'|_{d-1}}{\det\Gamma}. \tag{9}
$$
By convexity and symmetry the central section has the largest volume among parallel sections, by Brunn–Minkowski. Their total thickness is $2h/\|u\|_2$. The lattice layers have spacing $1/\|u\|_2$, hence $\det\Gamma=\|u\|_2\det\Delta$, giving (9).

Now suppose $T>16^n$. By (4) we have $a_1\ge4^{-n}T>4^n$. Starting at $(K,\mathbb Z^n)$, take $j$ successive restrictions as in (6), always using a shortest dual functional for the current body and lattice. After $i$ restrictions let $h_i$ be the current minimum. Then
$$
 2^{-i}a_1\le h_i\le a_{i+1}\qquad(0\le i\le j).
$$
The lower bound follows from (6). For the upper bound, of the first $i+1$ independent original dual vectors at least one is nonzero on the current codimension-$i$ space. Its restriction is integral on the current lattice and its support cannot increase.

At each stage (7) gives a covering radius less than
$$
 \frac{2^{n-i}}{2\cdot 2^{-i}4^n}=2^{-n-1}\le\frac1{4n}.
$$
Multiply (9) over the $j$ restrictions and use (8) at the initial and final stages. The resulting central lattice subspace $H$ satisfies
$$
 \frac{G_{\mathbb Z^n}(K)}{G_{\mathbb Z^n}(K\cap H)}
 \le \frac{(1+1/(4n))^n}{(1-1/(4n))^{n-j}}
       \prod_{i=0}^{j-1}2h_i
 \le 2\cdot 2^j P\le (4T)^j .
$$
Here $(1+1/(4n))^n\le e^{1/4}$ and $(1-1/(4n))^{n-j}\ge3/4$. This proves (1) in the final case and completes the proof.

## Reviewed companion from the December campaign

PASS upgrade R193 #12. General centroid-zero bodies with spanning lattice points, any codimension j, same volume-normalized (C n v)^j bound; no symmetry or new sharp count-normalization claim. R193 supplies symmetric dual collision skeleton; Freyer–Henk arXiv:2303.15976 centered count bounds prior. Checked centroid symmetric core ≥2^-n volume by convolution/Jensen, cover K by ≤6^n core translates and mod2 fiber bound. Difference body polar successive minima ≥1, product via reverse volume product and Rogers–Shephard, sparse case and initial small-minima product threshold. Moderate volume lattice-count bounds by dyadic rank of residue refinements, dual random pairs collision yields fraction ≥1/(6DT) outside forbidden rank span; iterate. Dense case restricting symmetric difference body retains h_i≥a1/2^i, elementary covering radius and lattice fundamental cells fit beta central K sections by K−K⊂(n+1)K; projected volume ≤ product layer widths with covolume cancellation. Original centroid Fradelizi slice factor ≤e^j applied once, not assuming restrictions centered. Corollary volume ≤4^n count via symmetric core averaging. Stronger scope but not new independent rank. See [discrete-slicing-centered-nonsymmetric-sharp](supporting/discrete-slicing-centered-nonsymmetric-sharp.md).
