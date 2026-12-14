# A finite rational construction of lattice completions

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

**Target.** G. Codenotti and A. Freyer, [*Lattice reduced and complete convex bodies*](https://doi.org/10.1112/jlms.12982), J. Lond. Math. Soc. (2) **110** (2024), e12982, Question 3.24. Their Theorem 3.20 proves existence; after Proposition 3.22 they describe the symmetric construction and ask for an explicit construction for a nonsymmetric polytope. The issue here is construction, not existence.

**Theorem.** From any full-dimensional polytope $P_0\subset\mathbb R^d$, $d\ge1$, and any full-rank lattice $\Lambda$, one can construct a polytope $P\supseteq P_0$ of the same lattice diameter such that every convex body strictly containing $P$ has larger lattice diameter. The algorithm is finite, uses only field operations, comparisons and finite enumeration, and returns a rational polytope for rational input. There is no symmetry assumption. We make no efficiency claim.

The idea is to keep a polytope **of slabs** for each forbidden difference. Its dimension can only decrease. A segment that gets blocked before its destination forces a strict dimension drop, provided its origin avoids finitely many affine subspaces.

## 1. Finitely many forbidden differences

Work in lattice coordinates so $\Lambda=\mathbb Z^d$, translating $P_0$ so that $r[-1,1]^d\subset P_0$ for some $r>0$. This is elementary from vertex or facet data: take the center to be the barycenter of an affinely independent $(d+1)$-tuple of vertices, then choose $r$ sufficiently small using their simplex inequalities. Undo the coordinate changes at the end.

For a convex body $K$ write
$$
 D(K)=\max\{t\ge0:tz\in K-K,\ 0\ne z\in\mathbb Z^d\}.
$$
This is its lattice diameter: using only primitive $z$ gives the same answer. The maximum exists by boundedness and interior. Compute $D=D(P_0)$ by noting $D\ge2r$, enumerating the nonzero integer vectors in $(P_0-P_0)/(2r)$, and maximizing $t$ along their rays by linear inequalities. For $K\supseteq P_0$,
$$
 D(K)=D \iff Dz\notin\operatorname{int}(K-K)\quad(0\ne z\in\mathbb Z^d). \tag{1}
$$
Indeed, the origin is interior to $K-K$, so an interior point on a nonzero ray is exactly one strictly short of its radial endpoint. In particular **touching is allowed**.

Call such a $K$ feasible. By Minkowski's first theorem applied to $(K-K)/D$, and Brunn–Minkowski, $\operatorname{vol}(K)\le D^d$. For $x\in K$, the pyramid with apex $x$ and base $r[-1,1]^d\cap\{x_i=0\}$ has volume $|x_i|(2r)^{d-1}/d$. Thus every feasible $K$ lies strictly inside
$$
 B=[-R,R]^d,\qquad R=2dD^d/(2r)^{d-1}.
$$
Henceforth search only within $B$, and test only
$$
 F=\{0\ne z\in\mathbb Z^d:Dz\in B-B\}.
$$
The enumerations above can use integer bounding boxes, obtained, for example, by increasing an integer until a known real bound is exceeded.

## 2. Slab parameter polytopes

For the current feasible polytope $P\supseteq P_0$, keep for each $z\in F$ the polytope
$$
 C_z(P)=\{(u,b): u\cdot Dz=1,\quad 0\le u\cdot p-b\le1\quad(p\in P)\}.
$$
The constraints need only be imposed on vertices. The set is bounded, since $2r\|u\|_1\le1$ and $-1\le b\le0$. It is nonempty precisely when $Dz\notin\operatorname{int}(P-P)$: separate $Dz$ weakly from $P-P$, normalize the separating vector to have value $1$ at $Dz$ (strictly positive before normalization since $0$ is interior), and take $b=\min_{p\in P}u\cdot p$. Conversely such a slab gives the separating inequality. This equivalence works also for an arbitrary convex body in place of $P$.

For $x\in B$, adjoining $x$ means replacing $P$ by $\operatorname{conv}(P\cup\{x\})$. This intersects each $C_z(P)$ with $0\le u\cdot x-b\le1$. Thus adjoining $x$ is feasible exactly when, for every $z\in F$, the interval
$$
 I_z(x)=\{u\cdot x-b:(u,b)\in C_z(P)\}
$$
meets $[0,1]$. Its endpoints are computed from the vertices of $C_z(P)$; it matters that the whole interval is available, not only the vertex values.

Let
$$
 H(P)=B\cap\bigcap_{\substack{z\in F\\C_z(P)=\{(u_z,b_z)\}}}
 \{x:0\le u_z\cdot x-b_z\le1\}.
$$
Every feasible convex body containing $P$ is contained in $H(P)$: each of the singleton parameter sets must stay nonempty, and parameter sets only shrink under inclusion. In particular $P=H(P)$ is a certificate of completion, against all convex bodies.

## 3. The extension step

Start with $P=P_0$. If all vertices of $H(P)$ lie in $P$, stop. Otherwise choose a vertex $v$ of $H(P)$ outside $P$.

* If $v$ passes the interval tests, adjoin $v$ and repeat.
* If $v$ fails at least one test, choose $c\in\operatorname{int}P$ as specified below. Follow $x(t)=(1-t)c+tv$ from $t=0$ to the last feasible $t=t_*$, adjoin $x(t_*)$, and repeat.

Here are the exact choice and calculation in the second case. For each positive-dimensional $C_z(P)$ select two distinct vertices $(u,b)$ and $(u',b')$. For $e=0,1$ consider the locus
$$
 A_{z,e}=\{x:u\cdot x-b=u'\cdot x-b'=e\}.
$$
It is empty or of codimension two: if $u=u'$ the intercepts differ, and otherwise $u,u'$ are independent by their common normalization on $Dz$. For every nonempty such locus avoid $\operatorname{aff}(A_{z,e}\cup\{v\})$ when choosing $c$. These are finitely many proper affine subspaces. This is effective even without any genericity oracle: if there are $m$ such subspaces try
$$
 c=(r/2)(s,s^2,\ldots,s^d)
$$
at $dm+1$ distinct rational $s\in(0,1)$. Each proper affine subspace lies in a hyperplane, whose nonzero defining polynomial along this curve has at most $d$ roots. In particular no $x(t)$ with $t<1$ lies in a forbidden locus.

Every parameter has $0<u\cdot c-b<1$, since $c$ is interior and $u\ne0$. For a $z$ passing at $v$, one parameter works along the whole segment. For a $z$ failing at $v$, either all parameters give values $>1$ there or all give values $<0$. Such $C_z(P)$ cannot be a singleton, by $v\in H(P)$. In the first case, each vertex parameter reaches $1$ at a unique $t\in(0,1)$, found by linear interpolation. Let $t_z$ be the largest of these times. Up to and including $t_z$ a vertex parameter works, and afterwards all vertex values, hence all values, exceed $1$. In the second case use the largest time of reaching $0$ instead. Thus $t_*=\min t_z$ over the failing tests is the exact last feasible time, and $0<t_*<1$.

For any $z$ attaining the minimum, **all** parameter values at $x(t_*)$ are $\ge1$ in the first case, or $\le0$ in the second. Adjoining this point restricts $C_z(P)$ to the nonempty face of equality. That face is proper: otherwise the two selected parameters would take the same endpoint value there, excluded by the choice of $c$. Consequently the dimension of at least one parameter polytope drops strictly. In particular $x(t_*)$ was not already in $P$.

## 4. Termination and arithmetic

The nonnegative integer $\sum_{z\in F}\dim C_z(P)$ starts at most $d|F|$ and never increases. Between strict drops all singleton sets stay fixed and no new one appears. Therefore $H(P)$ is fixed throughout such a run and every step without a strict drop adds a previously absent vertex of this single polytope. There are at most $\binom{2d+2|F|}{d}$ such vertices by its inequality description. This bounds the number of additions by
$$
 d|F|+(1+d|F|)\binom{2d+2|F|}{d}.
$$
The procedure ends at $P=H(P)$, proving the theorem. All operations used here, including vertex enumeration of lower-dimensional polytopes by active equations and the finite affine-subspace avoidance step, preserve the input ordered field. In particular this gives an exact rational construction for rational vertices and rational lattice basis, not merely an existence proof by compactness or a search over arbitrary real coefficients.


See the [examples companion](SYMMETRIC.md) for a separate construction of symmetric bodies that are both lattice reduced and lattice complete in dimensions three and four. This does not settle Question 5.3 in every dimension.
