# The random simplex problem near a simplex: an explicit neighbourhood for the tetrahedron, the symmetric case, and polytopes with at most six vertices

AI-generated research draft. It has not been peer reviewed.

## 0. Question, verdict, scope

**Source question.** For a convex body $K\subset\mathbb R^d$ let $S(K)=\mathbb E\,|\mathrm{conv}(X_0,\dots,X_d)|/|K|$ with
$X_i$ independent and uniform in $K$. The simplex conjecture ([Campi–Colesanti–Gronchi 1999](https://rendiconti.dmi.units.it/volumi/31/06.pdf)) says that $S$ is maximal exactly for simplices. It is known for $d=2$
(Blaschke) and open for $d\ge3$; see also Rademacher, [arXiv:1008.3944](https://arxiv.org/abs/1008.3944), and
Ambrus–Böröczky, [arXiv:1005.5024](https://arxiv.org/abs/1005.5024). For $d=3$ the simplex value is $13/720-\pi^2/15015$ (Buchta–Reitzner, J. reine angew. Math. 536 (2001)).

**Verdict: PARTIAL.** The conjecture is *not* proved here. No counterexample was found. Proved are:
Theorem A′, an explicit neighbourhood of the tetrahedron in which it is the strict maximiser of $S$; Theorem B, strict local maximality of the cube among
origin-symmetric bodies for all moments; and Theorem C, a reduction for polytopes with at most six vertices.

**Relation to earlier work.**
 - Theorem A is *not new*: the repository already contains it with the sharp first-order constant (`research/sylvester-sharp-local/PROOF.md`), but without an explicit neighbourhood. It is proved again here, by a similar argument, because the steps are needed with explicit constants for Theorem A′. Lemma 3 below is the sharp inequality (3) of that file with a different proof.
 - For $n=d+1,p=2$ the functional is the isotropic constant. C. Kipp ([arXiv:2411.08722v2](https://arxiv.org/abs/2411.08722), Section 7) stated that it "seems to be unknown whether simplices are actually local maximizers". Theorem A answers this, but so do `research/opus-research/slicing3d/PROOF.md` and, globally, a preprint of 5 October 2026 claiming that simplices maximise the isotropic constant (cited in `research/opus-research/sylvester/PROOF.md`; not checked here). The case $p=2$, $n=d+1$ of Theorem B is also in `slicing3d`.

 - Known classes in $\mathbb R^3$: `research/opus-research/sylvester-uncond/PROOF.md` (internally refereed, no preprint used) proves $S(K)<S(\Delta)$ for every body whose affine symmetry group does not embed in that of a tetrahedron, in particular for all origin-symmetric bodies and all bodies with a rotation of order at least 4. Theorem A′ is complementary: it needs no symmetry but only covers bodies close to a tetrahedron. For $d=3,n=4,p=1$ Theorem B is a different statement from that result: it compares symmetric bodies near the cube with the cube, not with the tetrahedron. In Theorem C that result removes the affine images of the right prism over a regular triangle (rotation of order 3 with an end swap) and every six-vertex polytope with one of the symmetries listed there; polytopes with little symmetry in the two remaining types stay open. None of the results is used below.

**Notation.** $|\cdot|$ is volume. For $n\ge d+1$, $p\ge1$,
$$Q(K)=Q_{n,p}(K)=\frac{\mathbb E\,|\mathrm{conv}(X_1,\dots,X_n)|^p}{|K|^p},\qquad X_i\ \text{iid uniform in }K .$$
$Q$ is invariant under invertible affine maps. For $n=d+1,p=1$ it is $S$.

**Theorem A.** Let $d\ge2$, $n\ge d+1$, $p\ge1$, and let $\Delta$ be a $d$-simplex. There are $\varepsilon_0,c>0$
depending on $d,n,p$ only such that the following holds. If a convex body $K$ satisfies $S_0\subset K\subset x+(1+\varepsilon_0)S_0$ for some simplex $S_0$ and
$x\in\mathbb R^d$, then
$$Q(K)\ \le\ Q(\Delta)-c\,\frac{|T\setminus K|}{|T|},$$
where $T\supset K$ is a simplex of least volume containing $K$. So $Q(K)<Q(\Delta)$ unless $K$ is a simplex.

**Theorem A′ ($d=3,n=4,p=1$, explicit).** Let $T$ be a tetrahedron with centroid $0$, and $T/(1+\varepsilon)\subset K\subset T$ with $K$ convex
containing the centroids of the four facets of $T$. If $\varepsilon\le 1/400$ then
$$S(K)\le \frac{13}{720}-\frac{\pi^2}{15015}-\frac{1}{800}\,\frac{|T\setminus K|}{|T|}.$$
The conclusion holds, with $T$ a least-volume tetrahedron containing $K$, for every convex $K$ with $S_0\subset K\subset x+(1+5\cdot10^{-5})S_0$ for some tetrahedron $S_0$ and some $x$.

**Theorem B.** Let $d,n,p$ be as in Theorem A. There are $\varepsilon_0,c>0$ such that every convex body $K=-K$ with
$P_0\subset K\subset(1+\varepsilon_0)P_0$ for a parallelotope $P_0=-P_0$ satisfies
$Q(K)\le Q([-1,1]^d)-c\,|P\setminus K|/|P|$, where $P$ is a least-volume parallelotope with $-P=P\supset K$.

**Theorem C.** Among convex polytopes in $\mathbb R^3$ with at most six vertices, $S$ attains its maximum. A maximiser is a tetrahedron, or a polytope combinatorially equivalent to a triangular prism, or a polytope
combinatorially equivalent to an octahedron in which none of the three equatorial 4-cycles lies in a plane. Among polytopes with at most five vertices only tetrahedra are maximisers.

**Not claimed.** The two non-tetrahedral cases of Theorem C are *not* excluded (numerically they give smaller values, see STATUS.md). Nothing is said about general bodies far from a simplex. The constants are
far from optimal. The five-vertex statement is probably known (it follows from the movements of Campi–Colesanti–Gronchi). Priority has not been checked by a specialist. No independent referee has read this file.

**Idea.** Put $K$ inside its least circumscribed simplex $T$. The first variation of $Q$ is a sum over facets $F$ of $T$ of
$-\int_F\varphi\,a$, with $a\ge0$ the depth removed, a *convex* function on $F$ vanishing at the centroid, and $\varphi$ a convex symmetric function on
$F$. Affine invariance forces $\int_F\varphi=0$. On a simplex, symmetric convex functions are positively correlated, so
$\int_F\varphi a>0$. This is a first-order gain that dominates all higher-order terms.

## 1. A correlation inequality on the simplex

Let $\Sigma=\{y\in\mathbb R^m:y_i\ge0,\sum y_i=1\}$ with uniform probability $\mu$, $m\ge2$. Call $f:\Sigma\to\mathbb R$ symmetric if it is invariant under permutations of the coordinates.

**Lemma 1.** If $f,h$ are bounded, convex and symmetric on $\Sigma$, then $\mathrm{Cov}_\mu(f,h)\ge0$.

*Proof.* For $i<j$ let $E_{ij}f(y)=\int_0^1f(y^{(u)})\,du$, where $y^{(u)}$ has $i$-th coordinate $u(y_i+y_j)$, $j$-th coordinate $(1-u)(y_i+y_j)$, and the other coordinates of $y$. This is the conditional expectation under $\mu$ given the coordinates other than $y_i,y_j$, so it is an orthogonal projection of $L^2(\mu)$.
Let $R$ be the average of the operators $E_{ij}$, $i<j$. It is self-adjoint and $0\le R\le I$.

(a) *If $f$ is convex and symmetric, so is $Rf$.* $y\mapsto y^{(u)}$ is linear, so each $E_{ij}f$ is convex; a permutation of the coordinates permutes the operators $E_{ij}$, so the average is symmetric.

(b) *If $f,h$ are convex and symmetric, then $\langle(I-R)f,h\rangle\ge0$.* It suffices that $\langle(I-E_{ij})f,h\rangle\ge0$. This is the mean of the conditional covariance of $f$ and $h$ given the other coordinates. On each segment $u\mapsto y^{(u)}$ both functions are convex and invariant under $u\mapsto1-u$, so both are nondecreasing functions of $|u-\frac12|$, and their covariance is $\ge0$ by Chebyshev's inequality.

(c) *$R^nf\to\int f\,d\mu$ in $L^2$.* By the spectral theorem $R^nf$ converges to the projection of $f$ on $\ker(I-R)$. If $Rq=q$, then $E_{ij}q=q$ for all $i<j$, as $E_{ij}\leq I$. So the distributional derivatives $(\partial_i-\partial_j)q$ vanish in the relative interior of $\Sigma$ and $q$ is constant.

By (a) and (b), $\langle f,h\rangle-\langle R^nf,h\rangle=\sum_{l<n}\langle(I-R)R^lf,h\rangle\ge0$. Let $n\to\infty$ and use (c). $\square$

**Lemma 2 (cube version).** Let $\mu$ be uniform on $[-1,1]^{k}$ and let $f,h$ be bounded, invariant under all sign changes of
coordinates, and nondecreasing in each $|y_i|$. Then $\mathrm{Cov}_\mu(f,h)\ge0$. This is the Chebyshev–Harris inequality for the independent variables $|y_i|$. It applies to
convex functions invariant under sign changes, since such a function is convex and even in each variable.

## 2. A quantitative version

Let $F$ be a regular simplex of dimension $k=d-1\ge1$, or a cube of dimension $k\geq 1$, with centre $c_F$ and uniform probability $\mu$. Let $G$ be the group generated by
the coordinate permutations (simplex) or sign changes (cube). For $0\le\lambda\le1$ put $\lambda F=c_F+\lambda(F-c_F)$.

**Lemma 3.** Let $\varphi:F\to\mathbb R$ be continuous, convex, $G$-invariant, with $c_F$ its unique minimiser, and $\int\varphi\,d\mu=0$. Let $N(y)=\min\{\lambda\ge0:y\in\lambda F\}$. Then
$$\int\varphi\,a\,d\mu\ \ge\ \kappa\int a\,d\mu,\qquad \kappa:=\frac{\int N\varphi\,d\mu}{\int N\,d\mu}>0,$$
for every continuous convex $a:F\to[0,\infty)$ with $a(c_F)=0$.

*Proof.* Replacing $a$ by its average over $G$ changes neither integral, since $\varphi$ and $\mu$ are $G$-invariant, and keeps convexity, $a\ge0$ and
$a(c_F)=0$. So let $a$ be $G$-invariant. Write $y=c_F+r(\xi-c_F)$ with $r=N(y)$, $\xi\in\partial F$. Under $\mu$, $r$ and $\xi$ are independent, $r$ has density $kr^{k-1}$ on $[0,1]$, and $\xi$ is uniform on a uniformly chosen facet $E$ of $F$.
Put $J(r)=\mathbb E[\varphi\mid N=r]$ and $H(r)=\mathbb E[a\mid N=r]$.

*Fixed $r$.* The functions $\xi\mapsto\varphi(c_F+r(\xi-c_F))$ and $\xi\mapsto a(c_F+r(\xi-c_F))$ restricted to a facet $E$ are convex and invariant under the group $G$ of $E$ (each element of it is induced by an element of the group of $F$ that preserves $E$), and their distributions, also jointly, are the same on all $E$. $E$ is a simplex or a cube of dimension $k-1$. By Lemma 1 or 2 (trivially if $k=1$)
$\mathbb E[\varphi a\mid N=r]\ge J(r)H(r)$. So $\int\varphi a\,d\mu\ge\mathbb E[J(N)H(N)]$.

*Varying $r$.* By convexity, $\varphi$ is nondecreasing along rays from its minimiser $c_F$, so $J$ is nondecreasing; it is strictly increasing because the minimiser is unique. As $a(c_F)=0$, $a$ is convex along rays with value $0$ at $c_F$, so $H(r)/r$ is nondecreasing. Chebyshev's inequality for the probability law with density $N/\mathbb EN$ with respect to $\mu$ gives
$$\frac{\mathbb E[JH]}{\mathbb EN}=\frac{\mathbb E[N\,J\,H/N]}{\mathbb EN}\ge\frac{\mathbb E[NJ]}{\mathbb EN}\cdot\frac{\mathbb E[H]}{\mathbb EN}=\frac{\kappa}{\mathbb EN}\int a\,d\mu .$$
Finally $\mathbb E[N\varphi]=\mathrm{Cov}(N,J(N))>0$, as $\mathbb E\varphi=0$ and $J$ is strictly increasing. $\square$

## 3. The first variation at the simplex and at the cube

Let $P$ be a $d$-simplex or an origin-symmetric parallelotope, $|P|=1$, centroid $0$. By affine invariance we may take $P$ regular (a regular simplex or a cube). Put
$$M=Q(P),\qquad g(x)=\mathbb E\,|\mathrm{conv}(x,X_2,\dots,X_n)|^p\ (x\in\mathbb R^d,\ X_i \text{ uniform in }P),\qquad \varphi=n\,g-(n+p)M .$$

**Lemma 4.** (a) $g$ is finite, convex and hence locally Lipschitz on $\mathbb R^d$. On each facet $F$ of $P$ it is strictly convex. (b) $\varphi|_F$ is invariant under $G$ and $c_F$ is its unique minimiser. (c) $\int_F\varphi=0$.

*Proof.* (a) For a compact convex set $C$ with $\dim C\ge d-1$ let $h_C$ be its support function and $S_C$ its surface area measure (for $\dim C=d-1$, $S_C$ is the $(d-1)$-volume of
$C$ times $\delta_u+\delta_{-u}$, $u\perp C$). Then
$$V_C(x):=|\mathrm{conv}(C\cup\{x\})|=|C|+\tfrac1d\int(x\cdot u-h_C(u))_+\,dS_C(u)$$
for polytopes $C$: the added set is the union of the pyramids with apex $x$ over the facets of $C$ visible from $x$. So $V_C$ is convex, and so is $V_C^p$ for $p\ge1$. Here $C=\mathrm{conv}(X_2,\dots,X_n)$, which has dimension at least $d-1$ almost surely.
Taking expectations, $g$ is convex; it is clearly finite.
Let $y\ne y'$ in $F$ and $m=(y+y')/2$. We need a set of $(X_2,\dots,X_n)$ of positive measure with $V_C(m)^p<\frac12(V_C(y)^p+V_C(y')^p)$; as $t\mapsto t^p$ is increasing and convex it suffices that $V_C(m)<\frac12(V_C(y)+V_C(y'))$.
That holds if $C$ has a facet whose hyperplane $H$ strictly separates $y$ from $y'$, because then $x\mapsto (x\cdot u-h_C(u))_+$ (or, when $n=d+1$, $x\mapsto|x\cdot u-h_C(u)|$) has a kink strictly inside the segment $[y,y']$.
Choose a hyperplane $H$ through $m$ that strictly separates $y$ from $y'$ and meets $\mathrm{int}P$ (a hyperplane through $m$ and an interior point of $P$ not on the line $yy'$, chosen transversal to $yy'$; $d\ge2$). Choose affinely independent
$x_2,\dots,x_{d+1}\in H\cap\mathrm{int}P$ and $x_{d+2},\dots,x_n\in\mathrm{int}P$ strictly on one side of $H$. Then $\mathrm{conv}(x_2..x_{d+1})$ is a facet of $C$ with the required property, and this persists for all nearby points.

(b) Every permutation of the vertices of $F$ extends to an affine symmetry of $P$ which fixes the opposite vertex (simplex), and every sign change of $F$ extends to one of $P$ (cube). These preserve volume, so $g|_F$ is $G$-invariant.
The set of minimisers of the strictly convex $\varphi|_F$ is a single point, fixed by $G$; the only point fixed by $G$ is $c_F$.

(c) Translate one facet hyperplane $F$ outwards by $t$ (small, either sign); for a parallelotope move $F$ and $-F$ outwards by $t$ simultaneously. The new body $P_t$ is again a simplex, or an origin-symmetric parallelotope, so $Q(P_t)=M$.
Let $I(K)=\int_{K^n}|\mathrm{conv}(x_1,\dots,x_n)|^pdx$, so that $Q=I/|K|^{n+p}$. As $t\to0$, with $\sigma$ the $(d-1)$-dimensional measure and $r=1$ for the simplex, $r=2$ for the parallelotope,
$|P_t|=1+rt\,\sigma(F)+o(t)$ and, by symmetry of the integrand and continuity of $g$ (and $g(-x)=g(x)$ in the second case), $I(P_t)=M+rnt\int_Fg\,d\sigma+o(t)$. So
$0=\frac{d}{dt}Q(P_t)|_{0}=r\int_F(ng-(n+p)M)\,d\sigma$. $\square$

By Lemma 4, Lemma 3 applies to $\varphi|_F$. By symmetry the constant $\kappa=\kappa(d,n,p)>0$ is the same for all facets.

## 4. The basic estimate

**Proposition 5.** Let $P$ be as in Section 3 and let $K$ be a convex body, with $K=-K$ in the parallelotope case, such that $P/(1+\varepsilon)\subset K\subset P$, $\varepsilon\le1$, and $c_F\in K$ for every facet $F$ of $P$. There is $C=C(d,n,p)$ such that
$$Q(K)\le M-(\kappa-C\varepsilon)\,|P\setminus K| \quad\text{whenever } C\varepsilon\le\kappa .$$

*Proof.* Let $\|x\|_K=\min\{r\ge0:x\in rK\}$, which is convex, and $a_F=\|\cdot\|_K-1$ on $F$. As $K\subset P$, $\|\cdot\|_K\ge1$ on $\partial P$. So $a_F$ is convex, $0\le a_F\le\varepsilon$, and $a_F(c_F)=0$. (In the parallelotope case only $K\subset P$ and these facts are used; no symmetry of $a_F$ is needed in Lemma 3.)
Let $A=P\setminus K$, $\delta=|A|$. The cone $\mathrm{conv}(0,F)$ has volume $w=1/(d+1)$ (simplex) or $1/(2d)$ (parallelotope), and
$A\cap\mathrm{conv}(0,F)=\{ry:y\in F,\ (1+a_F(y))^{-1}<r\le1\}$. For $\mu_F$ uniform on $F$,
$$\int_A u(x)\,dx=dw\sum_F\int_F\int_{1/(1+a_F(y))}^1u(ry)\,r^{d-1}\,dr\,d\mu_F(y). \tag{2}$$
Put $\Lambda=dw\sum_F\int_Fa_F\,d\mu_F$. As $1-1/(1+a)\le a$, (2) with $u=1$ gives $\delta\le\Lambda$. Also $\Lambda\le d\varepsilon$.

*First-order term.* For $0\le a\le\varepsilon$ the inner weight satisfies $a-C_1a^2\le\int_{1/(1+a)}^1r^{d-1}dr\le a$, and $|\varphi(ry)-\varphi(y)|\le C_2(1-r)$ because $\varphi$ is Lipschitz on $P$. Hence, with Lemma 3,
$$\int_A\varphi\,dx\ \ge\ dw\sum_F\Big(\int_F\varphi a_F\,d\mu_F-C_3\int_Fa_F^2\,d\mu_F\Big)\ \ge\ (\kappa-C_3\varepsilon)\Lambda. \tag{3}$$

*Remainder.* Put $\Psi(x)=|\mathrm{conv}(x_1..x_n)|^p\in[0,1]$ on $P^n$. By the second Bonferroni inequality, $1_{K^n}(x)=1-1_{\cup\{x_i\in A\}}\le1-\sum_i1_A(x_i)+\sum_{i<j}1_A(x_i)1_A(x_j)$ on $P^n$, so
$$I(K)\le M-n\int_Ag\,dx+\tbinom n2\delta^2,\qquad (1-\delta)^{n+p}\ge1-(n+p)\delta. \tag{4}$$
Therefore
$$I(K)-M|K|^{n+p}\le-\int_A\big(ng-(n+p)M\big)dx+\tbinom n2\delta^2\le-(\kappa-C_3\varepsilon)\Lambda+\tbinom n2d\varepsilon\,\Lambda. \tag{5}$$
With $C=C_3+d\binom n2$ the right side is $-(\kappa-C\varepsilon)\Lambda\le-(\kappa-C\varepsilon)\delta$. Divide by $|K|^{n+p}\le1$. $\square$

## 5. Reaching the normalised position; proof of Theorems A and B

**Lemma 6.** Let $K$ be a convex body and $T$ a simplex of least volume containing $K$. Then $K$ contains the centroid of every facet of $T$. The same holds for a least-volume origin-symmetric parallelotope containing $K=-K$. (Such minimisers exist by compactness. The simplex case is classical, see V. Klee, *Facet centroids and volume minimization*, 1986.)

*Proof.* Let $F$ be a facet, $H=\mathrm{aff}F$, $E=K\cap F$, and suppose $c_F\notin E$. There is an affine function $\ell$ on $\mathbb R^d$ with $\ell>0$ on $E$ and $\ell(c_F)<0$ (if $E=\emptyset$ take $\ell=-1$).
Let $\lambda\ge0$ be the affine inequality of $F$ in $T$, and replace it by $\lambda+t\ell\ge0$, $t>0$ small. The new body $T_t$ is a simplex. It contains $K$: near $E$ we have $\ell>0$, and on the rest of the compact set $K$, $\lambda$ is bounded below by a positive number.
Its volume satisfies $\frac{d}{dt}|T_t|_{t=0}=c\int_F\ell\,d\sigma=c\,\sigma(F)\ell(c_F)<0$ with $c>0$, a contradiction. For a parallelotope change the constraints of $F$ and $-F$ symmetrically, by $\lambda(x)+t\ell(x)\ge0$ and $\lambda(-x)+t\ell(-x)\ge0$. The new body is an origin-symmetric parallelotope containing $K=-K$, and both facets contribute the same negative derivative. $\square$

**Lemma 7.** For every $\eta>0$ there is $\varepsilon'>0$ such that, if $S_0\subset K\subset x+(1+\varepsilon')S_0$ for a simplex $S_0$ and $T$ is a least-volume simplex containing $K$ with centroid at $0$, then $T/(1+\eta)\subset K\subset T$. The same holds in the parallelotope case.

*Proof.* Let $D=(1+\varepsilon')^{d}$. Then $|T|\le D|S_0|$ and $S_0\subset T$.
*Simplex.* Let the rows $r_j$ of the matrix $B$ be the barycentric coordinates of the vertices of $S_0$ with respect to $T$. $B$ has nonnegative entries, row sums $1$, and $|\det B|=|S_0|/|T|\ge D^{-1}$. By Hadamard's inequality, $|\det B|\le\prod_j\|r_j\|_2\le\prod_j m_j^{1/2}$ with $m_j$ the largest entry of $r_j$. So all $m_j\ge1-\theta$, $\theta:=1-(1+\varepsilon')^{-2d}\le2d\varepsilon'$. Let $\theta\le1/4$. Two rows $r_j,r_{j'}$ cannot have their largest entry in the same column: otherwise
$|\det B|\le\|r_j-r_{j'}\|_2\le\|r_j-r_{j'}\|_1\le3\theta$, while $|\det B|\ge\sqrt{1-\theta}>3\theta$. So after renumbering $B_{ii}\ge1-\theta$. Then $B=I-E$ with $\|wE\|_1\le2\theta\|w\|_1$ for row vectors $w$, and $wB^{-1}=\sum_kwE^k$. Put $\tau=2\theta/(1-2\theta)$ and let $z=(1/(d+1),\dots,1/(d+1))$.
All entries of $e_iB^{-1}$ are $\ge-\tau$ and all entries of $zB^{-1}$ are $\ge\frac1{d+1}-\tau$. If $(d+1)\tau<1$ and
$$\eta\ge\frac{(d+1)\tau}{1-(d+1)\tau}, \tag{6}$$
then $(e_i+\eta z)B^{-1}\ge0$ for all $i$. This says that the vertices of $T/(1+\eta)$ lie in $S_0$, so $T/(1+\eta)\subset S_0\subset K$.
*Parallelotope.* Take $P=[-1,1]^d$ and write $P_0=BP$. $BP\subset P$ means that each row of $B$ has $\ell_1$-norm at most $1$, so $|\det B|\le\prod\|r_j\|_2\le1$, with equality only if each $r_j$ is $\pm$ a unit vector and they are orthogonal, i.e. $BP=P$. These matrices form a compact set, so $|\det B|\ge D^{-1}$ with $\varepsilon'\to0$ forces $BP$ to tend to $P$, uniformly. $\square$

*Proof of Theorems A and B.* Normalise $|T|=1$ (or $|P|=1$) by an affine map. Take $\eta=\min(1,\kappa/(2C))$ and $\varepsilon_0=\varepsilon'(\eta)$ from Lemma 7. By Lemmas 6 and 7 Proposition 5 applies with $\varepsilon=\eta$ and gives the bound with $c=\kappa/2$. If equality $Q(K)=Q(\Delta)$ holds then $|T\setminus K|=0$, so $K=T$. $\square$

## 6. Explicit constants for the random tetrahedron

Let $d=3,n=4,p=1$, $|T|=1$, $M=13/720-\pi^2/15015$, $\varphi=4g-5M$.

**(i) $\kappa>43/10000$.** For $y\in F$ with barycentric coordinates $(p_1,p_2,p_3,0)$, write $X=y+s(u-y)$ with $u$ on one of the three other facets $F_i$ (opposite to vertex $i$). Then $u\in F_i$ with probability $p_i$, uniformly, and $s$ is independent of $u$ with density $3s^2$. So
$$g(y)=\tfrac{27}{64}\sum_{i,j,k}p_ip_jp_k\,\mathbb E\,|\det[y;u_i;u'_j;u''_k]|,$$
with barycentric rows and independent uniform points on the indicated facets. The integrand is convex in each $u$. Cut every $F_i$ into $24^2$ congruent triangles. Replacing the uniform law of a cell by its centroid lowers the expectation (Jensen); replacing it by the uniform law on its three vertices raises it. `gbounds.cpp` computes both sums in integer arithmetic.
Next, $\mathbb EN=2/3$. By symmetry $\mathbb E[N\varphi]$ may be computed on the triangle with vertices $c_F$, $e$ (midpoint of an edge of $F$) and $v$ (an end of that edge), where $N=1-3\min p_i$ is affine with values $0,1,1$ at the vertices. Cut it into $36$ congruent triangles $Z$. By Jensen's inequality for the measure $N\,d\mu$ on $Z$ and the convex function $\varphi$, $\int_ZN\varphi\,d\mu\ge\varphi(z)\int_ZN\,d\mu$, with $z$ the $N$-weighted centroid of $Z$, a rational point.
`kappa.py` inserts the lower bounds for $g(z)$ and finds, in rational arithmetic, $\kappa\ge0.004312$. (Values, for orientation: $\varphi(c_F)\in[-0.02398,-0.02370]$, $\varphi(e)\in[0.00535,0.00582]$, $\varphi(v)=\frac{27}{192}-5M=0.0536..$.)

**(ii) $C\le 6/5$ in Proposition 5 for $\varepsilon\le1/400$.** The estimates (3)–(5) are made explicit as follows.
 - Weight: $\int_{1/(1+a)}^1r^2dr=\frac13(1-(1+a)^{-3})\in[a-2a^2,a]$. So $\varphi(y)\int r^2dr\ge\varphi(y)a-2\varphi_{\max}a^2$, and $\varphi_{\max}=\varphi(v)$ by convexity. Here $g(v)=(3/4)^3\cdot\frac1{12}=\frac{27}{768}$, since the points project from $v$ to uniform points of the opposite facet and a random triangle in a triangle has mean relative area $1/12$.
 - Radial slope: write $g(x)=\mathbb E|L(x)|$ with $L$ the affine function $x\mapsto\det[x;X_2;X_3;X_4]$. The one-sided radial derivatives of $g$ at $y$ are at most $\mathbb E|L(y)-L(0)|\le g(y)+g(0)\le\frac9{256}+M$ (Jensen gives $g(0)\le M$). By convexity along the ray, $\varphi(ry)\ge\varphi(y)-(1-r)D_0$ with $D_0=4(\frac9{256}+M)$; and $\int_{1/(1+a)}^1(1-r)r^2dr\le a^2/2$. So $C_3=2\varphi_{\max}+D_0/2$.
 - Second-order terms: $\mathbb E|\mathrm{conv}(x,x',X,X')|$ is convex in $x$ and in $x'$, so on $T^2$ it is at most its value at two distinct vertices, which is $\mathbb E|X_3X'_4-X_4X'_3|=\frac12\cdot\frac12\cdot\frac13=\frac1{12}$ (barycentric coordinates; $X_3+X_4$ has mean $\frac12$ and is independent of $X_3/(X_3+X_4)$, which is uniform). So $\binom42\delta^2$ in (4) may be replaced by $\frac12\delta^2$. Also $(1-\delta)^5\ge1-5\delta+10\delta^2-10\delta^3$. As $\delta\le\Lambda\le3\varepsilon\le3/400$, the second-order contribution to (5) is at most $\big(\frac12-10M(1-\frac3{400})\big)\delta^2\le3\varepsilon\big(\frac12-10M(1-\frac3{400})\big)\Lambda$.

Altogether $C=2\varphi_{\max}+D_0/2+3\big(\frac12-10M(1-\frac3{400})\big)<\frac65$ (the numerical value is about $1.194$; `kappa.py` checks it in rational arithmetic).

**(iii) Theorem A′.** For $\varepsilon\le1/400$, $\kappa-C\varepsilon\ge0.0043-0.0030=0.0013>1/800$, and Proposition 5 gives the first claim. For the second, let $\varepsilon'=5\cdot10^{-5}$. Then $\theta\le3\cdot10^{-4}$, $\tau\le6.004\cdot10^{-4}$, and (6) holds with $\eta=2.41\cdot10^{-3}<1/400$. Lemma 6 puts the facet centroids in $K$. $\square$

## 7. Polytopes with at most six vertices: proof of Theorem C

**Lemma 8.** Let $K$ be a convex polytope in $\mathbb R^3$ and $H$ a plane meeting $\mathrm{int}K$ such that every vertex of the polygon $H\cap K$ is a vertex of $K$. Suppose that the sides of $H\cap K$ which are not edges of $K$ (they are then diagonals of facets) are all parallel to one direction. Then there are polytopes $K_1,K_{-1}$ with the same number of vertices as $K$ and $S(K)<\max(S(K_1),S(K_{-1}))$.

*Proof.* Let $e\ne0$ be parallel to $H$ and to all sides that are facet diagonals ($e$ is any vector parallel to $H$ if there are none). Let $\nu$ be a normal of $H$, $H=\{\nu\cdot x=h\}$, $\beta(x)=(\nu\cdot x-h)_+$ and $A_t(x)=x+t\beta(x)e$. As $\nu\cdot e=0$, $A_t$ is a volume-preserving homeomorphism, equal to the identity on one side of $H$ and to a shear on the other. Let $K_t=A_t(K)$.

*$K_t$ is a convex polytope with vertices $A_t(w)$, $w$ a vertex of $K$, for small $|t|$.* A facet of $K$ either lies in one of the closed half-spaces of $H$ or is cut by $H$ along a facet diagonal parallel to $e$. In the first case $A_t$ is affine on it. In the second case its plane contains the direction $e$, and $A_t$ maps this plane to itself. So $A_t$ maps each facet into a plane, which depends continuously on $t$ and, for small $|t|$, has all points $A_t(w)$, with $w$ a vertex not on the facet, strictly on one side. $K_t$ is contained in the convex hull of the points $A_t(w)$: it is the union of the affine images of the two polytopes into which $H$ cuts $K$, whose vertices are vertices of $K$. So every boundary point of the compact set $K_t$ lies in a supporting plane, and $K_t$, having interior points, is convex. The points $A_t(w)$ remain vertices for small $|t|$, since a vertex is a point at which three facet planes with independent normals meet.

*Strict convexity.* Let $D(x_0,..,x_3)$ be the determinant with rows $(1,x_i)$. As $A_t$ moves points along $e$ with speed $\beta$ and preserves the uniform law, $|K|S(K_t)=\frac16\mathbb E|D_0+tD_1|$ with $X_i$ uniform in $K$, $D_0=D(X_0,..,X_3)$, and $D_1$ the determinant with rows $(1,X_i',\beta(X_i))$ up to a nonzero constant, $X'_i$ the projection along $e$. So $S(K_t)$ is convex in $t$. It is not affine on any interval $(-s,s)$: choose a plane $\Pi$ not parallel to $e$ which meets $H\cap\mathrm{int}K$ and is different from $H$. On $\Pi\cap\mathrm{int}K$ the function $\beta$ is not affine, so there are four points in $\Pi\cap\mathrm{int}K$ with $D_0=0$, $D_1\ne0$. For configurations in a small neighbourhood of these four points $D_1\ne0$ and $|D_0/D_1|<s$, so $t\mapsto|D_0+tD_1|$ has a kink in $(-s,s)$. This happens with positive probability, and in the other cases the function is convex, so its mean is not affine on $(-s,s)$. A convex function which is not affine on any interval around $0$ satisfies $f(0)<\max(f(s),f(-s))$ for each small $s>0$: otherwise $f(\pm s)\le f(0)\le\frac12(f(s)+f(-s))$ makes $f(s)=f(0)=f(-s)$ and $f$ is constant on $[-s,s]$. $\square$

*Proof of Theorem C.* $S$ is affinely invariant and continuous on convex bodies, and in John's position the polytopes with at most $m$ vertices form a compact family. So a maximiser $K$ exists for $m=5$ and $m=6$. By Lemma 8 it suffices to find $H$ for all other polytopes with five or six vertices.

(1) *$K$ is a pyramid over a polygon with at least four vertices.* Let $H$ contain the apex and a diagonal of the base. Two sides of the triangle $H\cap K$ are edges and one is a facet diagonal.

(2) *$K$ has more than four vertices and a vertex $w$ of degree three that lies in at least two triangular facets.* Let $H$ be the plane through the three neighbours $w_1,w_2,w_3$ of $w$. $K$ lies in the cone with apex $w$ spanned by the edges at $w$, so $H\cap K$ is the triangle $w_1w_2w_3$. The side $w_iw_j$ is an edge if the facet containing $w,w_i,w_j$ is a triangle, and otherwise a diagonal of this facet. So at most one side is not an edge. $H$ meets $\mathrm{int}K$: otherwise the triangle would be a facet and $K$ would be a tetrahedron.

(3) *$K$ is combinatorially an octahedron and an equatorial 4-cycle lies in a plane $H$.* $H$ meets $\mathrm{int}K$: otherwise the four vertices would lie in a common facet, but all facets are triangles. So the relative boundary of $H\cap K$ is the closed curve $H\cap\partial K$; it contains the 4-cycle and hence equals it. All four sides are edges.

*Five vertices.* $K$ is a pyramid over a quadrangle, (1), or a triangular bipyramid, (2).

*Six vertices.* There are exactly seven combinatorial types of 3-polytopes with six vertices (classical). With $ABCA'B'C'$ a triangular prism with lateral edges $AA',BB',CC'$, they are:
 - the prism;
 - the pentagonal pyramid, (1);
 - the prism with one quadrangle split by the diagonal $AB'$: $A'$ has degree three and lies in the triangles $A'B'C'$, $AA'B'$, (2);
 - the prism with two quadrangles split by $AB'$ and $AC'$: $A'$ lies in three triangles, (2);
 - the prism with two quadrangles split by $AB'$ and $A'C$: $B$ has degree three and lies in the triangles $ABC$, $ABB'$, (2);
 - the triangular bipyramid with a pyramid added on one facet: the new vertex has degree three and lies in three triangles, (2);
 - the octahedron.

The degree sequences are $3^6$; $5\,3^5$; $4^23^4$; $5\,4^23^3$; $4^43^2$; $5^24^23^2$; $4^6$. They are different, so these are all seven types. $\square$

## 8. Reproducing the computation

```
python3 kappa.py points > points.txt
g++ -O3 -march=native -o gbounds gbounds.cpp
./gbounds 24 < points.txt > g24.txt        # one to four minutes
python3 kappa.py g24.txt
```
Expected output ends with `kappa >= 0.004312 ; kappa > 43/10000: True` and `C <= 1.19...; C < 6/5: True`. The file `g24.txt` is included. Only Theorem A′ uses the computation.

`p2check.py` is a floating-point sanity test of Theorems A and B for $n=4$, $p=2$ in dimension 3 on random bodies near the simplex and near the cube.
