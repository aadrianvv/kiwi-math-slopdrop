# Simplices are strict local maximisers in the Sylvester–Blaschke problem and for the isotropic constant

AI-generated research draft. It has not been peer reviewed.

## 0. Question, verdict, scope

**Source question.** For a convex body $K\subset\mathbb R^d$ let $S(K)=\mathbb E\,|\mathrm{conv}(X_0,\dots,X_d)|/|K|$ with
$X_i$ independent and uniform in $K$. The simplex conjecture says that $S$ is maximal exactly for simplices. It is known for $d=2$
(Blaschke) and open for $d\ge3$; see Rademacher, [arXiv:1008.3944](https://arxiv.org/abs/1008.3944), and
Ambrus–Böröczky, [arXiv:1005.5024](https://arxiv.org/abs/1005.5024). For $d=3$ the simplex value is $13/720-\pi^2/15015$ (Buchta–Reitzner, J. reine angew. Math. 536 (2001)).

**Verdict: PARTIAL.** The global conjecture is *not* proved here. What is proved is that simplices are strict
*local* maximisers, in every dimension $d\ge2$, for every number $n\ge d+1$ of points and every moment $p\ge1$, with a linear
stability estimate, and with an explicit neighbourhood for $d=3$.

**A second question answered.** The case $n=d+1$, $p=2$ is the isotropic constant $L_K$. C. Kipp, *Shadow systems, decomposability and
isotropic constants* ([arXiv:2411.08722v2](https://arxiv.org/abs/2411.08722), Section 7), writes: "In dimensions $n\ge3$, no local maximizers seem to be known (in particular, it seems to be unknown whether
simplices are actually local maximizers)." Corollary 3 says that they are, and strictly.

**Notation.** $|\cdot|$ is volume. For $n\ge d+1$, $p\ge1$,
$$Q(K)=Q_{n,p}(K)=\frac{\mathbb E\,|\mathrm{conv}(X_1,\dots,X_n)|^p}{|K|^p},\qquad X_i\ \text{iid uniform in }K .$$
$Q$ is invariant under invertible affine maps. For $n=d+1,p=1$ it is $S$.

**Theorem A.** Let $d\ge2$, $n\ge d+1$, $p\ge1$, and let $\Delta$ be a $d$-simplex. There are $\varepsilon_0,c>0$
depending on $d,n,p$ only such that the following holds. If a convex body $K$ satisfies $S_0\subset K\subset x+(1+\varepsilon_0)S_0$ for some simplex $S_0$ and
$x\in\mathbb R^d$, then
$$Q(K)\ \le\ Q(\Delta)-c\,\frac{|T\setminus K|}{|T|},$$
where $T\supset K$ is a simplex of least volume containing $K$. So $Q(K)<Q(\Delta)$ unless $K$ is a simplex.

**Theorem A′ ($d=3,n=4,p=1$, explicit).** Let $T$ be a tetrahedron with centroid $0$, and $T/(1+\varepsilon)\subset K\subset T$ with $K$ convex
containing the centroids of the four facets of $T$. If $\varepsilon\le 1/2000$ then
$$S(K)\le \frac{13}{720}-\frac{\pi^2}{15015}-\frac{1}{4000}\,\frac{|T\setminus K|}{|T|}.$$
The conclusion holds, with $T$ a least-volume tetrahedron containing $K$, for every $K$ with $S_0\subset K\subset x+(1+10^{-5})S_0$ for some tetrahedron $S_0$.

**Theorem B.** Let $d,n,p$ be as in Theorem A. There are $\varepsilon_0,c>0$ such that every convex body $K=-K$ with
$P_0\subset K\subset(1+\varepsilon_0)P_0$ for a parallelotope $P_0=-P_0$ satisfies
$Q(K)\le Q([-1,1]^d)-c\,|P\setminus K|/|P|$, where $P$ is a least-volume parallelotope with $-P=P\supset K$.

**Corollary 3.** For $d\ge2$, simplices are strict (modulo affine maps) local maximisers of the isotropic constant among convex bodies in
$\mathbb R^d$, and parallelotopes are strict local maximisers among origin-symmetric convex bodies.
*Proof.* With $n=d+1$, $p=2$: $\mathbb E|\mathrm{conv}(X_0..X_d)|^2=\frac{d+1}{d!}\det\mathrm{Cov}(K)$ and $L_K^{2d}=\det \mathrm{Cov}(K)/|K|^2$, so $L_K^{2d}=\frac{d!}{d+1}Q_{d+1,2}(K)$. $\square$

**Not claimed.** Nothing is said about bodies far from a simplex, so no case of the global conjecture for $d\ge3$ follows. The constants are
far from optimal. Literature searches found no earlier proof of these statements, but priority has not been checked by a specialist.

**Idea.** Put $K$ inside its least circumscribed simplex $T$. The first variation of $Q$ is a sum over facets $F$ of $T$ of
$-\int_F\varphi\,a$, with $a\ge0$ the depth removed, a *convex* function on $F$ vanishing at the centroid, and $\varphi$ a convex symmetric function on
$F$. Affine invariance forces $\int_F\varphi=0$. On a simplex, symmetric convex functions are positively correlated, so
$\int_F\varphi a>0$. This is a first-order gain that dominates all higher-order terms.

## 1. A correlation inequality on the simplex

Let $\Sigma=\{y\in\mathbb R^d:y_i\ge0,\sum y_i=1\}$ with uniform probability $\mu$, $d\ge2$. A function $f$ on $\Sigma$ is of class
$\mathcal S$ if it is invariant under permutations of coordinates and
$f(y+t(e_i-e_j))\ge f(y)$ whenever $y_i\ge y_j$, $t\ge0$ and both points lie in $\Sigma$.

*Examples.* (i) Symmetric convex functions: if $y_i\ge y_j$, then $y$ lies on the segment between $y'=y+t(e_i-e_j)$ and the point $y''$ obtained from $y'$ by swapping coordinates $i,j$,
and $f(y')=f(y'')$. (ii) $1_{\Sigma\setminus B}$ for $B\subset\Sigma$ convex and symmetric: by the same segment, $y'\in B$ implies $y\in B$.

**Lemma 1.** If $f,h\in\mathcal S$ are bounded and $\mu$-a.e. continuous, then $\mathrm{Cov}_\mu(f,h)\ge0$.

*Proof.* Let $\Omega_m$ be the set of $N\in\mathbb Z_{\ge0}^d$ with $\sum N_i=m$, and let $\mathcal S_m$ be the set of symmetric $h:\Omega_m\to\mathbb R$ with
$$h(M+e_i)\ge h(M+e_j)\quad\text{whenever } M\in\Omega_{m-1},\ M_i\ge M_j. \tag{1}$$
For $m\ge 1$ consider the Markov chain on $\Omega_m$ which from $N$ passes to $N-e_j$ with probability $N_j/m$ and then from $N'=N-e_j$ to
$N'+e_i$ with probability $(N'_i+1)/(m-1+d)$. For $i\ne j$ its transition probability from $N$ to $N+e_i-e_j$ is
$N_j(N_i+1)/(m(m-1+d))$, and from $N+e_i-e_j$ to $N$ it is $(N_i+1)N_j/(m(m-1+d))$. These are equal, so the chain is reversible
for the uniform law $\pi$ on $\Omega_m$. It is irreducible, and aperiodic because $i=j$ has positive probability. Its transition operator is
$R=DU$, where
$$Uh(N')=\sum_i\tfrac{N_i'+1}{m-1+d}h(N'+e_i)\ (N'\in\Omega_{m-1}),\qquad Dh(N)=\sum_j\tfrac{N_j}{m}h(N-e_j)\ (N\in\Omega_m).$$

*$R$ maps $\mathcal S_m$ to itself.* Symmetry is preserved. Take (1) with $i=1,j=2$.
If $M_1=M_2$, both sides of (1) agree by symmetry, for any symmetric function. So let $M_1\ge M_2+1$.

For $U$ (with $m\ge2$; for $m=1$, $Uh$ is a constant and there is nothing to prove): let $h\in\mathcal S_m$, $M\in\Omega_{m-2}$. Then
$$(m-1+d)[Uh(M+e_1)-Uh(M+e_2)]=(M_1+2)h(M+2e_1)-(M_2+2)h(M+2e_2)+(M_2-M_1)h(M+e_1+e_2)+\sum_{k\ge3}(M_k+1)[h(M+e_k+e_1)-h(M+e_k+e_2)].$$
The sum is $\ge0$ by (1). The rest equals $(M_2+2)[h(M+2e_1)-h(M+2e_2)]+(M_1-M_2)[h(M+2e_1)-h(M+e_1+e_2)]$, and (1) at $M+e_1$ and at $M+e_2$ gives
$h(M+2e_1)\ge h(M+e_1+e_2)\ge h(M+2e_2)$. So $Uh\in\mathcal S_{m-1}$.

For $D$: let $h\in\mathcal S_{m-1}$, $M\in\Omega_{m-1}$. Then
$$m[Dh(M+e_1)-Dh(M+e_2)]=M_2[h(M+e_1-e_2)-h(M)]+M_1[h(M)-h(M+e_2-e_1)]+\sum_{k\ge3}M_k[h(M-e_k+e_1)-h(M-e_k+e_2)]$$
(terms with coefficient $0$ are dropped). The first bracket is (1) at $M-e_2$, where $M_1\ge M_2-1$; the second is (1) at $M-e_1$, where $M_1-1\ge M_2$; the
others are (1) at $M-e_k$. So all are $\ge0$ and $Dh\in\mathcal S_m$.

*Comparable jumps.* Let $h\in\mathcal S_m$, $N\in\Omega_m$, $i\neq j$, $N_j\ge1$, $N'=N+e_i-e_j$. With $M=N-e_j$ we have $N=M+e_j$, $N'=M+e_i$, so by (1)
$h(N')\ge h(N)$ if $N_i\ge N_j-1$, and $h(N')\le h(N)$ if $N_i\le N_j-1$. The direction depends on $N,i,j$ only, not on $h$. Hence for $f,h\in\mathcal S_m$
$$\langle (I-R)f,h\rangle_\pi=\tfrac12\sum_{N,N'}\pi(N)R(N,N')(f(N)-f(N'))(h(N)-h(N'))\ge0 .$$
Apply this to $R^kf\in\mathcal S_m$. Since $R^kf\to\pi(f)$, summing over $k\ge0$ gives $\mathrm{Cov}_\pi(f,h)=\sum_k\langle(I-R)R^kf,h\rangle_\pi\ge0$.

*Limit.* If $f\in\mathcal S$, then $N\mapsto f(N/m)$ is in $\mathcal S_m$: for $M_i\ge M_j$ apply the definition of $\mathcal S$ to $y=(M+e_j)/m$, $t=1/m$ if $M_i\ge M_j+1$; if $M_i=M_j$ use symmetry.
As $m\to\infty$, the uniform law on $\Omega_m/m$ converges weakly to $\mu$, and $f,h,fh$ are bounded and $\mu$-a.e. continuous. $\square$

**Lemma 2 (cube version).** Let $\mu$ be uniform on $[-1,1]^{k}$ and let $f,h$ be bounded, invariant under all sign changes of
coordinates, and nondecreasing in each $|y_i|$. Then $\mathrm{Cov}_\mu(f,h)\ge0$. This is the Chebyshev–Harris inequality for the independent variables $|y_i|$. It applies to
sign-invariant convex functions and to $1_{B^c}$ with $B$ convex and sign-invariant.

## 2. A quantitative version

Let $F$ be a regular simplex of dimension $k=d-1\ge1$, or a cube of dimension $k\geq 1$, with centre $c_F$ and uniform probability $\mu$. Let $G$ be the group generated by
the coordinate permutations (simplex) or sign changes (cube). For $0\le\lambda\le1$ put $\lambda F=c_F+\lambda(F-c_F)$.

**Lemma 3.** Let $\varphi:F\to\mathbb R$ be continuous, convex, $G$-invariant, with $c_F$ its unique minimiser, and $\int\varphi\,d\mu=0$. For
$s>\varphi(c_F)$ let $B_s=\{\varphi\le s\}$ and $\lambda(s)=\min\{\lambda\le1:B_s\subset\lambda F\}$. Then
$$\int\varphi\,a\,d\mu\ \ge\ \kappa\int a\,d\mu,\qquad \kappa:=\int_{\varphi(c_F)}^{\max\varphi}\mu(B_s)(1-\lambda(s))\,ds>0,$$
for every continuous convex $a:F\to[0,\infty)$ with $a(c_F)=0$.

*Proof.* Replacing $a$ by its average over $G$ changes neither integral, since $\varphi$ and $\mu$ are $G$-invariant, and keeps convexity, $a\ge0$ and
$a(c_F)=0$. So let $a$ be $G$-invariant. Since $\varphi=\min\varphi+\int_{\min\varphi}^{\max\varphi}1_{\{\varphi>s\}}ds$ and $\int\varphi\,d\mu=0$,
$$\int\varphi a\,d\mu=\mathrm{Cov}(\varphi,a)=\int_{\min\varphi}^{\max\varphi}\mathrm{Cov}(1_{B_s^c},a)\,ds=\int_{\min\varphi}^{\max\varphi}\mu(B_s)\big(\mathbb E a-\mathbb E[a\mid B_s]\big)ds .$$
$B_s$ is convex, $G$-invariant, and has positive measure. Let $\lambda=\lambda(s)$, which is positive. Lemma 1 (or 2) on the simplex (cube) $\lambda F$, applied to $1_{\lambda F\setminus B_s}$ and $a|_{\lambda F}$, gives
$\mathbb E[a\mid B_s]\le\mathbb E[a\mid\lambda F]$. By convexity and $a(c_F)=0$,
$a(c_F+\lambda(y-c_F))\le\lambda a(y)$, so $\mathbb E[a\mid\lambda F]\le\lambda\,\mathbb E a$. This gives the inequality.
As $s\downarrow\min\varphi$ the compact sets $B_s$ decrease to $\{c_F\}$, so $\lambda(s)<1$ for $s$ near $\min\varphi$, and $\kappa>0$. ($\varphi$ is not constant, because its minimiser is unique.) $\square$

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

**(i) $\kappa>1/900$.** For $y\in F$ with barycentric coordinates $(p_1,p_2,p_3,0)$, write $X=y+s(u-y)$ with $u$ on one of the three other facets $F_i$ (opposite to vertex $i$). Then $u\in F_i$ with probability $p_i$, uniformly, and $s$ is independent of $u$ with density $3s^2$. So
$$g(y)=\tfrac{27}{64}\sum_{i,j,k}p_ip_jp_k\,\mathbb E\,|\det[y;u_i;u'_j;u''_k]|,$$
with barycentric rows and independent uniform points on the indicated facets. The integrand is convex in each $u$. Cut every $F_i$ into $24^2$ congruent triangles. Replacing the uniform law of a cell by its centroid lowers the expectation (Jensen); replacing it by the uniform law on its three vertices raises it. Both sums are computed in integer arithmetic
by `gbounds.cpp` for $y=c_F+r(e-c_F)$ and $y=c_F+r(v-c_F)$, $r\in\{0,\frac1{16},\dots,1\}$, where $e$ is the midpoint of an edge and $v$ a vertex of $F$. `kappa.py` then bounds the integral defining $\kappa$ from below, in rational arithmetic, using for $a<s<b$ between consecutive computed bounds:
 - $\mu(B_s)\ge R_eR_v$, if $\varphi\le a$ at $c_F+R_e(e-c_F)$ and at $c_F+R_v(v-c_F)$. By symmetry and convexity $B_s$ contains the six triangles with vertices $c_F$, $c_F+R_e(e'-c_F)$, $c_F+R_v(v'-c_F)$, which have total relative area $R_eR_v$.
 - $\lambda(s)\le r$, if $\varphi\ge b$ at $c_F+r(e-c_F)$. The minimum of $\varphi$ on each edge of the triangle $rF$ is at the midpoint of the edge (symmetry and strict convexity), so $\varphi\ge b>s$ on $\partial(rF)$, and the convex set $B_s\ni c_F$ lies in $rF$.

The result is $\kappa\ge0.0011226>1/900$. Sample values: $\varphi(c_F)\in[-0.02398,-0.02370]$, $\varphi(e)\in[0.00535,0.00582]$, and $\varphi(v)=\frac{27}{192}-5M=0.05363..$ exactly.

**(ii) $C\le 1.7124$ in Proposition 5.** The estimates (3)–(5) are made explicit as follows.
 - Weight: $\int_{1/(1+a)}^1r^2dr=\frac13(1-(1+a)^{-3})\in[a-2a^2,a]$. So $\varphi(y)\int r^2dr\ge\varphi(y)a-2\varphi_{\max}a^2$, and $\varphi_{\max}=\varphi(v)$ by convexity. Here $g(v)=(3/4)^3\cdot\frac1{12}=\frac{27}{768}$, since the points project from $v$ to uniform points of the opposite facet and a random triangle in a triangle has mean relative area $1/12$.
 - Radial slope: write $g(x)=\mathbb E|L(x)|$ with $L$ the affine function $x\mapsto\det[x;X_2;X_3;X_4]$. The one-sided radial derivatives of $g$ at $y$ are at most $\mathbb E|L(y)-L(0)|\le g(y)+g(0)\le\frac9{256}+M$ (Jensen gives $g(0)\le M$). By convexity along the ray, $\varphi(ry)\ge\varphi(y)-(1-r)D_0$ with $D_0=4(\frac9{256}+M)$; and $\int_{1/(1+a)}^1(1-r)r^2dr\le a^2/2$. So $C_3=2\varphi_{\max}+D_0/2$.
 - Pair term: $\mathbb E|\mathrm{conv}(x,x',X,X')|$ is convex in $x$ and in $x'$, so on $T^2$ it is at most its value at two distinct vertices, which is $\mathbb E|X_3X'_4-X_4X'_3|=\frac12\cdot\frac12\cdot\frac13=\frac1{12}$ (barycentric coordinates; $X_3+X_4$ has mean $\frac12$ and is independent of $X_3/(X_3+X_4)$, which is uniform). So $\binom42\delta^2$ in (4) may be replaced by $\frac12\delta^2\le\frac12\delta\Lambda\le\frac32\varepsilon\Lambda$, as $\Lambda\le 3\varepsilon$.

Altogether $C=2\varphi_{\max}+D_0/2+\frac32\le1.7124$.

**(iii) Theorem A′.** For $\varepsilon\le1/2000$, $\kappa-C\varepsilon\ge0.0011226-0.0008562>1/4000$, and Proposition 5 gives the first claim. For the second, let $\varepsilon'=10^{-5}$. Then $\theta\le6\cdot10^{-5}$, $\tau\le1.2002\cdot10^{-4}$, and (6) holds with $\eta=4.81\cdot10^{-4}<1/2000$. Lemma 6 puts the facet centroids in $K$. $\square$

## 7. Reproducing the computation

```
g++ -O3 -march=native -ffast-math -o gbounds gbounds.cpp && ./gbounds 24 > g24.txt    # under a minute
python3 kappa.py g24.txt
```
Expected last lines: `kappa >= 0.0011226...`, `C <= 1.71237...`. `g24.txt` is included. The program uses doubles only for integers below $2^{53}$ in blocks that are then added in 64- and 128-bit integers, so `-ffast-math` reordering cannot change the result.
Only Theorem A′ uses the computation. Theorems A and B and Corollary 3 do not.

`p2check.py` is a floating-point sanity test of Corollary 3 in dimension 3 on random bodies near the simplex and near the cube.
