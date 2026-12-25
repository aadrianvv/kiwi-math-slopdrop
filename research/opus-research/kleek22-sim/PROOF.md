# The least dimension of a polytope having every n-polytope with r+1 facets as a similar section (Klee's K22, similarity version)

*AI-generated research draft. It has not been peer reviewed.*

## 0. Source, verdict, statements

**Source.** V. Klee, *Unsolved Problems in Intuitive Geometry* (1960), problem K22, printed p. 56
([2010 transcription, PDF p. 60](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=60)):

> "For each pair of integers $n$ and $r$ with $2\le n\le r$, determine the smallest possible dimension $A^f(n,r)$ (resp. $S^f(n,r)$)
> of a convex polyhedron $P$ such that every $n$-dimensional convex polyhedron having $r+1$ maximal faces is affinely equivalent (resp. similar) to some proper
> section of $P$. (By proper section of $P$ we mean the intersection of $P$ with a flat which intersects the relative interior of $P$.)"

$\xi^{s,f}(n,r)$ is the same quantity for a convex body $Q$ "(not necessarily polyhedral)". Klee adds: "From results of Naumann and Klee it follows that
$n(r+2)/(n+1)\le\xi^{s,f}(n,r)\le S^f(n,r)\le 2^n(n+1)(r+1)$ but the upper bound especially may be subject to much improvement. Melzak shows that $\xi^{s,f}(2,2)=3$ and Klee
that $S^f(2,2)>3$, but the exact values of $\xi^{s,f}(2,3)$ and $S^f(2,2)$ are unknown." (Reference numbers omitted.) A few lines later he says that the value of $S^v(3,3)$, the analogue of $S^f$ with "$r+1$ vertices", is unknown.
Grünbaum's comment: Klee's proof of $S^f(2,2)>3$ had an error; G. C. Shephard, *On a conjecture of Melzak* (Canad. Math. Bull. 7 (1964) 561–563) proved it.

"Polyhedron" means bounded polyhedron (polytope); boundedness matters (Shephard: an infinite triangular prism in $\mathbb R^3$ has sections similar to all triangles).

**Verdict: SOLVED for $S^f(n,r)$, all $2\le n\le r$; SOLVED for $\xi^{s,f}(2,r)$, all $r\ge2$.** Put $N=r+1$.

**Theorem 1.** For all $2\le n\le r$,
$$S^f(n,r)=n+r-\Big\lfloor\frac r{n+1}\Big\rfloor=n-1+\Big\lceil\frac{nN+1}{n+1}\Big\rceil .$$
In particular $S^f(2,N-1)=\lceil(2N+4)/3\rceil$: the value is 4 for triangles, 4 for quadrilaterals, 5 for pentagons, 6 for hexagons and heptagons. For $n=2$ one explicit polytope works (Section 2).
For simplices $S^f(n,n)=S^v(n,n)=2n$, and the $2n$-cube works. So $S^f(2,2)=4$ and $S^v(3,3)=6$.

**Theorem 2.** $\xi^{s,f}(2,r)=\lceil 2(r+2)/3\rceil=\lceil(2N+2)/3\rceil$ for all $r\ge2$. In particular $\xi^{s,f}(2,3)=4$.

So $\xi^{s,f}(2,r)=S^f(2,r)$ exactly when $3\mid r$; otherwise $S^f(2,r)=\xi^{s,f}(2,r)+1$. The dimension count alone gives the value for convex bodies, but not the one for polytopes.

| $N$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|
| $\xi^{s,f}(2,N-1)$ | 3 | 4 | 4 | 5 | 6 | 6 | 7 |
| $S^f(2,N-1)$ | 4 | 4 | 5 | 6 | 6 | 7 | 8 |

**Not claimed.** $\xi^{s,f}(n,r)$ for $n\ge3$ (only bounds, Section 6); $S^v(n,r)$ for $n\ge3$, $r>n$; anything about affine equivalence. For $n\ge3$, $r>n$ the polytope is obtained by gluing and is not written out.

**Ideas.** *Upper bound.* If $C$ is a polyhedral cone having an affine copy $\psi(Q)$ of $Q$ as a section, then $C\times\mathbb R^{n-1}$ has a similar copy: scale the affine copy (possible in a cone) until $\psi$ is contracting but just isometric in one
direction; the missing length in the other directions is supplied by the factor $\mathbb R^{n-1}$. Cones need only homogeneous relations, which are always available with coefficients $0,\pm1$, so no compactness argument is needed.
*Lower bound.* This is forced: very flat polytopes $Q$ can only be cut out near an $(n-1)$-dimensional flat lying in all the facet hyperplanes that are used, and the rest is a parameter count for cones.

## 1. Lower bound for polytopes

Let $P\subset\mathbb R^d$ be a $d$-polytope such that every $n$-polytope with $N$ facets is similar to a proper section of $P$. Write $P=\{x: a_j\cdot x\le b_j,\ j\in J\}$, $J$ finite, $|a_j|=1$, one inequality for each facet. We show
$$nN\le(n+1)(d-n+1)-1. \tag{1}$$
As $\frac{nN+1}{n+1}=N-\frac{N-1}{n+1}$, this gives $d\ge n-1+N-\lfloor\frac{N-1}{n+1}\rfloor=n+r-\lfloor\frac r{n+1}\rfloor$.

Write points of $\mathbb R^n$ as $w=(x,y)$, $x\in\mathbb R^{n-1}$, $y\in\mathbb R$, and vectors $u_i=(u_i^x,u_i^y)$ accordingly. There is a nonempty open set $O\subset(\mathbb R^n)^N$ of tuples $u=(u_1,\dots,u_N)$ such that
$Q_u=\{w:u_i\cdot w\le1\ \forall i\}$ is a polytope with exactly $N$ facets, the $i$-th on $\{u_i\cdot w=1\}$, and $u_i^y\ne0$ for all $i$ (take $u_i$ near distinct generic points of the unit sphere with $0$ in the interior of their hull).

Fix $u\in O$, $Q=Q_u$. For $0<\varepsilon\leq1$ let $Q^\varepsilon=\{(x,\varepsilon y):(x,y)\in Q\}$, an $n$-polytope with $N$ facets. By assumption a similar copy of $Q^\varepsilon$ is a proper section of $P$. So there are $p\in P$, $\mu>0$, a linear isometric embedding
$U:\mathbb R^{n-1}\to\mathbb R^d$ and a unit vector $v\perp\operatorname{im}U$, all depending on $\varepsilon$, such that
$$\varphi(x,y)=p+\mu(Ux+\varepsilon y\,v)\quad\text{satisfies}\quad\varphi^{-1}(P)=Q,$$
and $\varphi(\mathbb R^n)$ meets $\operatorname{int}P$. ($p=\varphi(0)\in P$.) Thus $Q$ is the intersection of the sets $\{w: b_j-a_j\cdot\varphi(w)\ge0\}$, and each of these affine functions is positive somewhere. As $J$ is finite, for each facet $i$ of $Q$ some
function with index $j=j(i)$ vanishes on a relatively open part of the facet, hence on its hyperplane; being nonnegative on $Q$ and not identically zero, it has the form
$$b_{j(i)}-a_{j(i)}\cdot\varphi(w)=\lambda_i(1-u_i\cdot w),\qquad\lambda_i=\lambda_i(\varepsilon)>0. \tag{2}$$
Choose a sequence $\varepsilon\to0$ along which $j(1),\dots,j(N)$ are constant and $p\to p^0\in P$, $U\to U^0$. Compare the coefficients in (2):

* $y$: $\mu\varepsilon\,a_{j(i)}\cdot v=\lambda_iu_i^y$, so $\lambda_i\le\mu\varepsilon/|u_i^y|$.
* $x$: $\mu\,U^{\mathsf T}a_{j(i)}=\lambda_iu_i^x$, so $|U^{\mathsf T}a_{j(i)}|\le\varepsilon|u_i^x|/|u_i^y|\to0$, and $(U^0)^{\mathsf T}a_{j(i)}=0$.
* constant: $b_{j(i)}-a_{j(i)}\cdot p=\lambda_i$. The number $\mu$ is bounded: $Q$ contains a segment $\{(x,0)\}$ of positive length (here $n\ge2$ is used), and its image has length at most $\operatorname{diam}P$. So $\lambda_i\to0$ and $b_{j(i)}=a_{j(i)}\cdot p^0$.

Let $W=\operatorname{span}\{a_{j(1)},\dots,a_{j(N)}\}$. By the second item $W\perp\operatorname{im}U^0$, so $\dim W\le D:=d-n+1$. By the third item (2) reads, for any single $\varepsilon$ of the sequence,
$$-a_{j(i)}\cdot(\varphi(w)-p^0)=\lambda_i(1-u_i\cdot w)\qquad(i=1..N). \tag{3}$$
Let $M:\mathbb R\times\mathbb R^n\to W$ be the linear map with $M(1,w)=$ the orthogonal projection of $\varphi(w)-p^0$ to $W$. Then (3) says $-a_{j(i)}\cdot M(s,w)=\lambda_i(s-u_i\cdot w)$ for all $i$ and all $(s,w)$. So $u$ is determined by the map $j$ and by $M$, and does not change if $M$ is multiplied by a positive number.

Conversely, for each of the finitely many maps $j:\{1,\dots,N\}\to J$ with $\dim\operatorname{span}\{a_{j(i)}\}\le D$, let $\Omega_j$ be the semialgebraic set of the linear maps $M:\mathbb R^{n+1}\to W_j$, $|M|=1$, with $-a_{j(i)}\cdot M(1,0)>0$ for all $i$. On $\Omega_j$ the tuple
$u=u(j,M)$ given by (3) is a semialgebraic function, and $\dim\Omega_j\le(n+1)D-1$. We have shown that $O$ is contained in the union of the finitely many images $u(j,\Omega_j)$. Semialgebraic maps do not raise dimension, so $nN\le(n+1)D-1$, which is (1). $\square$

*Remarks.* (a) The result is the same if improper sections are allowed: an improper section is a proper section of a proper face, and one passes to a subsequence for which the face is constant. (b) For $n=2$, $N=3$ (1) says $d\ge4$, which is Shephard's theorem.

## 2. Upper bound for $n=2$: one explicit polytope

Let $k=\lfloor(N-1)/3\rfloor$ and
$$P_N=\{(z,t)\in[0,1]^N\times[0,1]:\ z_1-z_{3j-1}+z_{3j}-z_{3j+1}=0,\ j=1,\dots,k\}.$$
The $k$ equations are independent (the $j$-th contains $z_{3j}$, which occurs in no other) and hold at the interior point $(\frac12,\dots,\frac12)$ of the cube, so $\dim P_N=N+1-k=2+r-\lfloor r/3\rfloor$.

**Proposition 3.** *Every convex $N$-gon of diameter less than $1$ is congruent to a proper section of $P_N$.*

*Proof.* Translate the polygon so that $0$ is an interior point, $Q=\{w:u_i\cdot w\le1,\ i=1..N\}$ with $u_1,\dots,u_N$ in cyclic order. No three $u_i$ are collinear and they are in convex position (they are the vertices of the polar polygon). For $j\le k$ the points $u_1,u_{3j-1},u_{3j},u_{3j+1}$ are in convex position in this cyclic order,
so the diagonals $u_1u_{3j}$ and $u_{3j-1}u_{3j+1}$ cross, and there are positive numbers with
$$\lambda_1\hat u_1+\lambda_{3j}\hat u_{3j}=\lambda_{3j-1}\hat u_{3j-1}+\lambda_{3j+1}\hat u_{3j+1},\qquad\hat u=(1,u), \tag{4}$$
unique up to a common factor. Normalise all $k$ relations by the same $\lambda_1=1$. This defines $\lambda_i>0$ for $i\le3k+1$; let $\lambda_i=1$ for the other $i$. By (4) the affine map $\psi(w)=(\lambda_i(1-u_i\cdot w))_{i}$ takes values in the solution space of the equations of $P_N$. Its linear part $A$ is injective,
as the $u_i$ span $\mathbb R^2$. Let $\sigma>0$ be the largest eigenvalue of $A^{\mathsf T}A$ and $\mu=1/\sigma$. Then $I-\mu A^{\mathsf T}A$ is positive semidefinite of rank at most $1$, so it is $bb^{\mathsf T}$ for some $b\in\mathbb R^2$. For
$$\Phi(w)=(\sqrt\mu\,\psi(w),\ b\cdot w+t_0)$$
the linear part $B$ satisfies $B^{\mathsf T}B=\mu A^{\mathsf T}A+bb^{\mathsf T}=I$: $\Phi$ is an isometric embedding of the plane. The $i$-th coordinate $z_i$ of $\Phi$ is nonnegative exactly for $u_i\cdot w\le1$, so $\Phi^{-1}(z\ge0)=Q$. On $Q$: $z_i$ is $1$-Lipschitz and vanishes at some point of $Q$, so $0\le z_i\le\operatorname{diam}Q<1$. The last coordinate is
$1$-Lipschitz, so for suitable $t_0$ its values on $Q$ lie in $(0,1)$. Hence $\Phi^{-1}(P_N)=Q$, that is, $P_N\cap\Phi(\mathbb R^2)=\Phi(Q)$. All coordinates of $\Phi(0)$ are in $(0,1)$, so $\Phi(0)$ is a relatively interior point of $P_N$. $\square$

With Section 1 this proves Theorem 1 for $n=2$. The same proof without equations gives:

**Proposition 4.** *Every $n$-polytope with at most $m$ facets and diameter less than $1$ is congruent to a proper section of the unit cube of dimension $m+n-1$.* (Klee quotes from Naumann the dimension $2^n(n+1)m$.)

*Proof.* Let $m'\le m$ be the number of facets, take any $\lambda_i>0$ (all $1$, say), $z_i=\sqrt\mu\,\lambda_i(1-u_i\cdot w)$ for $i\le m'$ and $z_i=\frac12$ for the other $m-m'$ coordinates. Now $I-\mu A^{\mathsf T}A$ has rank at most $n-1$, so it is $B^{\mathsf T}B$ with $B:\mathbb R^n\to\mathbb R^{n-1}$, and the $n-1$ extra coordinates $Bw+t_0$ are $1$-Lipschitz. $\square$

For $m=n+1$ this gives $S^f(n,n)\le2n$; the lower bound (1) with $N=n+1$ is $d\ge n-1+\lceil(n^2+n+1)/(n+1)\rceil=2n$.

## 3. A gluing lemma

**Lemma 5.** Let $d\ge2$ and let $S$ be a finite or countable index set. Let $p_s$ ($s\in S$) be distinct points of the unit sphere of $\mathbb R^d$ with $D_s:=\inf_{t\ne s}|p_s-p_t|>0$ for every $s$. For each $s$ let
$$\Pi_s=\{x\in\mathbb R^d:a_{s,i}\cdot x\le b_{s,i}\ \forall i\},\qquad|a_{s,i}|=1,\ b_{s,i}\ge0,\quad|a_{s,i}-f_s|\le D_s^2/8,$$
with finitely many $i$ and a unit vector $f_s$, and let $K_s\subset\Pi_s$ be compact. Then there are similarities $T_s$ of $\mathbb R^d$ such that the bounded closed convex set $K=\overline{\operatorname{conv}}\bigcup_sT_s(K_s)$ satisfies $T_s(K_s)\subset K\subset T_s(\Pi_s)$ for every $s$. If $S$ is finite and the $K_s$ are polytopes, $K$ is a polytope.

*Proof.* Let $\delta_t=D_t^2/8\le\frac12$. Let $O_s$ be orthogonal with $O_sf_s=p_s$ and $T_s(x)=p_s+\rho_sO_sx$, $\rho_s>0$ so small that $T_s(K_s)\subset B(p_s,\delta_s)$. We must show $T_t(K_t)\subset T_s(\Pi_s)$ for all $t$; since $T_s(\Pi_s)$ is closed and convex this gives $K\subset T_s(\Pi_s)$. For $t=s$ it is clear. Let $t\ne s$ and $x\in B(p_t,\delta_t)$. Then
$$p_s\cdot(p_s-x)\ge1-p_s\cdot p_t-\delta_t=\tfrac12|p_s-p_t|^2-\delta_t\ge\tfrac38|p_s-p_t|^2\ge\tfrac38D_s^2,$$
because $D_t\le|p_s-p_t|$. Also $|x-p_s|\le3$ and $|O_sa_{s,i}-p_s|\le D_s^2/8$. So $O_sa_{s,i}\cdot(x-p_s)\le-\frac38D_s^2+\frac38D_s^2=0\le\rho_sb_{s,i}$, which says $x\in T_s(\Pi_s)$. $\square$

**Consequence.** If $E$ is an $n$-flat with $E\cap\Pi_s\subset K_s$, then $T_s(E)\cap K=T_s(E\cap\Pi_s)$. So every section of $\Pi_s$ that lies in $K_s$ appears, up to similarity, as a section of $K$; and it is a proper section if $E$ meets $\operatorname{int}K_s$.

Infinite sequences $p_s$ as in the lemma exist, for example a convergent sequence of distinct points without its limit.

## 4. Upper bound for all $n$

Let $k=\lfloor(N-1)/(n+1)\rfloor$, and let $J_1,\dots,J_k$ be disjoint subsets of $\{2,\dots,N\}$ with $n+1$ elements. A *type* is a tuple $\epsilon=(\epsilon^1,\dots,\epsilon^k)$, where $\epsilon^j\in\{-1,0,1\}^N$ is supported in $\{1\}\cup J_j$ and is not zero on $J_j$. Let
$$L_\epsilon=\{z\in\mathbb R^N:\ \textstyle\sum_i\epsilon^j_iz_i=0,\ j=1..k\},\qquad\dim L_\epsilon=N-k.$$
(The equations are independent since the $J_j$ are disjoint.) We only use the finitely many types for which $L_\epsilon$ contains a point with all coordinates positive.

**Lemma 6.** *Let $Q=\{w\in\mathbb R^n:u_i\cdot w\le1,\ i=1..N\}$ be an $n$-polytope with $N$ facets and $0$ in its interior. There are a type $\epsilon$ and $\lambda_i>0$ such that $\psi(w)=(\lambda_i(1-u_i\cdot w))_i$ maps $\mathbb R^n$ injectively into $L_\epsilon$. In particular $\psi(0)=\lambda\in L_\epsilon$ is positive.*

*Proof.* For each $j$ the $n+2$ vectors $\hat u_i=(1,u_i)\in\mathbb R^{n+1}$, $i\in\{1\}\cup J_j$, are linearly dependent: $\sum_ic^j_i\hat u_i=0$ with $c^j\ne0$. As $\hat u_1\ne0$, $c^j$ is not zero on $J_j$. If $c^j_1\ne0$ rescale to $|c_1^j|=1$. Put $\epsilon^j=\operatorname{sgn}c^j$, $\lambda_1=1$, $\lambda_i=|c^j_i|$ for $i\in J_j$ with
$c^j_i\neq0$, and $\lambda_i=1$ for all other $i$. Then $\sum_i\epsilon^j_i\lambda_i\hat u_i=0$ for all $j$, that is, $\psi(w)\in L_\epsilon$ for all $w$. The $u_i$ span $\mathbb R^n$, so $\psi$ is injective. $\square$

Nothing is assumed about general position; if several $u_i$ lie in a hyperplane (vertices of $Q$ on more than $n$ facets), some $\epsilon^j_i$ are $0$.

Let $\epsilon(1),\dots,\epsilon(M)$ be the types in use, $L_s=L_{\epsilon(s)}$, and $d=(N-k)+(n-1)=n+r-\lfloor r/(n+1)\rfloor$. Choose distinct points $p_1,\dots,p_M$ on the unit sphere of $\mathbb R^d$ and $D_s$ as in Lemma 5 ($D_1=2$ if $M=1$). Fix $s$.

*Euclidean structure.* Let $z^0\in L_s$ be positive, $L_s=\mathbb Rz^0\oplus L'$, fix a Euclidean norm on $L'$, and for $\tau>0$ use on $L_s$ the norm $|y_0z^0+m|_\tau^2=\tau^2y_0^2+|m|^2$. In orthonormal coordinates ($\tau y_0$ first) the functional $-z_i$ is represented by the vector
$-(z_i^0/\tau,\ \ell_i)$, where $\ell_i$ represents $z_i|_{L'}$. As $\tau\to0$ its direction converges to $(-1,0)$, for all $i$, because $z^0_i>0$. Fix $\tau=\tau_s$ so small that all $N$ unit vectors obtained are within $D_s^2/8$ of $f_s=(-1,0)$. Identify $L_s\times\mathbb R^{n-1}$, with the product norm, with $\mathbb R^d$, and let
$$\Pi_s=\{(z,y)\in L_s\times\mathbb R^{n-1}:z_i\ge0\ \forall i\},\qquad K_s=\{(z,y)\in\Pi_s:z_i\le R_s\ \forall i,\ |y_g|\le2\ \forall g\},$$
where $R_s$ is larger than the norms of all functionals $z_i$ on $L_s$. $\Pi_s$ satisfies the hypotheses of Lemma 5 with all $b_{s,i}=0$, and $K_s$ is a $d$-polytope.

*Sections.* Let $Q$ be any $n$-polytope with $N$ facets; scaled and translated, $\operatorname{diam}Q\le1$ and $0\in\operatorname{int}Q$. Let $s$ be the number of a type from Lemma 6, $A$ the linear part of $\psi$, and $A^*$ its adjoint for the norm of $L_s$. Let $\mu$ be the reciprocal of the largest eigenvalue of $A^*A$. Then $I-\mu A^*A$ is positive semidefinite of rank at most $n-1$, so it is $B^{\mathsf T}B$ with a linear $B:\mathbb R^n\to\mathbb R^{n-1}$, and
$\Phi(w)=(\sqrt\mu\,\psi(w),Bw)$ is an isometric embedding of $\mathbb R^n$ in $\mathbb R^d$. We have $\Phi^{-1}(\Pi_s)=Q$. For $w\in Q$, the coordinate $z_i$ vanishes at some point of $Q$ and has Lipschitz constant less than $R_s$, so $0\le z_i(w)<R_s$; and $|Bw|\le|w|\le1$. So $\Phi(Q)\subset K_s$, and $\Phi(0)\in\operatorname{int}K_s$.

By Lemma 5 and its consequence, the polytope $K=\operatorname{conv}\bigcup_sT_s(K_s)\subset\mathbb R^d$ has every $n$-polytope with $N$ facets as a proper section up to similarity. So $S^f(n,r)\le d$, and with Section 1 Theorem 1 is proved. An $n$-polytope with $n+1$ vertices is a simplex and has $n+1$ facets, so $S^v(n,n)=S^f(n,n)$. $\blacksquare$

## 5. Convex bodies, $n=2$ (Theorem 2)

**Lower bound.** This is Klee's Theorem 4.4 (Acta Math. 103 (1960), p. 262). A direct argument: let every convex $N$-gon be similar to a proper section of the convex body $K\subset\mathbb R^d$. The conformal affine maps $\varphi:\mathbb R^2\to\mathbb R^d$ (linear part a positive multiple of an isometric embedding) form a manifold of dimension $d+(2d-3)+1=3d-2$. For $\varphi$ with
$\varphi(0)\in\operatorname{int}K$ the gauge of $\varphi^{-1}(K)$ depends locally Lipschitz continuously on $\varphi$, and on $N$-gons the vertices are locally Lipschitz functions of the polygon in the Hausdorff metric. So the open set of (vertex tuples of) $N$-gons with $0$ in the interior is covered by countably many Lipschitz images of sets of Hausdorff dimension at most $3d-2$. Hence $3d-2\ge2N$.

**Upper bound.** Let $m=\lceil(2N-4)/3\rceil\ge1$ and $d=m+2$. Let $\mathcal U\subset(\mathbb R^2)^N$ be the open set of tuples $u$ in cyclic order and convex position with $0$ in the interior of the hull. They are the polar tuples of the $N$-gons $Q_u=\{w:u_i\cdot w\le1\}$ with $0\in\operatorname{int}Q_u$. Since similar polygons are to be identified, it does not matter where $0$ is.

*Charts.* Let $u\in\mathcal U$. For $v_i\in\mathbb R^m$ with first coordinate $x_i>0$, $v_i=(x_i,v_i')$, and $T\ge1$ let $\Delta_T=\operatorname{diag}(T,1,\dots,1)$ and
$$\Pi^T=\{(w,y)\in\mathbb R^2\times\mathbb R^m:\ u_i\cdot w+v_i\cdot\Delta_Ty\le1,\ i=1..N\}.$$
As $T\to\infty$ the unit outer normals of the $N$ half-spaces, which are the normalised vectors $(u_i,Tx_i,v_i')$, all converge to the unit vector $f$ in the direction of the first coordinate of $y$.

For an $m\times2$ matrix $B$ and $c\in\mathbb R^m$, both small, consider the flat $E=\{(w,\Delta_T^{-1}(Bw+c))\}$. Its section is given by the inequalities $(u_i+B^{\mathsf T}v_i)\cdot w\le1-c\cdot v_i$, which do not depend on $T$. The metric of $E$ in the coordinate $w$ is $I+B^{\mathsf T}\Delta_T^{-2}B$, which depends smoothly on
$\theta=T^{-2}\in[0,1]$ and is $I+O(|B|^2)$. For $g$ in the group $\operatorname{Sim}(2)$ of orientation preserving similarities, near the identity, let $F_\theta(B,c,g)\in\mathcal U$ be the polar tuple of $g(I+B^{\mathsf T}\Delta_T^{-2}B)^{1/2}\{w:(u_i+B^{\mathsf T}v_i)\cdot w\le1-c\cdot v_i\}$, a polygon similar to $E\cap\Pi^T$.
$F$ is smooth in $(\theta,B,c,g)$ (also for $\theta$ in a neighbourhood of $[0,1]$), and $F_\theta(0,0,\mathrm{id})=u$. Its derivative with respect to $(B,c,g)$ at $(0,0,\mathrm{id})$ does not depend on $\theta$; it is
$$(\dot B,\dot c,X)\mapsto\big(\dot B^{\mathsf T}v_i+(\dot c\cdot v_i)u_i+\partial_Xu_i\big)_{i}, \tag{5}$$
where $\partial_Xu_i$ is the first order change of $u_i$ when the line $\ell_i=\{w:u_i\cdot w=1\}$ moves with the vector field $X(w)=\alpha w+\beta$ ($\alpha,\beta\in\mathbb C=\mathbb R^2$).

**Proposition 7.** *For every $u\in\mathcal U$ there are $v_1,\dots,v_N\in\mathbb R^m$ with positive first coordinates such that (5) is onto $(\mathbb R^2)^N$.*

*Proof.* Let $\hat u_i=(1,u_i)$. Replace $\delta u_i\in\mathbb R^2$ by the class of $(0,\delta u_i)$ in $\mathbb R^3/\mathbb R\hat u_i$. Then $\dot B^{\mathsf T}v_i+(\dot c\cdot v_i)u_i$ becomes the class of $Lv_i$, where $L$ is the $3\times m$ matrix with first row $-\dot c^{\mathsf T}$ and the rows of $\dot B^{\mathsf T}$ below, an arbitrary $3\times m$ matrix.
So (5) is not onto if and only if there is $\xi=(\xi_1,\dots,\xi_N)\ne0$, $\xi_i\in\mathbb R^3$, with
$$\text{(a) }\xi_i\cdot\hat u_i=0,\qquad\text{(b) }\sum_i\xi_i\cdot(0,\partial_Xu_i)=0\ \ \forall X,\qquad\text{(c) }\sum_i\xi_iv_i^{\mathsf T}=0 .$$
Let $\mathcal E$ be the space of $\xi$ with (a), (b), and $\mathcal E_R\subset\mathcal E$ the semialgebraic cone of those $\xi$ for which the $N\times3$ matrix $\Xi$ with rows $\xi_i$ has rank $R$ ($R=1,2,3$). For fixed $\xi\in\mathcal E_R$ condition (c), $\Xi^{\mathsf T}V=0$ for the $N\times m$ matrix $V$ with rows $v_i$, defines a
subspace of codimension $Rm$ in the space of all $V$. So the set of all $V$ admitting some $\xi\in\mathcal E_R$, $|\xi|=1$, with (c) has dimension at most $\dim\mathcal E_R-1+Nm-Rm$. If
$$\dim\mathcal E_R\le Rm\qquad(R=1,2,3), \tag{6}$$
then the bad $V$ form a semialgebraic set of dimension less than $Nm$, and there is a good $V$ in the open set where all $x_i>0$. It remains to prove (6).

*Meaning of (a), (b).* A vector $0\ne\zeta\in\mathbb R^3$ with $\zeta\cdot\hat u_i=0$ represents a point of the projective line $\ell_i$: $\zeta=\zeta_0(1,-w)$ with $w\in\ell_i$, or $\zeta=(0,e)$ with $e\ne0$ parallel to $\ell_i$. Differentiating $u_i\cdot w=1$, respectively $u_i\cdot e=0$, along the flow of $X$ gives
$\zeta\cdot(0,\partial_Xu_i)=\zeta_0\,u_i\cdot X(w)$ in the first case and $-u_i\cdot\alpha e$ in the second. We use: *the side lines $\ell_i$ are distinct, at most two of them pass through a given point of the plane, and at most two are parallel to a given direction*, since they are supporting lines of a convex polygon.

*$R=3$.* The space (a) has dimension $2N$. The four linear conditions (b) (for a basis of the $X$'s) are independent on it: otherwise some $X\ne0$ has $u_i\cdot X(w)=0$ for all $i$, $w\in\ell_i$. At a vertex of $Q_u$ this gives $X=0$, and $X$ would vanish at three points. So $\dim\mathcal E_3\le\dim\mathcal E=2N-4\le3m$.

*$R=1$.* All nonzero $\xi_i$ are multiples of one $\zeta$, that is, of one projective point $z$ on all lines $\ell_i$ with $\xi_i\ne0$; there are at most two such $i$. Write $\xi_i=x_i\zeta$. If $z$ is finite, (b) says $\sum x_iu_i\cdot X(z)=0$, where $X(z)$ is an arbitrary vector, so $\sum x_iu_i=0$. Lines $\ell_i$ through a common point have linearly independent $u_i$, so $x=0$, a contradiction. If $z$ is at infinity, similarly
$\sum x_iu_i=0$, so there are two $i$, their sides are parallel and $x$ is determined up to a factor. There are finitely many pairs of parallel sides, so $\dim\mathcal E_1\le1\le m$.

*$R=2$.* The $\xi_i$ span a plane in $\mathbb R^3$: their projective points lie on one line $\mathcal L$ of the projective plane. We show $\dim\mathcal E_2\le N-1$. This suffices, because $N-1\le2m$: for $N=3,4,5$ this is $2\le2$, $3\le4$, $4\le4$, and for $N\ge5$ we have $2m\ge\frac{4N-8}3\ge N-1$.

1. $\mathcal L$ is the line at infinity. Then $\xi_i=x_i(0,e_i)$ with $e_i$ a fixed direction vector of $\ell_i$, and (b) with $\alpha=\sqrt{-1}$ is a nontrivial equation for $x\in\mathbb R^N$ (all its coefficients are nonzero). Dimension at most $N-1$.
2. $\mathcal L$ is an affine line and is not one of the $\ell_i$. Such lines form a 2-parameter family. For given $\mathcal L$, $\xi_i=x_i\zeta_i$ where $\zeta_i$ represents the point $\ell_i\cap\mathcal L$. We claim that (b) has rank at least $3$ on $x\in\mathbb R^N$; then the dimension is at most $2+N-3=N-1$. Let coordinates be such that $\mathcal L$ is the real axis of $\mathbb C$. If $\ell_i\cap\mathcal L=\{t_i\}$, the coefficient of $x_i$ in (b) is a nonzero multiple of
 $u_i\cdot(\alpha t_i+\beta)$; if $\ell_i\parallel\mathcal L$, it is a nonzero multiple of $u_i\cdot\alpha$. As linear functionals of $(\alpha,\beta)\in\mathbb R^2\oplus\mathbb R^2$ these are the tensors $\tau_i\otimes u_i\in\mathbb R^2\otimes\mathbb R^2$ with $\tau_i=(t_i,1)$, respectively $(1,0)$. Suppose that they span a space of dimension at most $2$. The points $[\tau_i\otimes u_i]=([\tau_i],[u_i])$ of the quadric $\mathbb P^1\times\mathbb P^1\subset\mathbb P^3$ then lie on one projective line.
 Two of these points coincide only if the lines $\ell_i$ have the same point on $\mathcal L$ and the same direction, so only if both are parallel to $\mathcal L$. At most two $\ell_i$ are parallel to $\mathcal L$, and for $N=3$ no two sides are parallel. So there are at least three distinct points of the quadric on the projective line; the line therefore lies in the quadric, and all $[\tau_i]$ are equal or all $[u_i]$ are equal. Then all $N\ge3$ side lines are concurrent or parallel, a contradiction.
3. $\mathcal L=\ell_j$ for one of the $N$ sides. Then $\xi_j$ varies in a 2-dimensional space, and $\xi_i=x_i\zeta_i$ for $i\ne j$, a space of dimension $N+1$. The points $[\tau_i\otimes u_i]$, $i\ne j$, are distinct (at most one $\ell_i$ with $i\neq j$ is parallel to $\ell_j$), and there are at least two, so (b) has rank at least $2$. Dimension at most $N-1$. $\square$

*Uniform neighbourhoods.* Fix $u$ and $v$ as in Proposition 7. Restrict $F_\theta$ to a $2N$-dimensional subspace of parameters (in a chart of $\operatorname{Sim}(2)$) on which (5) is invertible. By the inverse function theorem $(\theta,\cdot)\mapsto(\theta,F_\theta(\cdot))$ is a local diffeomorphism at $(\theta,0)$ for each $\theta\in[0,1]$, so the image of a given neighbourhood of $[0,1]\times\{0\}$ contains a neighbourhood of
$[0,1]\times\{u\}$, and by compactness a set $[0,1]\times W$ with $W$ an open neighbourhood of $u$. The parameters may be taken from a small ball so that the sections of $\Pi^T$ used are all contained in the open ball $B(0,R)$ with $R$ independent of $T\ge1$ (in the $w$-coordinate they are close to $Q_u$, and $|\Delta_T^{-1}(Bw+c)|\le|Bw+c|$). Conclusion:

> (7) *For every $T\ge1$ and every $u'\in W$ the polygon $Q_{u'}$ is similar to a section $E\cap\Pi^T\subset B(0,R)$, where $E$ meets $\operatorname{int}\Pi^T\cap B(0,R)$.*

*End of the proof.* $\mathcal U$ is a separable metric space, so countably many of the sets $W=W_u$ cover it; let $W_1,W_2,\dots$ be such a cover, with data $\Pi_s^T,R_s$. Choose distinct points $p_1,p_2,\dots$ on the unit sphere of $\mathbb R^d$ as in Lemma 5. *After* this choice take $T=T_s$ so large that the unit normals of $\Pi_s:=\Pi_s^{T_s}$ are within $D_s^2/8$ of $f$; this does not change $W_s$ or $R_s$. The numbers $b_{s,i}$ are positive.
Lemma 5 with $K_s=\Pi_s\cap\overline{B(0,R_s)}$ gives a convex body $K\subset\mathbb R^d$ which has every convex $N$-gon as a proper section up to similarity. So $\xi^{s,f}(2,N-1)\le d=2+\lceil(2N-4)/3\rceil=\lceil(2N+2)/3\rceil$. $\blacksquare$

## 6. Remarks

* **Bounds for $\xi^{s,f}(n,r)$, $n\ge3$.** The conformal affine maps $\mathbb R^n\to\mathbb R^d$ form a manifold of dimension $d+nd-\frac{n(n+1)}2+1$, so the argument of Section 5 gives
 $\big\lceil\frac{nN-1}{n+1}+\frac n2\big\rceil\le\xi^{s,f}(n,r)\le n+r-\lfloor\frac r{n+1}\rfloor$. The lower bound is at least Klee's $n(r+2)/(n+1)$, with equality of the two expressions only for $n=2$. (Klee's Proposition 3.5 gives $(r-n+1)n$ as the dimension of the space of similarity classes. The group of similarities has dimension $\frac{n(n+1)}2+1$, so the dimension should be
 $n(r+1)-\frac{n(n+1)}2-1$, which agrees with his value only for $n=2$: tetrahedra up to similarity form a 5-dimensional space, not a 3-dimensional one. His bound remains true.) Proposition 7 does not extend directly: a polar tuple can have many points in a hyperplane, and then (6) can fail for $R=1$. For tetrahedra this leaves $5\le\xi^{s,f}(3,3)\le6$.
* **Why compactness was not needed for polytopes.** A cone chart has no inhomogeneous equation, so nothing like the normalisation $\sum h_i\lambda_i\hat u_i=e$ of the affine case ([kleek22](../kleek22/PROOF.md)) has to be solved, and the scaling freedom of the cone is used up by the conformality condition.

## 7. Where an error is most likely, and what was checked

1. **Section 1**, the passage from (2) to (3): the facet hyperplanes of $P$ used by $Q^\varepsilon$ must contain a *common* point $p^0$ and be parallel to $\operatorname{im}U^0$ exactly, not only in the limit. This holds because the $a_j,b_j$ are fixed and finite in number, the $j(i)$ are constant along the sequence, and $\mu$ is bounded.
2. **Section 5, case $R=2$**, where the inequality $\dim\mathcal E_2\le2m$ is tight for $N=3$ and $N=5$.
3. **Section 5, order of choices**: the neighbourhoods $W_s$ must not depend on $T_s$, since the countable cover has to be fixed before the points $p_s$ and the $T_s$.

Tests (not part of the proof): `python3 check_similar.py 600 2` (needs mpmath). Expected output:

```
A. plane: 600 polygons, N=3..12, all similar to sections of P_N; worst relative length error 4.82e-91
B. general n=2,3,4: 600 configurations, relations exact, conformal completion has rank <= n-1
C. transversality: 1200 polygons (half of them centrally symmetric), derivative onto (exact rank)
```

A: random polygons with clustered vertices and aspect ratios up to about $10^{20}$, exact rational relations, 120-digit arithmetic for the one square root. B: random, degenerate (many $u_i$ in a hyperplane) and thin configurations. C: exact rational rank of (5) for random positive integer $v_i$. The gluing lemma and the lower bound were not tested by computer.

## 8. Literature searched (December 2026)

Read: K22 with Grünbaum's comments; Klee 1960, Section 4; Shephard 1964; the beginning of Melzak, *A property of convex pseudopolyhedra* (Canad. Math. Bull. 2 (1959) 31–32), who constructs a 3-dimensional body for triangles by placing countably many trihedral corners along a sphere. Section 5 uses the same kind of gluing.
Titles of all works citing Klee 1960, Lindenstrauss 1966, Shephard 1964, Melzak 1959 and Naumann 1956 (OpenAlex); keyword searches in Crossref, zbMATH Open, arXiv, hexagonmath.org and the web. No determination of $S^f$ or $\xi^{s,f}$ beyond $\xi^{s,f}(2,2)=3$ and $S^f(2,2)>3$ was found.
Not read: H. Naumann, *Beliebige konvexe Polytope als Schnitte und Projektionen höherdimensionaler Würfel, Simplizes und Maßpolytope* (Math. Z. 65 (1956) 91–103; its cube theorem is quoted from Klee, and it is the most likely place for an overlap with Proposition 4);
J. Lindenstrauss, *Notes on Klee's paper* (Israel J. Math. 4 (1966) 235–242). Zenodo's search refused access. Priority is therefore provisional.

---

## Remarks added after the review

An independent AI referee rederived every step by hand and tested with its own code
([report](../kleek22-sim-review/REPORT.md)). Verdict: **no gap found** — the lower bound for polytopes, the explicit
polytope for $n=2$, the gluing for $n\ge 3$, the body result $\xi^{s,f}(2,r)=\lceil 2(r+2)/3\rceil$ and Proposition 4 are all
judged correct. This is not human peer review. The following is part of this document and corrects Section 8.

1. **Credit to Naumann (correction).** Section 8 lists H. Naumann, *Beliebige konvexe Polytope als Schnitte und
   Projektionen höherdimensionaler Würfel, Simplizes und Maßpolytope*, Math. Z. 65 (1956), 91–103, as not read. The
   referee read all of it (it is openly readable at the Göttingen digitisation centre, PPN266833020_0065). Its Satz 5.2
   is the $2^n(n+1)m$ cube theorem that Klee quotes. Its Section 6 (Satz 6.3) **already contains the key idea of
   Proposition 4 and of the "extra factor $\mathbb R^{n-1}$"**, for centrally symmetric polytopes: redundant strips in
   $n-1$ principal-axis directions are added until the inertia ellipsoid is a sphere; the dimension Naumann obtains
   depends on how round the polytope is. So the method of Proposition 4 is not new; what Proposition 4 adds is the
   bound $m+n-1$ and arbitrary polytopes. Nothing in Naumann determines $S^f$ or conflicts with Theorems 1 and 2.
2. **The points flagged as most likely to be wrong all hold** (referee): in Section 1 the facet normals and offsets come
   from a finite list and are constant along the subsequence, so the common $(n-1)$-flat is exact and not only a limit;
   in Section 5 the three positions of the line in the rank-2 case are exhaustive and $N-1\le 2m$ holds for all $N$
   (equality at $N=3,5$); the neighbourhoods are uniform in $T$ because $T$ enters only through $T^{-2}\in[0,1]$; the
   infinite hull is a convex body. The gap between polytopes and bodies is genuine: finitely many facets force very
   flat polygons into a cone in $\mathbb R^{d-n+1}$, while a body escapes with infinitely many corners.
3. **Referee's computations (tests, not proofs).** The whole section of the explicit polytope recomputed from all its
   inequalities at 400 digits for $N=3,\dots,8$ (61–69 polygons per $N$, including needles, $10^{-25}$-thin triangles,
   parallelograms, trapezoids, near-triangles): every section congruent to its target. Pentagons in random 4-polytopes:
   sections exist for the unsquashed pentagon and none were found once it is squashed by 0.03 or less, as Section 1
   predicts. Gluing for $n=3$, $N=5$, $d=6$: 3125 linear programs confirm the containments. The coordinating session
   reran the referee's plane, lower-bound and gluing tests.
4. **Priority.** No earlier determination of $S^f(n,r)$ or $\xi^{s,f}(2,r)$ was found (web, arXiv, zbMATH Open, Crossref,
   OpenAlex, hexagonmath.org). Not reached: J. Lindenstrauss's 1966 paper (paywalled); Zenodo's search; the full text of
   Kawashima (1991) on projections of regular simplexes, which could overlap only with Proposition 4. Theorems 1 and 2
   are new as far as we could find.
5. **Not checked by the referee:** the remark in Section 6 that (6) can fail for $n\ge3$; exact-arithmetic versions of
   the floating-point tests; the infinite gluing by computer.

## Priority note added on 25 December 2026

A Zenodo deposit dated 24 December 2026 (G. Chambers, *Lean 4 proofs for problems in convex and discrete geometry*,
record 25583937) lists Lean-checked theorems on Klee's K22 that overlap with this text: see the priority notice in
the [index](../README.md). Only the deposit's metadata and results table were read, not its proofs. The results
here were committed on 22–23 December 2026 and should be described as independent and simultaneous, not as the
only source.
