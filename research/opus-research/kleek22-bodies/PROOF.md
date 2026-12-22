# The least dimension of a convex body having every 3-polytope with r+1 facets as a similar section (Klee's K22, bodies, n = 3)

*AI-generated research draft. It has not been peer reviewed.*

## 0. Source, verdict, statements

**Source.** V. Klee, *Unsolved Problems in Intuitive Geometry* (1960), problem K22, printed p. 56
([2010 transcription, PDF p. 60](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=60)), and
*Polyhedral sections of convex bodies*, Acta Math. 103 (1960) 243–267. For $2\le n\le r$, $\xi^{s,f}(n,r)$ is the least dimension of a convex body $K$
(compact, convex, with interior points) such that every $n$-dimensional convex polytope with exactly $r+1$ facets is similar to a proper section of $K$, that is, to
$K\cap E$ for a flat $E$ meeting $\operatorname{int}K$. Put $N=r+1$ throughout.

Known before (in this repository, [kleek22-sim](../kleek22-sim/PROOF.md)): $\xi^{s,f}(2,r)=\lceil2(r+2)/3\rceil$, and for $n\ge3$ the bounds
$$\beta(n,r):=\Big\lceil\tfrac{nN-1}{n+1}+\tfrac n2\Big\rceil\le\xi^{s,f}(n,r)\le n+r-\lfloor\tfrac r{n+1}\rfloor .$$
The lower bound $\beta$ is a dimension count, and it was expected to be the exact value.

**Verdict: PARTIAL (the case $n=3$ is solved for all $r$; $n\ge4$ stays open). The expectation $\xi^{s,f}=\beta$ is false for every $n\ge3$.**

**Theorem 1.** $\xi^{s,f}(3,r)=\beta(3,r)=\lceil(3r+8)/4\rceil$ for all $r\ge3$ except $r=4$, and $\xi^{s,f}(3,4)=6=\beta(3,4)+1$. In particular $\xi^{s,f}(3,3)=5$: some
5-dimensional convex body has every tetrahedron as a section, up to similarity.

| $r$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|
| $\xi^{s,f}(3,r)$, bodies | 5 | **6** | 6 | 7 | 8 | 8 | 9 | 10 | 11 | 11 |
| $S^f(3,r)$, polytopes | 6 | 6 | 7 | 8 | 9 | 9 | 10 | 11 | 12 | 12 |

**Theorem 2.** Let $n\ge2$, $N\ge n+1$, $D(d)=(n+1)d-\frac{n(n+1)}2+1$. If every $n$-polytope with $N$ facets is similar to a proper section of a $d$-dimensional convex body, then
$D(d)\ge nN$; and if $N\le d$, then $D(d)>nN$. Consequently $\xi^{s,f}(n,r)>\beta(n,r)$ for every $n\ge3$ and $r=\frac{n(n+1)}2-2$.

**Not claimed.** The value of $\xi^{s,f}(n,r)$ for any $n\ge4$; anything on $S^v(n,r)$ for $r>n$ (not attempted). The bodies are not explicit.

**Ideas.** *Lower bound.* When $N\le d$, the $N$ hyperplanes supporting $K$ along the facets of a section have a common point or a common direction. Dilating or translating the flat accordingly does not change the section to first
order. So the section map has a singular derivative almost everywhere, and in the borderline case $D(d)=nN$ its image is a null set.
*Upper bound.* The earlier plane proof needed the whole map (flat) $\mapsto$ (polytope) to be a submersion. This fails, or is hard to check, when many facets pass through one point. Here the linear relations between the facet distances are solved *exactly*,
as in the polytope case, on finitely many strata of polytopes; the implicit function theorem is used only for the 5 conditions which make the affine copy a similar one.

## 1. Notation

$\hat u=(1,u)\in\mathbb R^{n+1}$ for $u\in\mathbb R^n$, $e=(1,0)$. Let $\mathcal U\subset(\mathbb R^n)^N$ be the open set of tuples $u=(u_1,\dots,u_N)$ which are the $N$ distinct vertices of a polytope with $0$ in its interior. Then
$Q_u=\{w:u_i\cdot w\le1\ \forall i\}$ is an $n$-polytope with $N$ facets and $0\in\operatorname{int}Q_u$, and every $n$-polytope with $N$ facets is a translate of some $Q_u$. For $u\in\mathcal U$ the $u_i$ span $\mathbb R^n$, no $u_i$ is $0$, no two are positive multiples of each other,
and there are $\kappa_i>0$ with $\sum\kappa_iu_i=0$. Dimension of semialgebraic sets is used freely.

## 2. Lower bound: proof of Theorem 2

Let $K\subset\mathbb R^d$ be a convex body as in the theorem ($d\ge n$). The maps $\varphi(w)=p+\mu Vw$ ($p\in\mathbb R^d$, $\mu>0$, $V:\mathbb R^n\to\mathbb R^d$ linear isometric) form a smooth manifold $\mathcal C$ of dimension
$d+1+\big(nd-\frac{n(n+1)}2\big)=D(d)$. Let $\mathcal C^\circ$ be the open subset where $\varphi(0)\in\operatorname{int}K$. For $\varphi\in\mathcal C^\circ$ and $w\in\mathbb R^n$ let
$\gamma(\varphi,w)=\inf\{t>0:\varphi(w/t)\in K\}$ be the gauge of the convex body $\varphi^{-1}(K)$. For fixed $w$ it is locally Lipschitz in $\varphi$, since it is the gauge of $K-p$ at $\mu Vw$.

Fix $u^0\in\mathcal U$ and, for each $i$, linearly independent points $w_{i1},\dots,w_{in}$ in the relative interior of the $i$-th facet of $Q_{u^0}$. There is an open $O\ni u^0$ in $\mathcal U$ such that for $u\in O$ every ray $\mathbb R_{>0}w_{ij}$ meets $\partial Q_u$ in the relative interior of
the $i$-th facet, so that the gauge of $Q_u$ at $w_{ij}$ is $u_i\cdot w_{ij}$. Let
$$\Psi:\mathcal C^\circ\to\mathbb R^{nN},\quad\Psi(\varphi)=(\gamma(\varphi,w_{ij}))_{ij},\qquad L(u)=(u_i\cdot w_{ij})_{ij}.$$
$L$ is a linear isomorphism and $\Psi$ is locally Lipschitz. By assumption, for each $u\in O$ there is $\varphi\in\mathcal C$ with $\varphi^{-1}(K)=Q_u$ whose image meets $\operatorname{int}K$; as $0\in\operatorname{int}Q_u$, $\varphi(0)\in\operatorname{int}K$. Let $\Phi\subset\mathcal C^\circ$ be the set of all such $\varphi$. Then
$\Psi(\Phi)\supseteq L(O)$, which is open and not empty. Since Lipschitz maps do not raise Hausdorff dimension, $D(d)\ge nN$.

Now let $D(d)=nN$ and suppose $N\le d$.

**Claim.** *If $\varphi_0\in\Phi$ and $\Psi$ is differentiable at $\varphi_0$, then the derivative $D\Psi(\varphi_0)$ is not injective.*

*Proof.* Let $\varphi_0^{-1}(K)=Q_u$. For each $i$ take a supporting hyperplane of $K$ at $\varphi_0(w)$ for one relative interior point $w$ of the $i$-th facet $F_i$ of $Q_u$: an affine function $a_i\ge0$ on $K$ with $a_i(\varphi_0(w))=0$. Then $a_i\circ\varphi_0\ge0$ on $Q_u$, it vanishes at a
relative interior point of $F_i$ and hence on $F_i$, and $a_i(\varphi_0(0))>0$ because $\varphi_0(0)\in\operatorname{int}K$. Normalised, $a_i\circ\varphi_0(w)=1-u_i\cdot w$. For $\varphi$ near $\varphi_0$ put
$$m_i(\varphi,w)=\frac{a_i(\varphi(0))-a_i(\varphi(w))}{a_i(\varphi(0))}.$$
This is smooth in $\varphi$. Since $K\subset\{a_i\ge0\}$, $\varphi(w/t)\in K$ implies $a_i(\varphi(0))-\frac1t(a_i(\varphi(0))-a_i(\varphi(w)))\ge0$, that is $t\ge m_i(\varphi,w)$ . So $\gamma(\varphi,w)\ge m_i(\varphi,w)$ (this is trivial if $m_i\le0$), with equality for $\varphi=\varphi_0$, $w=w_{ij}$, where both sides are $u_i\cdot w_{ij}$.
So $\gamma(\cdot,w_{ij})-m_i(\cdot,w_{ij})$ has a local minimum at $\varphi_0$, and the two functions have the same derivative there.

It remains to find a curve $\varphi_t$ in $\mathcal C$ with $\dot\varphi_0\neq0$ along which all $m_i(\cdot,w)$ are constant. Let $\alpha_1,\dots,\alpha_N$ be the linear parts of $a_1,\dots,a_N$. If they are linearly independent, there is a common zero $q$ of the $a_i$; take $\varphi_t=q+e^t(\varphi_0-q)$, for which $a_i\circ\varphi_t=e^ta_i\circ\varphi_0$.
(The velocity $\varphi_0-q$ is not zero since $\varphi_0$ is not constant.) If they are dependent, then as $N\le d$ they do not span the dual space, and there is $v\ne0$ with $\alpha_i(v)=0$ for all $i$; take $\varphi_t=\varphi_0+tv$. $\square$

By Rademacher's theorem $\Psi$ is differentiable outside a null set, whose image under the locally Lipschitz map $\Psi$ between spaces of the same dimension $nN$ is null. By the area formula the image of the set where $\Psi$ is differentiable with singular derivative is also null. By the Claim $\Psi(\Phi)$ is null, contradicting $\Psi(\Phi)\supseteq L(O)$. $\square$

*Consequence.* $D(d)\ge nN$ means $d\ge\frac{nN-1}{n+1}+\frac n2$, i.e. $d\ge\beta(n,r)$. For $N=d=\frac{n(n+1)}2-1$ one computes $D(d)=n\,d=nN$, so $\beta=d$ and $N\le d$; and $N\ge n+1$ for $n\ge3$. So $\xi^{s,f}(n,N-1)>\beta(n,N-1)$.

*For $n=3$:* $D(d)=4d-5\ge3N$ gives $d\ge\lceil(3N+5)/4\rceil=\lceil(3r+8)/4\rceil$. For $N=5$ this is $5$, and $D(5)=15=3N$, $N\le d$; so $\xi^{s,f}(3,4)\ge6$. The lower bounds in Theorem 1 are proved.

## 3. Two lemmas on quadratic forms ($n=3$)

Let $a_1,\dots,a_N\in\mathbb R^3$ be positive multiples of $u_1,\dots,u_N$ for some $u\in\mathcal U$. For a positive definite symmetric matrix $M$ let
$$\mathcal T_M=\{t=(t_1,\dots,t_N)\in(\mathbb R^3)^N:\ \textstyle\sum_ia_it_i^{\mathsf T}=M\},$$
an affine space, not empty since the $a_i$ span. "Generic" means: outside a semialgebraic subset of smaller dimension.

**Lemma 3.** *Let $N\ge6$ and let $\{1,\dots,N\}=B_1\sqcup\dots\sqcup B_R$ be a partition into $R\ge6$ blocks. For generic $t\in\mathcal T_I$ the quadratic forms $q_r(y)=\sum_{i\in B_r}(a_i\cdot y)(t_i\cdot y)$, $r=1..R$, span the $6$-dimensional space of all quadratic forms on $\mathbb R^3$.*

*Proof.* Write $r(i)$ for the block of $i$. The $q_r$ do not span iff there is a symmetric $S\ne0$ with $E_r(t):=\sum_{i\in B_r}a_i^{\mathsf T}St_i=0$ for all $r$. For given $S$ let $\operatorname{Bad}(S)$ be the affine subspace of $\mathcal T_I$ of these $t$. The direction space of $\mathcal T_I$ is
$\{k:\sum a_ik_i^{\mathsf T}=0\}$, whose annihilator consists of the tuples $(Ca_i)_i$, $C\in\mathbb R^{3\times3}$. Hence $\sum_rx_rE_r$ is constant on $\mathcal T_I$ iff $x\in X(S)$, where
$$X(S)=\{x\in\mathbb R^R:\ \exists C\in\mathbb R^{3\times3}\ \ Ca_i=x_{r(i)}Sa_i\ \forall i\}.$$
$C=C_x$ is determined by $x$, as the $a_i$ span, and the constant is $\sum_i(C_xa_i)\cdot t_i=\operatorname{tr}(C_x\sum_i a_it_i^{\mathsf T})=\operatorname{tr}C_x$. So: *if $\operatorname{Bad}(S)\neq\emptyset$, then $\operatorname{tr}C_x=0$ for all $x\in X(S)$, and $\operatorname{Bad}(S)$ has codimension $R-\dim X(S)$ in $\mathcal T_I$.*
Let $\Sigma_c$ be the set of classes $[S]$ in the projective space of symmetric matrices with $\operatorname{Bad}(S)\ne\emptyset$, $\dim X(S)=c$. The set of bad $t$ has dimension at most $\max_c(\dim\Sigma_c+\dim\mathcal T_I-R+c)$, so it suffices to show
$$\dim\Sigma_c<R-c\quad\text{for all }c. \tag{1}$$
Taking $x=(1,\dots,1)$, $C=S$ we see that $\operatorname{tr}S=0$ on $\Sigma_c$. So $S$ is indefinite and has rank 3 or 2.

*Rank 3.* Here $C'_x=S^{-1}C_x$ has the $a_i$ as eigenvectors with real eigenvalues $x_{r(i)}$; $X(S)=X_0$ does not depend on $S$, and $x\mapsto C'_x$ is injective. The condition $\operatorname{tr}(SC'_x)=0$ for $x\in X_0$ consists of $c$ independent linear conditions on the symmetric matrix $S$: if the symmetric part of $C'_x$ is $0$, then $C'_x$ is
antisymmetric and diagonalisable over $\mathbb R$, so $C'_x=0$ and $x=0$. Hence $\dim\Sigma_c\le6-c-1<R-c$ on this part.

*Rank 2.* Let $w$ span $\ker S$ and $W=\mathbb Rw$. As $\operatorname{tr}S=0$, up to a factor $S=ab^{\mathsf T}+ba^{\mathsf T}$ with $a,b\in w^\perp$, $a\perp b$, $a,b\neq0$. These $[S]$ form a 3-dimensional family, 1-dimensional for fixed $W$. For $x\in X(S)$ all $C_xa_i\in w^\perp$, so
$C_x=ac_1^{\mathsf T}+bc_2^{\mathsf T}$ with $c_1,c_2\in\mathbb R^3$, and $C_xa_i=x_{r(i)}Sa_i$ says $c_1\cdot a_i=x_{r(i)}\,b\cdot a_i$, $c_2\cdot a_i=x_{r(i)}\,a\cdot a_i$. Consequently the quadratic form
$$Q_C(z)=(c_1\cdot z)(a\cdot z)-(c_2\cdot z)(b\cdot z)$$
vanishes at all $a_i$; it also vanishes at $w$. If $Q_C=0$ then $c_1=\tau b$, $c_2=\tau a$, a one-dimensional space.

(i) *No $a_i$ lies in $W$.* Then $Sa_i\ne0$ for all $i$, $C_x$ determines $x$, and $c\le1+h(w)$, where $h(w)$ is the dimension of the space $\mathcal V_w$ of the quadratic forms vanishing at $w$ and at all $a_i$. Let $\mathcal V\supseteq\mathcal V_w$ be the space of forms vanishing at all $a_i$, and let $p$ be the number of distinct points $[a_i]$ of the projective plane.
These points are not collinear, and a point $[a_i]$ comes from at most two indices, so $N\le2p$.

 If $p\ge4$, four of the points, not all collinear, impose independent conditions on conics (for each of them there is a pair of lines through the other three which avoids it), so $\dim\mathcal V\le2$. If $h(w)=2$, then $\dim\mathcal V=2$ and $[w]$ is a common zero of two non-proportional conics; these common zeros form a set of dimension at most 1, so this part of $\Sigma_c$ has dimension at most
 $1+1=2$, and $c\le3$, so $R-c\ge3$. If $h(w)\le1$, then $c\le2$, $R-c\ge4$, and the dimension is at most 3. So (1) holds.

 If $p=3$, then $N=6=R$, all blocks are single, and the $a_i$ are multiples of the vectors $g_1,g_2,g_3$ of a basis, each $g_j$ and its negative direction occurring once. $X(S)$ consists of the $x$ which are equal on opposite indices: $C_x=\sum_jx_j\,Sg_jg_j^{*\mathsf T}$ with the dual basis $g_j^*$. So $c=3$ and $\operatorname{tr}(S\,g_jg_j^{*\mathsf T})=0$ for $j=1,2,3$. These three linear conditions on $S$ are independent
 (as in the case of rank 3, since $\sum y_jg_jg_j^{*\mathsf T}$ has the real eigenvalues $y_j$). So the dimension is at most $6-3-1=2<3=R-c$.

(ii) *Some $a_i$ lies in $W$.* Then $[w]$ is one of finitely many points and this part has dimension at most $1$. At most two indices have $a_i\in W$, so at most two blocks are contained in $\{i:a_i\in W\}$; these contribute at most 2 to $c$. We have $C_xw=0$, so $C_x$ and $S$ induce maps $\bar C_x,\bar S:\mathbb R^3/W\to w^\perp$, $\bar S$ is bijective, and $\bar S^{-1}\bar C_x$ has the images of all
$a_i\notin W$ as eigenvectors. These images span the plane $\mathbb R^3/W$, so such maps form a space of dimension at most 2 (they are simultaneously diagonal). So $c\le4$ and $R-c\ge2>1$. $\square$

**Lemma 4.** *Let $N\ge4$. There is a unit vector $\nu$ such that, with $F=\nu^\perp$ and $M=I-\frac12\nu\nu^{\mathsf T}$, for generic $t\in\mathcal T_M$ the restrictions to $F$ of the forms $q_i(y)=(a_i\cdot y)(t_i\cdot y)$, $i=1..N$, span the $3$-dimensional space of quadratic forms on $F$.*

*Proof.* The condition on $t$ fails on an algebraic subset of $\mathcal T_M$, so one good $t$ suffices. Let $a_1,a_2,a_3$ be linearly independent, with dual basis $b_1,b_2,b_3$, and $g_j(y)=(a_j\cdot y)(b_j\cdot y)$. The $g_j$ are linearly independent because $g_j(b_k)=\delta_{jk}|b_j|^2$, and $g_1+g_2+g_3=|y|^2$. If the restrictions $g_j|_{\nu^\perp}$ are linearly dependent, some nonzero
$\sum c_jg_j$ is divisible by $\nu\cdot y$ and so has rank at most 2. The $[c]\in\mathbb P^2$ for which $\sum c_jg_j$ has rank at most 2 form a proper algebraic subset, as $(1,1,1)$ is not in it; it has dimension at most 1, and each of its members is divisible by at most two linear forms up to factors. So the bad $[\nu]$ form a set of dimension at most 1 in $\mathbb P^2$. Take a good $\nu$, and
$t_j=Mb_j$ for $j\le3$, $t_i=0$ for $i>3$. Then $\sum a_it_i^{\mathsf T}=\sum a_jb_j^{\mathsf T}M=M$, and for $y\in F$ we have $t_j\cdot y=b_j\cdot My=b_j\cdot y$, so $q_j|_F=g_j|_F$. $\square$

## 4. Charts

Let $n=3$ and
$$k=0\ \ (4\le N\le8),\qquad k=\lfloor(N-5)/4\rfloor\ge1\ \ (N\ge9);\qquad \epsilon=1\ (N=4,5),\quad\epsilon=0\ (N\ge6);\qquad d=N-k+\epsilon .$$
So $d=5,6$ for $N=4,5$, and $d=N-\lfloor(N-5)/4\rfloor=\lceil(3N+5)/4\rceil$ for $N\ge6$. We construct a $d$-dimensional body; this proves Theorem 1.

**Lemma 5 (needed for $k\ge1$).** *Let $N\ge7$, $u\in\mathcal U$. There is a set $H$ of at most four indices such that the $\hat u_i$, $i\in H$, are linearly independent and $e=\sum_{i\in H}h_i\hat u_i$ with all $h_i\ne0$, not all of the same sign.*

*Proof.* Take any four affinely independent $u_i$, write $e$ as a combination of their $\hat u_i$, and drop the zero coefficients. The sum of the coefficients is 1. If a coefficient is negative we are done. Otherwise $0$ is in the relative interior of a simplex with vertex set $A\subset\{u_i\}$, $|A|\in\{2,3,4\}$ ($|A|\ne1$ as $u_i\neq0$): $e=\sum_{a\in A}h_a\hat a$, $h_a>0$. We use
**exchange**: if $\hat x=\sum_{a\in A}\beta_a\hat a+c\hat y$ (with $c=0$ allowed), where the $\hat a$ (and $\hat y$, if $c\neq0$) are linearly independent, and $\beta_a\ne0$, then substituting for $\hat a$ gives a representation of $e$ with coefficient $h_a/\beta_a$ at $x$ and $-ch_a/\beta_a$ at $y$, and the points used are still affinely independent. We are done if $\beta_a<0$ or $c>0$ (drop zero coefficients).

*$|A|=4$.* Let $x$ be another vertex. As $x\notin\operatorname{conv}A$, some barycentric coordinate $\beta_a$ of $x$ is negative.

*$|A|=3$.* $L=\operatorname{span}A$ is a plane. If another vertex $x$ is in $L$, argue as before. Otherwise at least $N-3\ge4$ vertices are off $L$, and two of them, $x,y$, are on the same side. So $\hat x=c\hat y+\sum\beta_a\hat a$ with $c>0$. Not all $\beta_a$ are $0$, since $\hat x=c\hat y$ implies $x=y$.

*$|A|=2$.* $L=\operatorname{span}A$ is a line; it contains no other vertices. The images in the plane $\mathbb R^3/L$ of the other $N-2\ge5$ vertices are nonzero and positively span it. If two images are positive multiples of each other, $\hat x=c\hat y+\sum\beta_a\hat a$ with $c>0$, and we are done as before. Otherwise there are at least five different directions, and then some three of the images satisfy a
relation with positive coefficients in which any two are independent: a minimal positively spanning subset has three elements, or it consists of the directions $\pm p,\pm q$, and then a fifth direction, say between $p$ and $q$, forms such a triple with $-p$ and $-q$. So $c_1x_1+c_2x_2+c_3x_3=\eta a$ with $c_i>0$, $\eta\ge0$ and $a\in A$ (the two elements of $A$ are on opposite rays of $L$).
If $\eta=0$, then $0$ is in the relative interior of the triangle $x_1x_2x_3$ (three vertices are not collinear), and we are in the case $|A|=3$. If $\eta>0$, then $\sigma=c_1+c_2+c_3-\eta\neq0$, because otherwise $a$ is a convex combination of the $x_i$. The relation is the only one between $x_1,x_2,x_3,a$, up to a factor, so these points are affinely independent, and $e=\sum\frac{c_i}\sigma\hat x_i-\frac\eta\sigma\hat a$. $\square$

**Types.** For $k=0$ there is only one type, $Z=\mathcal U$. For $k\ge1$ a type $\mathfrak z$ consists of

* $H$ as in Lemma 5 with signs $\eta_i=\operatorname{sgn}h_i$, and a 4-element set $\hat H\supseteq H$;
* an index $o\notin\hat H$ and disjoint 4-element sets $J_1,\dots,J_{k-1}$ in the complement of $\hat H\cup\{o\}$; there remain $N-4-1-4(k-1)=N-4k-1\ge4$ indices;
* for $j<k$ a set $I_j\subset\{o\}\cup J_j$ with signs $\epsilon^j_i=\pm1$ ($i\in I_j$).

$Z_{\mathfrak z}\subset\mathcal U$ is the set of $u$ for which $H$, $\eta$ are as in Lemma 5 and, for each $j$, $\{\hat u_i:i\in I_j\}$ is a minimal linearly dependent set with a relation $\sum_{I_j}c^j_i\hat u_i=0$, $\operatorname{sgn}c^j_i=\epsilon^j_i$. There are finitely many types, and every $u\in\mathcal U$ belongs to some $Z_{\mathfrak z}$, since the five vectors $\hat u_i\in\mathbb R^4$,
$i\in\{o\}\cup J_j$, are dependent. As $\hat u_o\ne0$, $I_j$ meets $J_j$. Normalise $c^j_{o}=1$ if $o\in I_j$, and $|c^j_{i}|=1$ at one fixed $i\in I_j$ otherwise. On $Z_{\mathfrak z}$ the numbers $h_i=h_i(u)$ and $c^j_i=c^j_i(u)$ are continuous (coefficients with respect to linearly independent vectors). In the case $\epsilon^j_o=-1$ change the signs of $\epsilon^j$, $c^j$.

*Weights.* Define $\lambda^*_i(u)=|h_i(u)|$ for $i\in H$, $|c^j_i(u)|$ for $i\in I_j$, and $1$ for the other $i$. This is consistent ($\lambda^*_o=1$).

*Blocks.* $\hat H$ is a block; $\{o\}$ together with all $I_j$ containing $o$ is a block; each $I_j$ not containing $o$ is a block; every other index is a block. For $k\ge1$ there are at least $1+1+4=6$ blocks. For $k=0$ all blocks are single and $\lambda^*=1$. For $s\in\mathbb R^{\text{blocks}}_{>0}$, with $s=1$ at the block $\hat H$ if $k\ge1$, let $\lambda_i=\lambda_i(u,s)=s_{r(i)}\lambda^*_i(u)$. Then
$$\sum_{i\in I_j}\epsilon^j_i\lambda_i\hat u_i=0\ (j<k),\qquad\sum_{i\in H}\eta_i\lambda_i\hat u_i=e\ (\text{if }k\ge1). \tag{2}$$

*The affine space.* Let $\mathbb A\subset\mathbb R^N$ be given by $\sum_{I_j}\epsilon^j_iz_i=0$ ($j<k$) and $\sum_H\eta_iz_i=1$ if $k\ge1$; $\mathbb A=\mathbb R^N$ if $k=0$. The $k$ equations are independent, since the $j$-th involves $J_j$ and the last one only $H$. Let $\Lambda$ be the direction space of $\mathbb A$; $\dim\Lambda=N-k$. By (2) the affine map
$\psi(w)=(\lambda_i(1-u_i\cdot w))_i$ takes values in $\mathbb A$, for $u\in Z_{\mathfrak z}$. Its linear part is $-A$, where $A=A(u,s):\mathbb R^3\to\Lambda$, $Ay=(\lambda_iu_i\cdot y)_i$.

**Choice of the metric.** Fix a type and $u^0\in Z_{\mathfrak z}$; put $a_i=\lambda^*_i(u^0)u^0_i$, $A_0y=(a_i\cdot y)_i$. For $\epsilon=0$ let $M=I$; for $\epsilon=1$ let $\nu,F,M=I-\frac12\nu\nu^{\mathsf T}$ be as in Lemma 4.

**Lemma 6.** *There are $t\in\mathcal T_M$ for which the conclusion of Lemma 3 ($\epsilon=0$, with the blocks above), respectively Lemma 4 ($\epsilon=1$), holds, and a vector $z^0\in\Lambda$ with all coordinates positive and $\sum_iz^0_it_i=0$.*

*Proof.* For $t\in\mathcal T_M$ let $\tau_t:\Lambda\to\mathbb R^3$, $\tau_t(x)=\sum x_it_i$. Then $\tau_tA_0=\sum_it_ia_i^{\mathsf T}=M$, so $\tau_t$ is onto and its kernel depends continuously on $t$. Hence the $t\in\mathcal T_M$ for which $\ker\tau_t$ contains a positive vector form an open set. By Lemmas 3 and 4 it suffices that this set is not empty.

$\Lambda$ contains a positive vector $z$: for $k=0$ clear; for $k\ge1$ take $z_i=\lambda_i^*(u^0)$ for $i\notin H$, which satisfies the equations for $j<k$ because the first coordinate of (2) is $\sum_{I_j}\epsilon^j_i\lambda_i^*=0$; and as $\eta$ takes both signs there are positive $z_i$ ($i\in H$) with $\sum_H\eta_iz_i=0$. Positive vectors are not in the image of $A_0$, since $\sum\kappa'_ia_i=0$ with some
$\kappa_i'>0$. So there is a linear map $\Lambda\to\mathbb R^3$ with $A_0y\mapsto My$ and $z\mapsto0$. Extend it to $\mathbb R^N$ and write it as $x\mapsto\sum x_it_i$; then $t\in\mathcal T_M$. $\square$

Fix $t$, $z^0$ as in Lemma 6 and $\tau=\tau_t$. We have $\Lambda=\operatorname{im}A_0\oplus\ker\tau$. Choose an inner product on $\ker\tau\ni z^0$ and let $G$ be the inner product on $\Lambda$ for which $\operatorname{im}A_0\perp\ker\tau$, which is the chosen one on $\ker\tau$, and for which $G(A_0y,A_0y')=y^{\mathsf T}My'$. Then
$$G(x,A_0y)=\tau(x)\cdot y\qquad(x\in\Lambda,\ y\in\mathbb R^3). \tag{3}$$
Let $\pi(x)=G(x,z^0)/G(z^0,z^0)$ and, for $\theta\in[0,1]$, let $G_\theta(x,x')=G(x-\pi(x)z^0,x'-\pi(x')z^0)+\theta\pi(x)\pi(x')$. For $\theta>0$ this is an inner product. Since $z^0\perp\operatorname{im}A_0$, $\pi A_0=0$.

**The conformality equation.** For $u\in Z_{\mathfrak z}$, $s$ as above, $b\in\mathbb R^3$ ($b$ is absent if $\epsilon=0$) and $c>0$ consider the affine map
$$\varphi(w)=(\psi(w),\,b\cdot w)\in\mathbb A\times\mathbb R^\epsilon .$$
It multiplies all distances by $\sqrt c$, for the metric $G_\theta\oplus|\cdot|^2$ on $\Lambda\times\mathbb R^\epsilon$, iff
$$\mathcal F(\theta,u;s,b,c):=A(u,s)^{\mathsf T}G_\theta A(u,s)+\epsilon\,bb^{\mathsf T}-cI=0 \tag{4}$$
in the 6-dimensional space of symmetric matrices. $\mathcal F$ is polynomial in $(s,b,c)$ with coefficients continuous in $(\theta,u)\in[0,1]\times Z_{\mathfrak z}$. At $u=u^0$, $s=1$, $c=1$, $b=b^0:=\nu/\sqrt2$ it vanishes for every $\theta$, as $A_0^{\mathsf T}G_\theta A_0=M$. Its derivative with respect to $(s,b,c)$ at this point, in the direction $(x,\dot b,\dot c)$ and evaluated as a quadratic form at $y$, is
$$2G_\theta\big((x_{r(i)}a_i\cdot y)_i,\,A_0y\big)+2\epsilon(b^0\cdot y)(\dot b\cdot y)-\dot c|y|^2=2\sum_rx_rq_r(y)+\sqrt2\,\epsilon(\nu\cdot y)(\dot b\cdot y)-\dot c|y|^2 ,$$
by (3) and $\pi A_0=0$ (the vector $(x_{r(i)}a_i\cdot y)_i$ is in $\Lambda$, being a derivative of $A(u^0,s)y$). It does not depend on $\theta$, and **it is onto the space of quadratic forms**:

* $\epsilon=0$, $k=0$: the $q_r$ span by Lemma 3.
* $k\ge1$: here $x=0$ at the block $\hat H$. But $\sum_rq_r(y)=\sum_i(a_i\cdot y)(t_i\cdot y)=|y|^2$, so the $q_r$ of the other blocks together with $|y|^2$ span the same space as all $q_r$.
* $\epsilon=1$: the forms $(\nu\cdot y)(\dot b\cdot y)$ are all the forms vanishing on $F=\nu^\perp$, and the $q_i|_F$ span by Lemma 4.

Restrict $(s,b,c)$ to a 6-dimensional affine subspace on which the derivative is bijective. By the implicit function theorem (with $(\theta,u)$ as a parameter in a topological space) and compactness of $[0,1]$ there is a neighbourhood $W$ of $u^0$ in $Z_{\mathfrak z}$ such that for all $\theta\in[0,1]$ and $u\in W$ equation (4) has a solution $(s,b,c)$ as close to $(1,b^0,1)$ as we want; in particular $s>0$, $c>0$.

**The polyhedra.** For $0<\theta\le1$ let $\Pi^\theta=\{(z,\zeta)\in\mathbb A\times\mathbb R^\epsilon:z_i\ge0\ \forall i\}$ with the metric $G_\theta\oplus|\cdot|^2$ and the origin at the point $z=\lambda^*(u^0)$, $\zeta=0$. This is a polyhedron in a Euclidean space of dimension $N-k+\epsilon=d$, with $0$ in its interior. For $u\in W$ and a solution of (4),
$$\varphi^{-1}(\Pi^\theta)=\{w:\lambda_i(1-u_i\cdot w)\ge0\ \forall i\}=Q_u ,$$
and $\varphi(0)=(\lambda,0)$ is an interior point of $\Pi^\theta$. Since $G_\theta(x,x)\le G(x,x)+\pi(x)^2$, we can choose $W$ (with compact closure in $\mathcal U$) and $R$, independent of $\theta$, with $\varphi(Q_u)\subset B(0,R)$. We have shown:

> (5) *For all $\theta\in(0,1]$ and $u\in W$, $Q_u$ is similar to a section $E\cap\Pi^\theta\subset B(0,R)$, where $E$ meets $\operatorname{int}\Pi^\theta\cap B(0,R)$.*

*Normals.* For $x\in\Lambda$, $x_i=\pi(x)z^0_i+\ell_i(x-\pi(x)z^0)$ with a linear form $\ell_i$ on $(z^0)^{\perp_G}$. In orthonormal coordinates of $G_\theta\oplus|\cdot|^2$ with first coordinate $\sqrt\theta\,\pi$, the form $-x_i$ is represented by a vector $-(z^0_i/\sqrt\theta,\ \ell_i,\ 0)$ in which $\ell_i$ does not depend on $\theta$. As $z_i^0>0$, the $N$ unit outer normals of $\Pi^\theta$ converge to $f=(-1,0,\dots,0)$ as $\theta\to0$.

## 5. Gluing, end of the proof of Theorem 1

**Lemma 7** (Lemma 5 of kleek22-sim). *Let $p_1,p_2,\dots$ be distinct points of the unit sphere of $\mathbb R^d$ with $D_s=\inf_{t\ne s}|p_s-p_t|>0$ for each $s$. Let $\Pi_s=\{x:a_{s,i}\cdot x\le b_{s,i}\ \forall i\}$ (finitely many $i$), $|a_{s,i}|=1$, $b_{s,i}\ge0$, $|a_{s,i}-f|\le D_s^2/8$ with a unit vector $f$, and let $K_s\subset\Pi_s$ be compact.
Then there are similarities $T_s$ such that $K=\overline{\operatorname{conv}}\bigcup T_s(K_s)$ is bounded and $T_s(K_s)\subset K\subset T_s(\Pi_s)$ for all $s$.*

*Proof.* Let $\delta_t=D_t^2/8\le\frac12$, $O_s$ orthogonal with $O_sf=p_s$, $T_s(x)=p_s+\rho_sO_sx$ with $\rho_s>0$ so small that $T_s(K_s)\subset B(p_s,\delta_s)$. For $t\ne s$ and $x\in B(p_t,\delta_t)$, $p_s\cdot(p_s-x)\ge\frac12|p_s-p_t|^2-\delta_t\ge\frac38D_s^2$ (as $D_t\le|p_s-p_t|$), and $|x-p_s|\le3$, so
$O_sa_{s,i}\cdot(x-p_s)\le-\frac38D_s^2+\frac38D_s^2=0\le\rho_sb_{s,i}$. So $T_t(K_t)\subset T_s(\Pi_s)$, which is closed and convex. $\square$

Each $Z_{\mathfrak z}$ is a separable metric space, so countably many of the sets $W$ cover it; as there are finitely many types, countably many sets $W_1,W_2,\dots$, with radii $R_s$ and families $\Pi_s^\theta$, cover $\mathcal U$. Choose distinct points $p_s$ on the unit sphere of $\mathbb R^d$ converging to a point different from all of them; then all $D_s>0$. *Then* choose $\theta_s\in(0,1]$ so small that, after an identification of the
Euclidean space of $\Pi_s:=\Pi_s^{\theta_s}$ with $\mathbb R^d$ taking all the limit normals to the same $f$, the unit normals of $\Pi_s$ are within $D_s^2/8$ of $f$. The sets $W_s$ and the $R_s$ do not depend on $\theta_s$. Let $K_s=\Pi_s\cap\overline{B(0,R_s)}$ and take $K$ from Lemma 7. $K$ is a convex body in $\mathbb R^d$.

Let $P$ be a 3-polytope with $N$ facets, a translate of $Q_u$, $u\in W_s$. By (5) $Q_u$ is similar to $E\cap\Pi_s\subset K_s$. As $T_s(K_s)\subset K\subset T_s(\Pi_s)$, we get $T_s(E)\cap K=T_s(E\cap\Pi_s)$, similar to $P$; and $T_s(E)$ meets $T_s(\operatorname{int}K_s)\subset\operatorname{int}K$. So $\xi^{s,f}(3,N-1)\le d$. With Section 2 this proves Theorem 1. $\blacksquare$

(For $N=5$ the upper bound 6 is also $S^f(3,4)=6$ from kleek22-sim.)

## 6. Where an error is most likely, and what was checked

1. **Lemma 3** (genericity of $t$ for *every* degenerate configuration: cubes, prisms, pyramids, many normals in a plane). The tight places are rank 2 with $p=3$ (parallelepipeds) and the count $\dim\Sigma_c<R-c$ when the $[a_i]$ lie on a pencil of conics.
2. **Section 2, the Claim**: that the derivative of the gauge equals that of the supporting half-spaces, although $K$ is an arbitrary body and the supporting hyperplanes may vary with $\varphi$. Only differentiability at the single point $\varphi_0$ is used. Differentiability holds almost everywhere in $\mathcal C^\circ$, and $\Phi$ itself need not be measurable.
3. **Order of choices**: $W_s$, $R_s$ must not depend on $\theta_s$; and the use of strata $Z_{\mathfrak z}$ which are not open, so that the implicit function theorem is applied with a parameter in a topological space.
4. **Lemma 5**: without a coefficient of the opposite sign the polyhedron $\Pi$ would have no recession direction with all $z^0_i>0$, and the gluing would fail.

Tests (not part of the proof): `python3 check_bodies.py all` (numpy, scipy, python-flint; about a minute).

* **A** (exact ranks): derivative of (flat) $\mapsto$ (polar tuple) for a corner with $N$ facets in $\mathbb R^d$. Tetrahedra, $d=5$: rank 12 of 12 for a regular, a needle-like, a very flat and a long-edged tetrahedron. $N=5$, $d=5$: rank 14 of 15 for all shapes tried, as Section 2 predicts; $d=6$: 15. $N=6,\dots,9$ in the dimension of Theorem 1: full rank.
* **B** (exact): the blocks of Section 4 are computed for random polytopes, prisms, skew prisms, pyramids, antiprisms and the cube, $N=6,\dots,14,17,18$; relations (2) are verified, and the forms $q_r$ have rank 6 for random $t$.
* **C** (floating point): equation (4) is solved for perturbed polytopes, $N=4,\dots,14$, for $\theta=1,10^{-3},10^{-6}$. No failures; the copies are similar up to $10^{-10}$; the parameters stay close to the base values for all $\theta$, and the spread of the normals tends to 0.

The infinite gluing and the lower bound were not tested by computer.

## 7. What is open for $n\ge4$ (remarks, not proved)

Write $\sigma=n(n+1)/2$. A chart of the kind used here with $N$ facets in $\mathbb R^d$, $d=N+\epsilon\geq N$, has a group of dimension $1+\epsilon(\epsilon+1)/2$ of motions of the flat which do not change the section (dilation, translations and rotations in the $\epsilon$-dimensional lineality space). So countably many such charts need $D(d)-nN\ge1+\epsilon(\epsilon+1)/2$, equivalently $N\ge f(f+1)/2$ with $f=n-\epsilon$. For general convex bodies Theorem 2
gives only $D(d)-nN\ge1$ when $N\le d$. The two conditions agree for $n=3$. They differ, for instance, for 4-simplices: charts need $d=7$, while Theorem 2 allows $d=6$, where $D(6)-nN=1$. A gap also occurs for $n=6$, $N=8,9$, in $d=10,11$. The flats used by a body could then form a set of fractional dimension, for which the area formula says nothing; whether this helps is the
question to be decided. For $N\ge\sigma+n$ charts of the type of Section 4 have enough parameters in dimension $\beta(n,r)$, but the analogue of Lemma 3 with single blocks fails for some degenerate polytopes: if all but 4 of the facet normals lie in an $(n-3)$-dimensional subspace (e.g. a polygon with many sides times a tetrahedron, $n=5$), the forms $q_r$ restricted to the orthogonal complement span at most a 4-dimensional
space instead of 6. Such strata need charts adapted to them.

## 8. Literature searched (December 2026)

OpenAlex (searches; titles of the works citing Klee 1960, Lindenstrauss 1966, Shephard 1964 and Melzak 1959, at most 100 per paper), Crossref, zbMATH Open, the arXiv API, and general web searches, including one restricted to hexagonmath.org and zenodo.org. Nothing on $\xi^{s,f}(n,r)$ for $n\ge3$ was found beyond Klee's bounds and the draft kleek22-sim. The older sources (K22 with Grünbaum's comments, Klee 1960,
Shephard 1964, Melzak 1959, Naumann 1956) were read by the authors and referee of kleek22-sim, not again here. Not read: J. Lindenstrauss, *Notes on Klee's paper "Polyhedral sections of convex bodies"* (Israel J. Math. 4 (1966) 235–242). Priority is therefore provisional.

---

## Remarks added after the review

An independent AI referee found **no gap** and asks for no mathematical change ([report](../kleek22-bodies-review/REPORT.md)):
Theorem 2 correct; ξ^{s,f}(3,3) = 5 correct; Theorem 1 for general r correct; ξ^{s,f}(3,4) = 6 correct. This is not
human peer review.

1. **What Klee listed.** Klee does not single out ξ^{s,f}(3,3) as an undecided value. In K22 the similarity values he
   calls unknown are ξ^{s,f}(2,3), S^f(2,2) and S^v(3,3) (settled in [kleek22-sim](../kleek22-sim/PROOF.md)). His
   general bound gives only 4 ≤ ξ^{s,f}(3,3) ≤ 128; the interval {5, 6} comes from kleek22-sim, Section 6. So Theorem 1
   answers an instance of Klee's general question, not a value he singled out.
2. **Lower bound.** Rederived by the referee before reading the proof. The count is similar embeddings, D(d), against
   polytopes in Rⁿ, nN, with nothing quotiented on either side. The section map (gauges in nN fixed directions) is
   locally Lipschitz on an open set of embeddings whether or not the section is a polytope, so Rademacher's theorem
   applies. A second argument for the Claim: along the dilation or translation, in both time directions, the section
   stays inside the fixed supporting half-spaces, so every gauge has a minimum there. Corners and flat pieces of the
   body affect only a null set of embeddings. For n = 3, (N, d) = (5, 5) is the only borderline case.
3. **Upper bound.** Lemmas 3–7, the coverage by strata, the uniformity in θ and the order of choices were checked by
   hand. Lemma 3 is tight but strict in the critical cases (parallelepipeds, conic pencils, exactly 6 blocks at
   N = 9, 13, …).
4. **Referee's computations** (`referee_test.py`; tests, not proofs). Lemma 3: 1400 exact ranks on 35 adversarial
   configurations, all equal to 6. Derivative ranks: 12 of 12 for six tetrahedron shapes in d = 5; 14 of 15 for N = 5,
   d = 5 (as Theorem 2 predicts) and 15 in d = 6; full rank for N = 6–12 in the claimed dimension. Gluing (floating
   point): charts for 6 base tetrahedra glued into one 5-dimensional hull of 360 points; 90 perturbed tetrahedral
   sections recomputed from the hull by linear programming, relative error 7·10⁻¹¹, similar to the targets to 3·10⁻¹⁵;
   the same for (N, d) = (5,6), (6,6), (9,8). The coordinating session reran this script.
5. **Optional edits (not made here).** The sentence in Section 0 that β "was expected to be the exact value" has no
   source in Klee or in kleek22-sim and should be dropped or attributed. State that the theorem concerns proper
   sections only. Drop the redundant sign change for ε_o in Section 4. Possibly cite Feldman, arXiv:2609.26129
   (approximate universality of hyperplane sections; no overlap).
6. **Priority.** Nothing found that determines ξ^{s,f}(3,3) or any case with n ≥ 3. Not reached: J. Lindenstrauss,
   *Notes on Klee's paper "Polyhedral sections of convex bodies"* (1966).
