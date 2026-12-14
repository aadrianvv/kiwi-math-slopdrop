# Sharp wet-part variance bounds for arbitrary three-dimensional random polytopes

Research draft. Proposed proof, pending independent review.

Let $K\subset\mathbb R^3$ be a convex body of volume one, and $K_n$ the convex hull of $n$ independent uniform points of $K$. Write $\Pi_n$ for the analogous hull of a Poisson sample of mean $n$. For a convex body $L$, let $v_L(x)$ be the least volume of a cap of $L$ containing $x$, where a cap means intersection with a closed halfspace. Use **absolute** volumes in the dimension of $L$, and write
$$
 w_L(t)=|\{x\in L:v_L(x)\le t\}|.
$$

**Theorem.** For $P=K_n$ or $\Pi_n$, uniformly over all such bodies $K$ and all sufficiently large $n$,
$$
 \boxed{\quad
 \operatorname{Var}|P|\asymp n^{-1}w_K(1/n),\qquad
 \operatorname{Var} f_j(P)\asymp n\,w_K(1/n)\quad(0\le j\le2).
 \quad}
 \tag{1}
$$
Here $f_j$ counts $j$-faces. The constants and the lower threshold for $n$ are absolute. In particular, $K$ can vary with $n$.

This proves the three-dimensional case of the variance conjecture of [Bárány–Reitzner, *On the variance of random polytopes*, Adv. Math. 225 (2010), p. 1988](https://www.renyi.hu/~barany/cikkek/121.pdf#page=3). Their Theorems 1.3 and 2.1 already supply the lower bounds for the two models, respectively. Their polytope upper estimates use flag counts and they discuss previous smooth-body results. General planar results include [Bárány–Steiger](https://people.cs.rutgers.edu/~steiger/full.pdf) and [Pardon](https://projecteuclid.org/journals/annals-of-probability/volume-39/issue-3/Central-limit-theorems-for-random-polygons-in-an-arbitrary-convex/10.1214/10-AOP568.full). We prove the uniform upper bounds in (1); we make no claim here in higher dimensions or for the separate two-scale conjecture on intersections of covering caps at the end of Bárány–Reitzner §5.

We use two classical wet-part estimates of Bárány–Larman, as recorded in [Bárány, *Random points and lattice points in convex bodies*, Theorem 6.3](https://www.renyi.hu/~barany/cikkek/rsurv.pdf#page=6) and [Corollary 7.3](https://www.renyi.hu/~barany/cikkek/rsurv.pdf#page=9). In dimensions $p=2,3$,
$$
 w_L(u)\lesssim |L|^{1-2/(p+1)}u^{2/(p+1)} .
 \tag{2}
$$
The estimate extends from small relative $u$ to every $u>0$ by the trivial volume bound. For our unit-volume $K$ and sufficiently small $s>0$,
$$
 w_K(\lambda s)\lesssim \lambda^3 w_K(s)\qquad(\lambda\ge1).
 \tag{3}
$$
All implicit constants below are absolute.

## 1. A cap union seen from one point

For $x\in K$ put
$$
 U_t(x)=\bigcup\{C:C\text{ is a cap of }K,\ x\in C,\ |C|\le t\},
 \qquad V_t(x)=|U_t(x)|.
$$
The relation $y\in U_t(x)$ is closed, by compactness of directions and continuity of cap volumes in the cutting hyperplane: for each direction one need only consider the cap cut through whichever of $x,y$ is further from the supporting plane. Put $M_K(x)=K\cap(2x-K)$, the full Macbeath region. If $x$ is interior, this is a centrally symmetric convex body and $|M_K(x)|\le2v_K(x)$, since any cap containing $x$ contains at least half of this region.

**Pointwise estimate.** If $0<v_K(x)\le t$ then
$$
 V_t(x)\lesssim t\big(t/v_K(x)\big)^{1/3}.
 \tag{4}
$$

Translate $x$ to $0$, and apply a linear transformation under which the transformed body $L$ has
$$
 B^3\subset M_L(0)\subset 3B^3
$$
by John's theorem, with $B^p$ the unit Euclidean ball in dimension $p$. In these coordinates $v_L(0)\asymp1$. For the upper bound, the unit vectors $u$ with $10u\in L$ have convex hull not containing $0$. Otherwise, in a representation using at most four of them, one coefficient is at least $1/4$, giving both $10u$ and $-(10/3)u$ in $L$ for that vector, impossible. A halfspace through $0$ avoiding all those directions thus cuts a cap contained in the ball of radius $10$. If the direction set is empty the same volume bound is immediate. The lower bound comes from $B^3$.

Write $T$ for the transformed volume threshold, so $T\asymp t/v_K(x)$ and $T\ge v_L(0)\gtrsim1$. It suffices to prove that the union of the $T$-or-smaller caps of $L$ containing $0$ has volume $O(T^{4/3})$. Work in one of the six coordinate sectors, writing a point as $(y,R)$ with $R\ge0$, $y\in[-R,R]^2$; the others follow by signed permutations. The region $R\le2$ has bounded volume. At $R>2$ let
$$
 B_R=\{z\in[-R,R]^2:(z,R)\in L\}.
$$
Empty or lower-dimensional sections need no area bound. Call $y\in B_R$ eligible if $(y,R)$ is in the cap union.

For each eligible $y$ take a unit vector $u=(u',u_3)$ and an offset $a$ giving a witnessing cap
$$
 L\cap\{\langle u,\cdot\rangle\ge a\},\qquad a\le0,\quad
 \langle u,(y,R)\rangle\ge a,\quad |\text{cap}|\le T.
$$
No passage to offset zero is required. Let $\theta=u'/|u'|$ if $u'\ne0$, and any planar unit vector otherwise. Consider the section cap
$$
 D_y=\{z\in B_R:\langle\theta,z-y\rangle\ge-1\}.
$$
Then
$$
 |D_y+B^2|\lesssim T/R .
 \tag{5}
$$
Indeed points $(z,R)$ with $z\in D_y$ have $u$-coordinate at least $a-1$. The ball $u/2+(1/16)B^3$ is in $L$ and has $u$-coordinates at least $7/16$. For $1/8\le\lambda\le1/4$, mixing $(z,R)$ with a point of this ball with respective coefficients $\lambda,1-\lambda$ gives $u$-coordinate at least
$$
 \lambda(a-1)+(1-\lambda)7/16\ge a.
$$
Restrict the ball to its central horizontal disk. At height $\lambda R+(1-\lambda)u_3/2$ the witnessing cap then contains a translate of
$\lambda D_y+((1-\lambda)/16)B^2$, of area at least a constant times $|D_y+B^2|$. These heights sweep an interval of length comparable to $R$, proving (5).

Set $b=T/R$. If the eligible set is nonempty, (5) gives $b\gtrsim1$, $|D_y|\lesssim b$ and $\operatorname{diam}D_y\le Cb$ with absolute $C$, by thickening a diameter segment. We have two bounds on the area of the eligible set:

* All eligible points are in the planar wet part of $B_R$ at threshold $O(b)$. By (2) and $|B_R|\le4R^2$ their area is $O(R^{2/3}b^{2/3})=O(T^{2/3})$.
* Divide the unit circle into $O(b)$ arcs of diameter at most $1/(4Cb)$, increasing $C$ if needed. In each nonempty bin of eligible points according to their chosen $\theta$, fix a direction $\theta_0$ in that arc and choose a point $y$ whose $\theta_0$-coordinate is within $1/4$ of the infimum in the bin. Then the entire bin is in $D_y$. Otherwise for another point $z$ of the bin put $\Delta=\langle\theta,y-z\rangle>1$, using the normal chosen for $y$. By convexity $y+(z-y)/\Delta$ lies in $D_y$. Hence $|y-z|\le Cb\Delta$ and $\langle\theta_0,y-z\rangle\ge3\Delta/4>1/4$, a contradiction. Thus the area is $O(b^2)$.

Consequently the desired volume in this sector is at most
$$
 O(1)+O\left(\int_0^\infty\min\{T^{2/3},(T/R)^2\}\,dR\right)
 =O(T^{4/3}),
$$
splitting at $R=T^{2/3}$. Undoing the volume change proves (4).

## 2. The square-integrated cap union

For every $t>0$,
$$
 \int_K V_t(x)\,dx\lesssim t w_K(t),\qquad
 \int_K V_t(x)^2\,dx\lesssim t^2 w_K(t).
 \tag{6}
$$
If $y\in U_t(x)$ then $z=(x+y)/2$ is in the same cap and $x\in M_K(z)$. Thus
$$
 V_t(x)\le8\int_{v_K(z)\le t}\mathbf1_{\{x\in M_K(z)\}}\,dz.
 \tag{7}
$$
The first assertion follows by integrating since $|M_K(z)|\le2t$ there.

For any three-dimensional convex body $D$, (2) implies
$$
 \int_D v_D(x)^{-1/3}\,dx\lesssim |D|^{2/3}.
 \tag{8}
$$
Indeed on depths between $2^{-j-1}|D|$ and $2^{-j}|D|$ for $j\ge0$, the contribution is $O(|D|^{2/3}2^{-j/6})$. For $D=M_K(z)$, we have $v_K(x)\ge v_D(x)$ there. By (4) and (8), since $V_t=0$ at depths above $t$,
$$
 \int_{M_K(z)} V_t(x)\,dx\lesssim t^{4/3}|M_K(z)|^{2/3}
 \lesssim t^2\qquad(v_K(z)\le t).
$$
Boundary points can be ignored in volume integrals. Multiply (7) by $V_t(x)$ and integrate to get the second assertion in (6).

## 3. Visible facets

We use the visible-facet strategy of Bárány–Reitzner, but estimate the needed moments using (6) and a barycenter change of variables.

For fixed $x$ and $1\le q\le3$, the measure of ordered $q$-tuples in $K^q$ lying in a common cap of volume at most $t$ with $x$ is at most
$$
 C t^{q-1} V_t(x).
 \tag{9}
$$
For $q=1$ this is the definition. Otherwise first integrate the barycenter $z$ of the tuple, keeping the first $q-1$ points as the other variables (Jacobian $q^3$ for the inverse change). Necessarily $z\in U_t(x)$, and each point $a$ lies in $z+(q-1)(M_K(z)-z)$, since $z-(a-z)/(q-1)$ is the centroid of the other points and $z+(a-z)/(q-1)$ belongs to $[z,a]$. As $|M_K(z)|\le2t$, (9) follows.

Add an independent uniform point $x$ to $K_n$. Almost surely all points are in general position. A visible facet $F$ of $K_n$ is a triangle whose plane has $x$ strictly on the exterior side. Write $C_F$ for the corresponding closed exterior cap of $K$. For $j\ge0$ set $t_j=2^j/n$. Let $H_j$ count visible facets with $|C_F|\in(t_j/2,t_j]$, except that $H_0$ counts all with $|C_F|\le1/n$. We claim
$$
 \mathbb E H_j^2\lesssim (1+nt_j)^6 e^{-c n t_j} w_K(t_j)
 \tag{10}
$$
for some absolute $c>0$ and sufficiently large $n$.

Put $t=t_j$. Expand the square into ordered pairs of defining triples and let $l$ be the size of their overlap. There are at most $C n^{6-l}$ pairs with overlap $l$. Fix $x$ and condition on the $6-l$ defining points. If the pair contributes, the remaining sample must avoid the open exterior caps, and for $j\ge1$ at least one such cap has volume greater than $t/2$. Their exterior sides are determined by $x$ and the defining points. The conditional probability of the required avoidance is therefore at most $e^{-cnt}$, say with $c=1/4$ for $n\ge12$. For $j=0$ the trivial bound one costs at most a constant factor in this estimate.

For $l<3$ apply (9) to the first triple and separately to the $3-l$ fresh points in the second, ignoring the shared points in this second test. The measure of allowable defining points for fixed $x$ is at most
$$
 C t^{4-l}V_t(x)^2 .
$$
By (6) its integral over $x$ is at most $C t^{6-l}w_K(t)$. For $l=3$ there is just one triple, and (9) and the first bound of (6) give $C t^3 w_K(t)$ after integration. Together these estimates prove (10).

The volume gained is bounded by $\sum_j t_j H_j$, since the new volume is covered by the pyramids from $x$ over the visible facets, each lying in its exterior cap. The absolute change of any face count is at most $C\sum_j H_j$. Indeed the old facets lost are precisely the visible ones, and new triangular facets are obtained by joining $x$ to the horizon edges, each incident to a visible facet. Thus the number of new facets is at most three times the number lost. For simplicial three-polytopes $f_1=3f_2/2$ and $f_0=2+f_2/2$. If $x$ is inside the hull there is no change.

By the $L^2$ triangle inequality, (10) and (3),
$$
 \begin{aligned}
 \mathbb E\big(|K_{n+1}|-|K_n|\big)^2 &\lesssim n^{-2}w_K(1/n),\\
 \mathbb E\big(f_i(K_{n+1})-f_i(K_n)\big)^2 &\lesssim w_K(1/n).
 \end{aligned}
 \tag{11}
$$
Indeed after taking square roots and factoring out the target scale, each series is dominated by a constant times
$\sum_{j\ge0} 2^j(1+2^j)^3 e^{-c2^j/2}2^{3j/2}<\infty$.

## 4. Variance

For either functional $F$, the independent-coordinate variance bound of Efron–Stein gives
$$
 \operatorname{Var}F(K_n)
 \le n\,\mathbb E\big(F(K_n)-F(K_{n-1})\big)^2
$$
for the nested sample (use the deletion value as a predictor given the other points). Equations (11) and (3) prove the upper estimates for $K_n$.

For completeness let $N$ be Poisson with mean $n$, independent of an infinite sequence of uniform points, and use $K_N$ for $\Pi_n$. For small sample sizes use ambient three-volume and the usual face counts for lower-dimensional hulls, taking zero for the empty hull; in all cases the absolute values are bounded by $C(1+N)^3$. Put $a=1$ for volume and $a=0$ for a face count. For $\lfloor n/2\rfloor\le m\le 2n$, the $L^2$ triangle inequality and (11) give
$$
 \mathbb E\big(F(K_m)-F(K_n)\big)^2
 \lesssim (m-n)^2 n^{-2a}w_K(1/n),
$$
where (3) and monotonicity compare all the wet-part terms. Hence
$$
 \operatorname{Var}F(K_N)
 \le 2\operatorname{Var}F(K_n)+2\mathbb E\big(F(K_N)-F(K_n)\big)^2
 \lesssim n^{1-2a}w_K(1/n).
$$
Here $\mathbb E(N-n)^2=n$, and the excluded Poisson tails contribute exponentially little by the polynomial bound and the Poisson tail inequality, since $w_K(1/n)\ge1/n$ by taking any cap of that volume. The same reasoning with $\lfloor n\rfloor$ as reference works for noninteger means. This completes the upper bounds in (1).
