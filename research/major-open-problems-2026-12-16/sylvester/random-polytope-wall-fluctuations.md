# Random samples on the boundary of a polytope: flag laws and two limiting regimes

Let $K$ be **any** full-dimensional convex polytope in $\mathbb R^d$, $d\ge3$. Let $\mu$ be a probability on its boundary with density with respect to surface measure bounded above and bounded away from zero. Assume that on each facet the density has a limit at each vertex of that facet, allowing different limits on different facets. Uniform surface measure, normalized, is the main example. Let $Q_n$ be the convex hull of $n$ such independent points, or of a Poisson sample of mean $n$. Write
$$
 \mathbf f=(f_0(Q_n),\ldots,f_{d-1}(Q_n)),\quad
 L=\log n,\quad M=L^{d-2},\quad
 Y_n=n^{d/(d-1)}\operatorname{Vol}_d(K\setminus Q_n).
$$
Use zero face counts for an empty hull. Denote by $F(K)$ the number of complete flags (one face of each dimension from 0 through $d-1$).

**Theorem.** There are a vector $m_d$ with strictly positive entries and a positive semidefinite matrix $V_d$ with strictly positive diagonal and rank **$d-2$**, depending only on $d$, such that in either model
$$
 \frac{\mathbb E\mathbf f}{M}\to F(K)m_d,\qquad
 \frac{\operatorname{Cov}(\mathbf f)}{M}\to F(K)V_d.
 \tag{1}
$$
In addition
$$
 \left(\frac{\mathbf f-\mathbb E\mathbf f}{\sqrt M},Y_n\right)
 \ \Longrightarrow\ (Z,Y)
 \tag{2}
$$
jointly in law and in all polynomial moments. Here $Z$ is centered Gaussian with covariance $F(K)V_d$. The variable $Y$ is a sum of independent, nonnegative, finite-moment **non-Gaussian** corner variables, one for each vertex of $K$, and is independent of $Z$. In particular the missing-volume variance is asymptotic to a positive constant times $n^{-2d/(d-1)}$; a normal limit for the standardized missing volume is false. The corner variables are specified in §6, and the constants in (1) by convergent integrals in §3.

For uniform boundary samples, [Reitzner–Schütt–Werner, Theorem 1.1 and the discussion following it](https://arxiv.org/pdf/1911.05917#page=3) obtained the facet equivalent for **simple** polytopes, conjectured the extension with the flag factor to general polytopes and identified the importance of two supporting facets. Their Theorem 1.2 gives the missed-volume mean for simple polytopes; the vertex mean follows from counts within the old facets. We obtain the general leading flag equivalent (not a remainder estimate), including all intermediate face numbers. [Reitzner–Sonnleitner, §1 after Remark 1.5](https://arxiv.org/html/2509.20058v1) explicitly identify variance asymptotics and limit theorems for the polytopal model as outstanding, in contrast with their smooth-boundary results. Full-dimensional sampling **in** a polytope is a different problem. We do not here assert limits for the remaining intrinsic volumes.

## 1. Localizing the entire face vector

Call the facets of $K$ walls and write $Q_H$ for the hull of the points on wall $H$. Almost surely every sampled point is in the relative interior of one wall. With probability $1-O(e^{-cn})$ a fixed interior point $o$ of $K$ is interior to $Q_n$, and a fixed relative interior point $o_H$ of each wall is relative interior to its $(d-1)$-dimensional hull $Q_H$. Indeed prescribe occupied relative neighborhoods whose convex hull surrounds the chosen point; such neighborhoods can be taken close to the vertices. We may also require each $Q_H$ to have more than $d$ sampled points.

Tuples on at least two walls are called mixed. Almost surely mixed $d$-tuples span hyperplanes not parallel to any edge of $K$, and no mixed $d+1$ points are coplanar in a hyperplane. For the first assertion project along a fixed edge direction to dimension $d-1$. Each projected law has dimension at least $d-2$, so the first $d-1$ points are affinely independent by successive exposure. If the last projected law is supported on a hyperplane, coincidence with the affine span of the first $d-1$ points would require all the others to lie on that hyperplane; its inverse image is the last supporting wall plane, impossible almost surely for a mixed tuple. The second assertion follows the same way without projection. On each individual wall ordinary general position holds, and its subfacet normals avoid the fan walls of that facet almost surely. All arguments concern finitely many events conditional on the count.

Thus the old facets are the $Q_H$, and all other facets are mixed simplices; all proper faces of the old facets are simplices too. A face with all vertices on a single wall is counted on that wall. All facets incident to a mixed face are mixed.

Here is a local fan weight for $f_{k-1}$, $1\le k\le d$. Given a mixed facet, let $B$ have as columns its $d$ vertices relative to $o$. Take the expected number of mixed $k$-subsets containing every negative index of $B^{-1}g$, with $g$ a standard Gaussian vector. Summed over mixed facets this counts precisely the mixed faces: in the complete fan of cones on the facets as seen from $o$, perturb a relative interior point of each mixed face cone by an infinitesimal positive multiple of a generic $g$. Among its containing cones exactly one takes the perturbed point, with precisely the negative-index test stated above. For $k<d$, add the pure contribution by the same fan rule on each $Q_H$, with $d-1$ in place of $d$, origin $o_H$, Gaussian in the wall and **all** $k$-subsets allowed. For $k=d$ add the deterministic number of walls. The weights, obtained by integrating out $g$, are bounded and nonnegative.

We use the auxiliary sum over mixed unordered $d$-tuples and over unordered $(d-1)$-tuples on individual walls, taking each orientation with open cap empty (in the corresponding space), using the above weights. Ignore null degeneracies. Its difference, after the deterministic addition, from the actual vector is exponentially small in every fixed $L^q$, by polynomial bounds in the count. We can likewise count the oriented tuples without the weights for upper bounds.

### Partial flags and frames

Fix a partial flag
$$
 A=(v=F_0\subset F_1\subset\cdots\subset F_{d-2}),\qquad \dim F_i=i.
$$
It has exactly two completions by walls, since $F_{d-2}$ is a ridge. Let $a_l$ be a vector from $v$ to a relative interior point of $F_l$ for $1\le l\le d-2$. Complete this basis by vectors $a_{d-1},a_d$ from $v$ into the relative interiors of the two respective walls. Allow positive rescalings. With
$$
 x=v+\sum_l b_l a_l,
$$
the two terminal walls are $b_i=0$, $i=d-1,d$ (label them by the **omitted** coordinate); on $K$ both terminal coordinates are nonnegative. Scale $a_{d-1},a_d$ so that on each terminal wall the density of $\mu$ in the remaining $b$ coordinates tends to 1 at $v$. This is possible independently, because only one of the two terminal vectors occurs in each wall Jacobian. Every other wall through $v$ has equation $\sum_l u_l b_l=0$ with inward coefficients nonnegative, whose first nonzero index $k$ satisfies $k\le d-2$; all later coefficients are positive. Conversely for each $k\le d-2$ there is such an equation starting at $k$, since $F_{k-1}$ is the intersection in $K$ of its containing walls. In particular
$$
 b_k\ge -C\sum_{l>k}|b_l|\qquad(1\le k\le d-2).
 \tag{3}
$$
Small nonnegative boxes in these coordinates lie in $K$.

An oriented mixed cap has a supporting vertex $v$ of $K$ unique in that direction. Write its cutting inequality as $\ell(x-v)\le1$, with $\ell$ positive on every edge ray from $v$; divide by the positive gap to support. For a wall subfacet use the analogous inequality on that wall only, and restrict to frames with that wall terminal. Write $r_l=\ell(a_l)$ on the used indices (all, or all except the omitted terminal index). Give equal shares to all eligible frames. Eligibility means, for a sufficiently large fixed $D\ge2$,
$$
 r_k\le D r_l\quad(k\le d-2,\ l>k),\qquad
 \ell(e)\ge D^{-1}\sum_l |b_l(e)|r_l
 \quad\text{for every edge generator } e\text{ at }v.
 \tag{4}
$$
Use only indices and edges in the wall when in that wall. Here $b_l(e)$ are vector coordinates. At least one frame is eligible. Indeed barycentrically subdivide a bounded transverse section of the dual cone of the pointed tangent cone at $v$. Its simplices correspond to complete flags through $v$, and the generators $u_j$ of a simplex cone are nonnegative functionals vanishing on the face $F_{j-1}$ and strictly positive on all remaining edge rays, $1\le j\le d$. This follows from dual face correspondence, taking relative interior points in the dual faces. Write $\ell=\sum_j\lambda_j u_j$ with $\lambda_j\ge0$. For this verification order the terminal vectors with the one in $F_{d-1}$ first. Then $r_l\asymp\sum_{j\le l}\lambda_j$. For an edge generator with last nonzero coordinate $l$, its ray lies in the cone over $F_l$ but not $F_{l-1}$ (take $F_d=K$); a face of a cone is its intersection with its linear span. Hence $\ell(e)\asymp\sum_{j\le l}\lambda_j$. Finiteness of the choices proves (4), and the same proof in a wall gives the assertion there.

Give a cap in an eligible frame Lebesgue labels
$$
 \log\max(1,r_l)\le t_l\le \log\max(1,r_l)+1.
 \tag{5}
$$
For a wall tuple the omitted index $i$ has the dummy interval
$$
 \max_{l\ne i}t_l\le t_i\le \max_{l\ne i}t_l+1.
$$
Each frame share integrates to its own weight. The resulting score vector $X_A(t)$ is zero unless $t_l\ge0$ and $t_k\le t_l+D_0$ for every $k\le d-2$, $l>k$, for a fixed $D_0$. Write $\mathcal T$ for this domain. The auxiliary sum equals $\sum_A\int X_A(t)\,dt$.

## 2. Moments, overlap and cumulants

Use
$$
 m=\max(t_{d-1},t_d),\quad a=|t_{d-1}-t_d|,\quad
 T=\sum_l t_l-m,\quad y=ne^{-T}.
$$
The patch $P_A(t)$ is the part of the boundary with $|b_l|\le C e^{-t_l}$ for all $l$, for a sufficiently large fixed $C$. All assigned closed caps are in the patch (restricted to the relevant wall for wall tuples). Indeed expand $x-v$ in the edge generators with nonnegative coefficients and apply (4) and the triangle inequality, using boundedness of $K$ when $r_l<1$. Every cap contains the corresponding inner patch with small constant $c$ in place of $C$, in its open side, because $r_l\le e^{t_l}$. Thus the score is determined by the process in the patch alone.

The patch and inner patch have $\mu$-mass comparable to $y/n$. On either terminal wall $i$ their masses are comparable to $\exp(t_i-\sum_l t_l)$ by a rectangle bound and the small nonnegative boxes. On another wall through $v$ solve its equation for the first nonzero coordinate $k$, giving mass at most $C\exp(t_k-\sum_l t_l)\le C e^{-a}y/n$. On any wall not through $v$ its equation has nonzero constant term, so on the patch some participating coordinate $b_k$ has $|b_k|\ge c_K$, hence $t_k=O(1)$; solving in this coordinate gives mass $O(\exp(-\sum_l t_l))$. In particular a mixed tuple requires a point outside the terminal wall of the largest terminal label, of available mass at most $C e^{-a} y/n$. Wall scores instead have $a\le D_0+1$, and their relevant inner patch on that wall has mass at least $c y/n$ by the dummy convention.

For either process and each fixed $q\ge1$ this gives
$$
 \mathbb E|X_A(t)|^q\le C_q y^{d-1}e^{-c_qy-a}.
 \tag{6}
$$
Indeed use an upper bound by powers of the patch count, requiring at least $d$ anchors with at least one of the rare kind for a mixed tuple, or at least $d-1$ anchors for a wall tuple. Expand on that event into an upper bound by finitely many ordered distinct-point counts, of orders from $d$ or $d-1$ up to a fixed bound, distinguishing one rare point in the mixed case. For instance group the factors in a power by equality and extend a shorter list by enough distinct points, adding a rare point if necessary. The relevant inner patch must be vacant, so the resulting factorial moments of order $j$ are at most $C y^j e^{-cy}$ with the extra $e^{-a}$ in the mixed case, by exposing the listed points and excluding all others from the inner patch. Absorb polynomial factors for $y\ge1$. This bound also applies to the unweighted counts, and uniformly for intensity or sample size between $n/2$ and $2n$.

For integrals split by which terminal label is largest, and write
$$
 (t_1,\ldots,t_{d-2},\min(t_{d-1},t_d))=T p,\qquad \sum p_i=1.
$$
With $d\pi$ uniform probability on this simplex,
$$
 dt=\frac{(L-\log y)^{d-2}}{(d-2)!}\, da\,\frac{dy}y\,d\pi(p),\qquad 0<y\le n.
 \tag{7}
$$
Consequently $\int_{\mathcal T} y^\epsilon e^{-c(y+a)}dt=O(M)$ for every $\epsilon,c>0$; after dividing by $M$ use $(1+|\log y|)^{d-2}$ in place of the power.

For two patches (primes denote the second data, including its frame, which can differ) one has
$$
 n\mu(P\cap P')\le C\sqrt{yy'}\exp[-c(\|t-t'\|_\infty-C_1(a+a'))].
 \tag{8}
$$
To see this on a common wall, use the coordinates left after solving its equation as above, deleting index $k$ for the first frame and $k'$ for the second. There are finitely many possible choices. Let $s,s'$ be the ordered increasing lists of the surviving $d-1$ labels. The transformation from the first wall coordinates to the second has invertible linear part $U$ (after reordering) and a possible translation. If $s'_l-s_l=h>0$, some entry $U_{ij}\ne0$ has $i\ge l$, $j\le l$, by dimension. Holding all other first coordinates fixed, the second $i$-bound saves a factor at most $C e^{-h}$ in the first $j$-length. Use also the trivial second box volume bound and take a geometric mean; reverse roles if necessary. This bounds the intersection mass by
$$
 C\exp[-(\sum s+\sum s')/2-\|s-s'\|_\infty/2].
 \tag{9}
$$
Here $\sum s=T+m-t_k$, where $m-t_k\ge-D_0$. Inserting $t_k$ back into the list and comparing to its maximum costs at most $C(1+a+(m-t_k)_+)$, since the surviving maximum lies between $m-a$ and $m+D_0$. The ordered full list differs from $t$ in sup norm by at most $C(1+a)$, by the near ordering. These comparisons in both frames prove (8). More precisely, whenever $U_{ij}\ne0$, one can use $(s'_i-s_j)_+$ in place of the sup norm in (9) by the same one-coordinate argument.

In the Poisson model the joint cumulant of any $r\ge2$ scalar scores (components or fixed linear combinations), with labels $t^1,\ldots,t^r$ and arbitrary frames, is bounded in absolute value by
$$
 C_r\exp[-c_r\operatorname{diam}\{t^1,\ldots,t^r\}]
 \prod_{\nu=1}^r y_\nu^{\epsilon_r}e^{-c_r(y_\nu+a_\nu)}
 \tag{10}
$$
with positive constants. Choose a partition into two nonempty groups at cross-distances at least the diameter divided by $r-1$ (use the largest gap along a coordinate realizing the diameter). For all scores of the second group simultaneously, replace the process in the intersection of the two groups' unions of patches by an independent copy. The groups are now independent, so their joint cumulant vanishes. A change occurs only if one of the two processes hits the intersection, with probability bounded by 1 and by twice the sum of (8) over cross-pairs. In the finite moment-partition formula for cumulants, telescope the changes of the moments. Apply Hölder with exponent $2r$ per score and reserve a sufficiently small positive power of that probability for the change event. By (6) the positive multiples of $a_\nu$ in (8) can then be absorbed, as can polynomial factors in the $y_\nu$ for $y_\nu\ge1$. This proves (10); before applying (8) it also gives vanishing covariance if the shared intensity tends to zero at fixed bounded $y,y',a,a'$.

Integrated cumulants of every fixed order are $O_r(M)$: integrate first in all differences from $t^1$ with the exponential diameter bound, then use (7) for $t^1$. All exchanges with finite-order moments are justified even without the diameter factor by (6), (7) and Hölder. Thus the Gaussian assertion for the face vector in the Poisson case, with moment convergence, will follow from the covariance limit, by centering, scaling and the method of moments (zero-variance directions included).

## 3. The two-wall limit, and why the coefficients are universal

Use (7) for a first label and $t'=t+\delta$ for a second. Fix $y>0$, $a\ge0$, the choice of larger terminal index, $\delta\in\mathbb R^d$, and an interior $p$ with distinct coordinates. Only
$$
 0<p_1<\cdots<p_{d-1}
 \tag{11}
$$
contributes in the limit, because of $\mathcal T$. Now all labels tend to infinity and every earlier-to-next gap tends to infinity, other than the gap within the terminal pair. These properties persist under the fixed shift $\delta$.

First, the covariance between **different** partial flags vanishes in this limit. Different vertices give eventually disjoint patches. At one vertex only a common terminal wall can have nonvanishing shared intensity, by the estimates of §2. Within such a wall, different flags differ at some $F_l$ of dimension $l\le d-2$. Its linear direction space is the span of the first $l$ basis vectors. In the transformation to the second wall coordinate system this entails a nonzero entry with row $i>l$ and column $j\le l$. The surviving labels are in increasing order for large $n$, and $s'_i-s_j\to\infty$ in (9). Thus the shared intensity vanishes, as required.

In a single frame set $w_l=e^{t_l} b_l$. On bounded boxes in $w$ the Poisson process tends in total variation to independent Poisson processes on the two nonnegative coordinate walls $w_i=0$, $i=d-1,d$, with respective intensities
$$
 y\exp(t_i-m)\,dw_{-i}.
 \tag{12}
$$
These are $y$ and $y e^{-a}$ times Lebesgue measure. Indeed all other walls have vanishing intensity on the boxes, and on the two walls the constraints tend almost everywhere to the positive orthant by (3) and the inclusion of small nonnegative boxes. The chosen Jacobian normalization and bounded convergence give $L^1$ convergence of the intensity measures on these walls. One box suffices for both patches at a fixed $\delta$.

Here are explicit rules for the two limiting scores, computed in this common $w$ frame, with shifts $u=0$ and $u=\delta$ respectively. Test the same mixed and wall tuple sizes as in §1. The plane of a tuple in the used coordinates has equation $\beta\cdot w=1$ almost surely. Count it if
$$
 e^{u_l-1}\le\beta_l\le e^{u_l}\quad\text{for all used }l,
 \tag{13}
$$
and its open lower cap is empty in the appropriate process. For a wall subfacet, require additionally that $t_i+u_i$ for the omitted terminal index be in the unit interval starting at the other terminal label plus its shift. Only differences of terminal labels occur here. Testing (13) and emptiness is local: nonnegative coordinates and the positive lower bounds in (13) confine the cap to a fixed box. The two mixed walls have distinct supporting hyperplanes, so mixed tuple coordinate matrices are nonsingular almost surely by successive exposure (as in §1, now for linear spans); wall tuple matrices in their own coordinates are nonsingular too. Equalities in (13) have probability zero, for example by simultaneous radial scaling of the anchors. Dummy endpoint ties can be discarded in the $a,\delta$ integrals. The opposite orientation to this normalized cap cannot be assigned to this vertex.

For justification of **full** frame weight in (13), write $r_l=e^{t_l}\beta_l$ on the used indices. For an edge generator with last nonzero index $k\le d-2$ the $k$th coordinate is positive by (3). For any remaining edge the participating terminal coordinates are nonnegative and not all zero. With strictly positive fixed $\beta$ the highest participating level therefore dominates and $\ell(e)/\sum_l|b_l(e)|r_l\to1$. All comparisons in (4) hold eventually. No different partial flag at this vertex can be eligible: for any $l\le d-2$ and rays $e$ inside $F_l$, $e'$ outside it, one has $\ell(e)/\ell(e')\to0$. If a second flag differs at $l$, interchange inside and outside by choosing generating rays in the respective set differences, which exist by equality of dimensions. In that second frame (4) forces the quotient bounded below by a positive constant: an outside ray has a nonzero later coordinate, and every earlier coefficient is at most $D$ times the later one. This argument also applies within a fixed terminal wall. Ineligible tuples with nonpositive or incorrectly sized coefficients do not contribute, directly by (5); the process on a fixed box can be coupled to coincide with its limit with probability tending to one. Hence the only remaining issue for convergence is the weight.

Let $W$ have the tuple columns in the used $w$ coordinates and $\beta^T=\mathbf1^TW^{-1}$, so $\beta>0$ for a counted tuple. In the same basis as the $b$ coordinates, write $\rho$ for the origin $o$ relative to $v$ (or $o_H$ for wall tuples), and $g'$ for the Gaussian direction. Put $R_l=e^{t_l}\rho_l$, $G_l=e^{t_l}g'_l$. The basis coefficients in the fan test are exactly
$$
 (W-R\mathbf1^T)^{-1}G=W^{-1}(G-R\tau),
 \qquad \tau=\frac{\beta^T G}{\beta^T R-1}.
 \tag{14}
$$
In the mixed case the two terminal entries of $\rho$ are positive. Upon division by $e^m$, $G-R\tau$ tends to a centered, nondegenerate Gaussian on the line supported on the terminal pair and orthogonal to $\beta$. This follows by projecting the two scaled Gaussian coordinates along the corresponding scaled $\rho$ onto that line; the two coordinates have nonsingular covariance. In the wall case only one terminal index $j$ remains, with $\rho_j>0$. Divide instead by $e^{t_{d-2}}$. Then $\tau\to g'_j/\rho_j$, the component at $d-2$ tends to $g'_{d-2}-\rho_{d-2}g'_j/\rho_j$, and the terminal component is determined by $\beta^T(G-R\tau)=-\tau$. Thus use the line orthogonal to $\beta$ supported on indices $d-2,j$.

In either case take any nonzero vector on the indicated line, apply $W^{-1}$, and use its signs and the opposite signs with probabilities $1/2,1/2$ in the subset test of §1. Almost surely none of these coordinates vanish: a vanishing coordinate would give a nontrivial affine dependence of the remaining columns after projection away from the indicated pair, since their combination has coordinate sum of coefficients zero by $\beta$-orthogonality. Those projected columns have joint density and are affinely independent almost surely (including the single-point case). This proves the claimed limiting weights by bounded convergence. In particular neither the physical Gaussian metric nor the origin survives.

Denote these limiting score vectors by $X(0),X(\delta)$. Formula (6) gives uniform integrability at fixed parameters. To compute $m_d,V_d$, integrate
$$
 \mathbb E X(0),\qquad
 \int_{\mathbb R^d}\operatorname{Cov}\big(X(0),X(\delta)\big)\,d\delta
 \tag{15}
$$
respectively against $da\,dy/y\,d\pi(p)/(d-2)!$ on $a>0$, $y>0$, (11), sum over the two choices of larger terminal index, and divide by two. Indeed (7) supplies this measure after normalization by $M$, and every partial flag represents two complete flags. Dominated convergence and absolute convergence follow from (6), (7), (10) (extend the shifted score by zero off its domain). This proves (1) in the Poisson model, apart from rank and positivity. The interpretation of integrals of matrix entries is entrywise.

## 4. Exact rank via two different kinds of switches

Write $r=\lfloor d/2\rfloor$, $r'=\lfloor(d-1)/2\rfloor$. On the good event of §1, stack one apex just beyond each old facet and beneath all others, replacing that facet by the cone over its boundary. This can be done successively by taking points just beyond relative interior points. The resulting polytope $Q^*$ is simplicial: all old ridges are simplices. With $f_{-1}=1$ we have
$$
 f_{k-1}(Q^*)=f_{k-1}(Q_n)+\sum_H f_{k-2}(Q_H)
                 -\#\{H\}\mathbf1_{\{k=d\}},\qquad 1\le k\le d.
 \tag{16}
$$
By the simplicial Dehn–Sommerville equations the variations in the face vectors of $Q^*$ and in the sum of those of $Q_H$ have dimensions at most $r$ and $r'$ respectively. In their ambient Dehn–Sommerville affine spaces the vertex counts are nonconstant (one can stack on a simplex), and there is a further relation $f_0(Q^*)=\#\{H\}+\sum_H f_0(Q_H)$. Thus the original face vector lies, up to negligible events, in a fixed affine space of dimension at most $r+r'-1=d-2$.

We prove the matching lower bound in the Poisson model. We give construction details since a single type of local simplicial flip would miss some fluctuation directions in this model.

Fix a partial flag and denote the terminal indices by $i,j$. Take sites with $t_i=t_j$; all $t_l$ are multiples of a sufficiently large fixed $B_0$, the earlier gaps and $t_1$ are at least $B_0$, and $T$ is the same at every site, a multiple of $B_0$ within $B_0$ of $L$. There are at least $c M$ such sites even if we restrict to proportions in a compact subregion of positive volume in (11): the first $d-2$ entries can range over intervals of lengths proportional to $L$ about an interior choice, and the last of the $d-1$ distinct entries is determined by the sum. In particular all $t_l$ diverge uniformly. In the coordinates $w$ of each site, we use only configurations on $H_i=\{w_i=0\}$ and $H_j=\{w_j=0\}$ with all nonzero coordinates in a fixed compact subinterval of $(0,\infty)$. Such small open wall balls have intensity bounded above and below uniformly, and a buffer $\max|w_l|\le C_0$ has bounded intensity by §2. All constants for the configurations and buffer can be chosen before $B_0$.

Here are two local changes, each realized by prescribing one point in each of finitely many disjoint small wall balls, one point in a union of two alternative balls for the moving point, and **no others in the buffer**. The assertions hold throughout sufficiently small such balls. We encode a face-count difference by $\sum_{k=1}^d\Delta f_{k-1}x^k$, with the sign chosen by ordering the alternatives.

*Old switch.* For each $1\le p\le r'$, put $q=d-p$. In $H_i$ in the plane $\sum_l w_l=1$ take $d$ points forming a circuit with Radon classes of sizes $p,q$, all near the center with positive remaining coordinates. Here a circuit is minimally affinely dependent; construct it by centering simplices of dimensions $p-1,q-1$ on complementary linear subspaces of this plane at the same point. Move one point transversely across that plane within $H_i$. Add one point $z$ on $H_j$, with $w_i>0$ and remaining nonzero coordinates positive, also of sum 1. Add guards on $H_i$ as specified below. The switch is
$$
 (1+x)\big[x^p(1+x)^q-x^q(1+x)^p\big].
 \tag{17}
$$

*Mixed switch.* For each $2\le p\le r$ put $q=d+1-p$. In $\sum_l w_l=1$ first take $d-1$ affinely independent points in $H_i$ near its section center, in groups of sizes $p-1,q-1$. Rotate them within that section about the center so that their barycenters $x_P,x_Q$ have equal $j$ coordinate. This is possible since $d\ge4$ and the difference, which is nonzero, can be directed in the $(d-3)$-dimensional kernel of that coordinate in the tangent space. In $H_j$ take two points near its section center with $z_P-z_Q=x_Q-x_P$. This is possible by taking the first cluster sufficiently small. The combined points form a circuit with classes of sizes $p,q$: $x_P+z_P=x_Q+z_Q$, the dependence uses every point, and the first cluster and one of the new points already span the plane. Move $z_P$ transversely inside $H_j$, adding guards in $H_j$. The switch is
$$
 x^p(1+x)^q-x^q(1+x)^p.
 \tag{18}
$$

**Guards and verification.** Let $H_s$ be the wall of the moving point. In this wall take guards at level $\sum w_l=1+\eta$ whose projections parallel to the all-ones normal in the wall onto level 1 surround the moving point's level-1 position with a fixed relative neighborhood. Take them inside the strictly positive part in the used coordinates, first choosing that neighborhood and then $\eta>0$ sufficiently small. Perturb generically within tiny balls at levels strictly above 1 to avoid any additional coplanarity tests involving the circuit points. In the old case every proper subset of the wall circuit is independent; in the mixed case every proper subset of the mixed circuit is independent and only $z_P,z_Q$ of it are in the moving wall. More explicitly, on the moving wall avoid any other dependent $d$-tuple involving the variable at the crossing. Among mixed $(d+1)$-tuples with guards, in the mixed construction there are at most $d-1$ points on $H_i$ and at least one, so dependence at crossing is avoided by generic guards on $H_j$ (successively expose guards, using that the span already contains a point outside $H_j$). In the old construction the only mixed tuples of this size in the buffer must use $z$, and their dependence reduces to the $d$-tuple test in $H_i$. The guard requirements are open. We can therefore choose sufficiently close alternatives on opposite sides and then open neighborhoods preserving all endpoint tests.

Consider a supporting inequality $a\cdot w\ge h$ through the variable. In the moving wall, the guard inequalities force the nonzero restriction of $a$ there, after positive rescaling, to be arbitrarily close to the all-ones vector in its used coordinates, and $h$ close to 1. Indeed a tangent ball of fixed radius in the projected convex hull bounds the tangent component of $a$ times that radius by the positive normal component times the small level gap. This first proves strict positivity of the normal component, then the asserted closeness; small perturbations preserve it. A zero restriction gives only the old wall plane. For mixed support, any prescribed point on the opposite wall in the level-1 configuration has $w_s$ bounded below, so its support inequality forces $a_s$ bounded below by a fixed positive number too. No upper bound on $a_s$ is needed: $w_s\ge0$ everywhere in $K$, and by (3) any negative earlier coordinate in the scaled frame has magnitude at most $C e^{-B_0}\sum|w_l|$. Consequently $a\cdot w\ge c\sum |w_l|$ on $K$ in this frame, or on the moving wall for the restricted test. Choose $C_0$ large enough and $B_0$ large thereafter. Every such support test is then insulated from exterior points, with all contacts strictly inside the buffer. This also applies to the near-level-1 planes through the candidate switching subsets themselves.

For clarity, the elementary circuit rule used here is as follows. In dimension $D$ a minimally dependent $(D+1)$-tuple at a supporting plane of dimension $D-1$, with every $D$ affinely independent there, changes the adjacent lower facets on crossing: on one side omit one member of the first class, on the other omit one of the second. Indeed for each omitted member the determinant measuring its side is the common crossing determinant divided, up to orientation, by the corresponding nonzero signed minor at the crossing; the minor signs are precisely the dependence signs. The two simplicial complexes thus exchange the subsets containing one whole class but not the other, giving $x^p(1+x)^q-x^q(1+x)^p$ up to sign. No outside unchanged facet can retain a subset thereby lost: at the crossing a supporting plane containing one entire class must contain both by the positive Radon relation. The whole circuit spans the plane, with all guards strictly deeper and exterior points excluded. Other facets do not change unless a support through the moving point acquires an extra contact at crossing; the guard and general-position tests exclude any such further event. Equivalently, on the two sides the exposed simplicial subsets are determined by strict sidedness of every other point, with any transition requiring a supporting coplanarity. One may perturb all endpoint configurations in small balls: for the finitely many buffer tests only the circuit determinant is allowed to switch sign along the small motion, and the contact bounds hold throughout.

Apply this directly in dimension $d$ for (18), where both full classes are mixed and no moving-wall change occurs. For (17) apply the rule in dimension $d-1$ on the wall. Every changed mixed facet must be the cone with $z$ over such a wall subfacet, since this is the only opposite-wall point in the buffer. Conversely each flipping wall subfacet gives that mixed facet: choose the extra coefficient to give equality at $z$; it is close to 1 and all exterior points are excluded. Mixed subsets gained or lost are the corresponding pure subsets joined with $z$, without any unchanged facet retaining them by the same Radon argument, giving $1+x$ in (17). The full old wall itself remains a facet throughout. In both tests we work on the event of full-dimensional hulls with the prescribed interior points; it suffices to enforce these using occupied neighborhoods fixed away from the finitely many vertices of $K$, hence away from the site buffers for large $n$.

**Conditional variance.** The alternative balls of each site are outside every other site's buffer. Indeed on the moving wall delete its index; the remaining label sums are identical at all sites, and the lists distinguish the sites since both terminal entries agree. In the other site's list some retained entry is at least $B_0$ larger, so the corresponding coordinate there exceeds $C_0$. Reveal all points outside the alternative regions and the count in each such region. The good-site conditions are measurable now, have probabilities bounded below by a positive constant by the intensity bounds and Poisson independence within a buffer, and intersecting with the fixed global interior conditions loses at most exponentially small probability. Buffer overlap outside the alternatives does not matter. Reveal also all bad-site locations. Conditional on these data and the global condition, each good site independently chooses alternatives with both probabilities bounded below. For every choice of locations elsewhere, changing this alternative has exactly the stated increment; the same buffer verification gives no additional change within one alternative. Thus a scalar projection of the vector has variance at least $c M$ times the square of its pairing with the specified switch, by conditional variance and the expected number of good sites.

Finally substitute $x=t/(1-t)$ in the switch polynomials and multiply by $(1-t)^{d+1}$. They become $t^p-t^{d-p}$ and $t^p-t^{d+1-p}$ respectively. Each family is independent and the two formal anti-reciprocal spaces have zero intersection (the two reciprocal identities differ by a factor $t$). This proves rank at least $r'+r-1=d-2$, as claimed. The $p=1$ switch in (17) has strictly positive coefficients in every degree from 1 to $d$, so all variances have positive leading constants. For mean positivity one can count the new vertex and its incident faces: in the $p=1$ construction move the singleton of the Radon partition, which becomes a vertex on one side. There are in expectation at least $cM$ such distinct vertices. Each has a mixed facet incident to it, and hence incident simplices of every size up to $d$; any of these can be counted at most $d$ times. This proves positivity throughout (1).

## 5. Fixed size, including products of moments

For any fixed $r\ge1$, the expectations of a product of $r$ scores in the binomial and Poisson models differ in absolute value by at most
$$
 \frac{C_r}{n}\prod_{\nu=1}^r y_\nu^{\epsilon_r}e^{-c_r(y_\nu+a_\nu)}.
 \tag{19}
$$
This remains true with a further factor bounded by a fixed constant and determined by the process in an extra deterministic set of mass at most $C/n$; constants may then depend on these bounds. To see it, take the union of the patches and any such set, of mass $p$ with $\lambda=np\le C(1+\sum y_\nu)$. For $p$ larger than a sufficiently small fixed $p_0$, use (6) and Hölder in both models, reserving part of the exponential in $\sum y_\nu$ to pay $1/n$. Otherwise conditional locations given the union count $k$ have the same laws, and the likelihood ratio against the Poisson law is
$$
 R(k)=e^\lambda(1-p)^n(1-p)^{-k}\prod_{j=0}^{k-1}(1-j/n)
$$
up to $k=n$, and zero beyond. For $p_0\le1/4$,
$$
 |R(k)-1|\le C n^{-1}(1+k+\lambda)^2 e^{2pk}.
$$
Indeed $1-e^\lambda(1-p)^n\le Cnp^2$, the product extended by zero loses at most $k^2/n$, and $(1-p)^{-k}-1\le 2kp e^{2kp}$. In the Poisson integral absorb the last exponential by increasing the union intensity by $e^{2p}\le2$, paying a factor $\exp[\lambda(e^{2p}-1)]$. Apply Hölder with exponents $2r$ per score and 2 for the count polynomial. The latter costs $O((1+\lambda)^2)$, whereas (6) holds under the increased intensity. Choosing $p_0$ small enough absorbs both the polynomial and the tilt cost in the exponentials from (6), proving (19).

Thus all products of $r$ integrated scores have raw moment differences $O_r(M^r/n)$ by (7), also with the bounded local factor. For that factor alone the same likelihood argument costs $O(1/n)$. Expanding centered products, the bound is still $O_r(M^r/n)$ because the means are $O(M)$, the mean differences $O(M/n)$ and the absolute raw moments of order $j$ are $O_j(M^j)$ by (6) and (7). The deterministic addition and exponentially rare errors do not affect the limits. This proves the fixed-size version of (1) and the Gaussian face limit in law and moments.

## 6. A different scale for the missing volume

For each vertex $v$, let $C_v$ be its closed tangent cone translated to the origin and use unit generators for its finitely many extreme rays. On its boundary take independent Poisson processes on the incident wall cones with constant intensities in surface measure equal to the corresponding density limits at $v$; take these processes independent over vertices. Denote the union at $v$ by $\Pi_v$. Define
$$
 D_{v,R}=\left\{z\in C_v:\ \exists\ell\text{ linear},\
  1/R\le\ell(e)\le R\ \text{on all unit generators},\
  \ell(z)<1,\quad \ell(\Pi_v)\subset[1,\infty)\right\},
 \qquad
 Y=\sum_v\lim_{R\to\infty}\operatorname{Vol}_d(D_{v,R}).
 \tag{20}
$$
Here $R\ge1$. These increasing sets lie inside the radius-$R$ ball for each fixed $R$, since a nonnegative ray expansion gives $\ell(z)\ge |z|/R$. Membership is measurable: one tests only the finitely many points in that ball using compact sets of coefficients, with the strict inequality obtained by a countable union of closed tests. Let $Y_R=\sum_v\operatorname{Vol}_d(D_{v,R})$.

Write $b_n=n^{1/(d-1)}$. Define $Y_{n,R}$ analogously with the actual sample rescaled as $z=b_n(x-v)$ at each vertex and restricted to the scaled polytope. For fixed $R$ and large $n$ these neighborhoods are disjoint, and the body within each is exactly the truncated tangent cone. Thus $Y_{n,R}\le Y_n$: a point in any of the open caps is outside the sample hull. In the Poisson case the processes in those balls converge jointly in total variation to the stated independent corner processes by $L^1$ convergence of their intensities on each scaled wall. Hence $Y_{n,R}\to Y_R$ in law and all moments, even jointly for finitely many $R$. The same holds at fixed size by the bounded-factor comparison of §5.

Here is the bound localizing **all** the missing volume, valid whether or not the vertex is simple:
$$
 \lim_{R\to\infty}\limsup_{n\to\infty}\|Y_n-Y_{n,R}\|_q=0
 \qquad (1\le q<\infty).
 \tag{21}
$$
Every point outside the hull admits strict separation from the finite sample. Perturbing the direction gives a unique supporting vertex of $K$, and we can normalize the open cap as $\ell(x-v)<1$, with $\ell$ positive on edge rays in the original coordinates and with all samples on the other side. The same covering holds for an empty sample. Use any eligible frame in (4), now with all coordinates, and integer labels $t_l=\lfloor\log\max(1,r_l)\rfloor$. The patch argument of §2 works with adjusted constants since $r_l\le e^{t_l+1}$. These labels are in $\mathcal T$ after a possible fixed enlargement of $D_0$. All caps of that label are confined in a box of ordinary $d$-volume at most $C e^{-T-m}$, and their occurrence requires the same inner boundary patch of mass at least $c e^{-T}$ empty. By Minkowski's inequality the $L^q$ cost of the union, scaled by $b_n^d$, is at most the sum over labels and frames of
$$
 C n^{d/(d-1)}e^{-T-m}e^{-c n e^{-T}/q}
 = C y^{d/(d-1)}e^{-cy/q}\exp[-(m-T/(d-1))].
 \tag{22}
$$
The sum is uniformly bounded and its part with $\max_l|t_l-L/(d-1)|>s$ tends to zero uniformly as $s\to\infty$. In detail, at fixed integer $T$ put $h=m-T/(d-1)\ge-D_0$. Each of the $d-1$ entries after deleting the larger terminal one is at most $m+D_0$ and has distance from $T/(d-1)$ at most $C_d(1+D_0+h_+)$. The number of lists with $h$ in any fixed unit interval is therefore at most $C(1+h_+)^d$. Sum first with the exponential in $h$, then over $T$ using $y=e^{L-T}$ with exponential or faster tails in $|T-L|$. Large $s$ forces one of $h_+$ or $|T-L|$ large.

For the remaining labels and $n$ sufficiently large depending on $s$, every $r_l/b_n$ is between $e^{-s}$ and $e^{s+1}$. By (4) and the triangle inequality, the normalized functional in the scaled coordinates has values in $[1/R,R]$ on the unit generators with $R=C e^s$, uniformly over frames. These caps are already counted in $Y_{n,R}$, proving (21). The same estimates and monotone convergence give finiteness of every moment of $Y$, and $Y_R\to Y$ in each $L^q$. For instance first bound the moments of $Y_R$ by passing the uniform bound (22) to the limit. Each corner variable has unbounded support: take any strictly positive functional on its cone and an arbitrarily large finite dilation of its unit cap. With strictly positive probability no Poisson points lie in that cap, and then the whole cap volume is included. This proves nondegeneracy and excludes a Gaussian law both for each summand and for $Y$.

Finally fix $R$ in the Poisson case, and replace the process inside the radius-$R/b_n$ vertex neighborhoods by an independent copy for **all** face scores. The new vector has the same law and is independent of $Y_{n,R}$. The change of the integrated face vector divided by $\sqrt M$ tends to zero in $L^2$. Indeed at fixed parameters in (11) a patch eventually misses the other vertices' neighborhoods; its intersection with its own neighborhood has vanishing intensity. In scaled corner coordinates both terminal coordinates are bounded there by $C\exp(L/(d-1)-t_i)\to0$ since $p_{d-1}>1/(d-1)$. Their common zero set has codimension two and has zero surface measure on every wall. Thus the score changes with vanishing probability, and (6) gives vanishing second moment of the change at those parameters. The covariance of two score changes has the same integrable envelope (10) for $r=2$: use both independent processes as layers and the identical intersection resampling argument, with twice the shared intensity. The changes have mean zero. Equations (7) and (10) now give the assertion by dominated convergence. This proves joint independence in the fixed-$R$ limit, with convergence of polynomial moments since higher moments are uniformly bounded. For the binomial law use (19) with the fixed-$R$ local factors (powers of $Y_{n,R}$). Joint convergence follows also by moments there, since a Gaussian vector together with a bounded variable is moment-determinate. Finally let $R\to\infty$ in both laws using (21), Hölder for mixed moments, and the uniform moment bounds already proved. This proves (2). $\square$
