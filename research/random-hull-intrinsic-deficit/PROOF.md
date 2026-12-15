# The worst intrinsic-volume deficit of a random hull: a third extremal regime

Research draft.

## Statement

Let $K\subset\mathbb R^d$ be a convex body, $1\le j\le d$, and let $P_n$ be the convex hull of $n$ independent uniform points of $K$, or of a uniform Poisson process in $K$ of expected size $n$ (intrinsic volumes of the empty hull taken as zero). Put
$$
       \Delta_j(K,n)=\frac{V_j(K)-V_j(P_n)}{V_j(K)},\qquad
       \gamma=\frac{2}{2d-j+1}.
$$
For $0<t<1$ put $K[t]=\{x\in K:v_K(x)\ge t\}$, where $v_K(x)$ is the minimum **relative** volume $|C|/|K|$ over caps $C$ containing $x$.

**Theorem.** For every $p>0$ and all sufficiently large $n$ and small $t$,
$$
 \boxed{\quad
 \sup_K\big(\mathbb E\Delta_j(K,n)^p\big)^{1/p}\asymp_{d,p} n^{-\gamma},
 \qquad
 \sup_K\frac{V_j(K)-V_j(K[t])}{V_j(K)}
               \asymp_d t^{\gamma} .
 \quad}
 \tag{1}
$$
For each $j$ a single fixed body attains these orders. In particular the first assertion is sharp even for the mean, with normalizations such as $V_j(K)=1$. For $1\le j<d$ the same exponents hold when the bodies are restricted to contain the unit ball and lie in any fixed concentric ball of radius strictly larger than one, with lower constants then depending on the radius. Relative normalization in (1) avoids any bound on eccentricity. For a uniform **absolute** deficit, unrestricted rescaling would not make sense.

### The 1989 question and what this corrects

[Bárány, *Intrinsic volumes and f-vectors of random polytopes* (1989), Theorems 2–4 and the discussion immediately after (3.11), pp. 674–675](https://www.renyi.hu/~barany/cikkek/34.pdf#page=4) gives two-sided orders for smooth positively curved bodies and fixed polytopes. In discussing general bounds he suggests the two classes as extremes in two unnumbered inequalities. The [2008 survey, §6 immediately after (6.3)](https://www.renyi.hu/~barany/cikkek/113.pdf#page=6) again describes the gap. The suggested *upper* bound on the mean deficit has exponent
$$
       \min\left\{\frac{2}{d+1},\frac1{d-j+1}\right\}.
$$
For **every $1<j<d$**, both these exponents are strictly bigger than $\gamma$. Thus the upper side of the proposed comparison fails, including [the explicitly highlighted $d=3,j=2$ case on p. 675](https://www.renyi.hu/~barany/cikkek/34.pdf#page=5): the worst order there is $n^{-2/5}$, not $n^{-1/2}$. The lower extremum across containers is not settled here. The endpoint mean exponents $j=1,d$ are known. For $j=1$, Schneider's bounds are stated with body-dependent constants in [Bárány (3.11)](https://www.renyi.hu/~barany/cikkek/34.pdf#page=5) and [Böröczky–Fodor–Reitzner–Vígh (1)](https://www.renyi.hu/~carlos/meaninrandom.pdf#page=1); (1) here is a uniform relative estimate. For $j=d$, see [Bárány's survey (6.3)](https://www.renyi.hu/~barany/cikkek/rsurv.pdf#page=7). The smooth and polytope orders themselves are not being questioned. In particular [Böröczky–Hoffmann–Hug, Theorem 1.1](https://www.renyi.hu/~carlos/quermass.pdf#page=3) treats bodies with a rolling ball. The counterexample below instead combines a curved patch in $j$ coordinates and a corner in the other $d-j$.

## 1. The projection upper bound for uniform samples

By the classical Cauchy–Kubota formula $V_j(K)$ is a dimensional constant times the average of $|\pi_E K|_j$ over Haar-uniform $j$-planes $E$; here $\pi_E$ is orthogonal projection. We prove the mean upper bound, with the same exponent, **in each individual projection relative to its volume**.

Fix $E$ and write $Q=\pi_E K$ and $k=d-j$. The projected probability density is $f(y)=|K_y|_k/|K|_d$, where $K_y$ is the fiber in $E^\perp$ at $y$. For $k=0$ it is the uniform density. Choose $y_0$ in the interior of $Q$ with $f(y_0)\ge 1/(2|Q|_j)$. For $0<r<1/2$ put $Q_r=r y_0+(1-r)Q$. Then
$$
                      f(y)\ge\frac{r^k}{2|Q|_j}
                      \qquad(y\in Q_r).
 \tag{2}
$$
Indeed each such fiber contains the sum of $r K_{y_0}$ and one vector, by convexity. Thus the projected law is a mixture containing a uniform component on $Q_r$ with weight $b=r^k(1-r)^j/2$.

Use only the points of this component. Their count is binomial or Poisson of mean $nb$. Except on an event of probability $O(\exp(-c nb))$, it is at least $nb/2$. Conditional on the count the component points are iid uniform on $Q_r$. The classical uniform volume-deficit upper bound in dimension $j$ is $O_j(m^{-2/(j+1)})$ in relative terms for $m$ points, by [Bárány's survey, (6.3)](https://www.renyi.hu/~barany/cikkek/rsurv.pdf#page=7) (for $j=1$ use the two endpoint gaps). Adding the loss outside $Q_r$, we get
$$
 \frac{\mathbb E(|Q|_j-|\pi_E P_n|_j)}{|Q|_j}
          \lesssim_d r+(nr^k)^{-2/(j+1)}
 \tag{3}
$$
when $nr^k$ is large. Set $r=n^{-2/(j+1+2k)}=n^{-\gamma}$; $nr^k\to\infty$ and the two terms have the same order. Integrating the absolute projected bounds proves the mean upper bound.

For any fixed $p>0$ choose an integer $m>p$. Split the sample into $m$ independent groups of sizes $\lfloor n/m\rfloor$ (ignore any excess), or independent Poisson processes of means $n/m$. The full deficit is bounded by the smallest of the $m$ group deficits. Thus by (3), its tail at $u n^{-\gamma}$ is bounded by $\min(1,(C_{d,m}/u)^m)$. Integration proves the moment upper bound in (1).

## 2. The floating-body upper bound

For a convex body $A$ and an interior point $z$ put $M_A(z)=(A-z)\cap(z-A)$. We recall
$$
               |M_A(z)|\asymp_{\dim A} |A|\,v_A(z).
 \tag{4}
$$
One inequality follows by symmetry. For the reverse, set $z=0$, $l=\dim A$, and normalize $M_A(0)$ by John's theorem so that $B^l\subset M_A(0)\subset lB^l$. The directions $u$ with $2l^2u\in A$ cannot have zero in their convex hull: otherwise Carathéodory gives a combination of at most $l+1$ such directions, one coefficient at least $1/(l+1)$, forcing $A$ to contain both $2l^2 u$ and $-2lu$ for the corresponding direction. A halfspace through zero avoiding those directions therefore cuts a cap of volume at most $|2l^2B^l|$, as required.

For $y\in\operatorname{int}Q$ there exists $x\in K$ over $y$ with
$$
              v_K(x)\gtrsim_d f(y)|M_Q(y)|.
 \tag{5}
$$
This auxiliary inequality already follows from [Böröczky–Hoffmann–Hug, Lemma 2.1, p. 147](https://www.renyi.hu/~carlos/quermass.pdf#page=5): for the fiber centroid $x$, the lift in $K$ of $y+M_Q(y)$ lies in a dimensional dilate of $x+M_K(x)$. Over $y+\frac12 M_Q(y)$ the fiber volumes are at least $2^{-k}|K_y|_k$ by convexity. Integrate and use (4). Their lemma does not require the rolling-ball assumption of their main theorem.

For a direct verification of (5), when $k=0$ use (4). Otherwise take $x$ to be the point over $y$ corresponding to the John center of $K_y$; translate this point to zero and make a linear change in the perpendicular coordinates so that $B^k\subset K_0\subset kB^k$. For $u\in M_Q(0)$ choose $(u,a),(-u,b)\in K$. Then $|a+b|\le2k$. For $\rho=1/(4(k+1))$, the fiber of $M_K(0)$ at $\rho u$ contains the intersection
$$
   ((1-\rho)B^k+\rho a)\cap ((1-\rho)B^k-\rho b),
$$
which contains a ball of radius $1/2$. Integrate over $\rho M_Q(0)$ and use (4), remembering that $|K_0|\lesssim_d1$ in these coordinates. This proves (5); the relative density $f$ is unchanged by this perpendicular normalization.

From (2), (4) and (5), a point of $Q_r$ with $v_Q(y)\ge C_d t/r^k$ belongs to $\pi_E(K[t])$. Therefore
$$
       \frac{|Q|_j-|\pi_E(K[t])|_j}{|Q|_j}
         \lesssim_d r+(t/r^k)^{2/(j+1)}
$$
by the [Bárány–Larman wet-volume bound, survey Theorem 6.3](https://www.renyi.hu/~barany/cikkek/rsurv.pdf#page=6), or directly in dimension one. Take $r=t^\gamma$ and integrate as before. This argument does not require interchanging a projection with the floating-body operation.

## 3. A fixed product, and a positive-measure family of directions

Assume $k\ge1$; when $k=0$ the ball gives the classical sharp exponent, also by the cap computation below with no cube coordinates. In $\mathbb R^j\oplus\mathbb R^k$ take
$$
                   P=a B^j\times[-b,b]^k,
$$
where $a,b>0$ are fixed. Let $v=(b,\ldots,b)$ and let $\theta_0=(a e_1,v)/\sqrt{a^2+kb^2}$; $e_1,\ldots,e_j$ are the standard vectors in the first factor. For all unit $\theta$ in a sufficiently small fixed neighborhood of $\theta_0$, and all sufficiently small $h>0$, the cap
$$
                   \{x\in P:\theta\cdot x\ge h_P(\theta)-h\}
$$
has volume $\lesssim h^{(j+1)/2+k}=h^{1/\gamma}$, where $h_P$ denotes the support function. Indeed the two support deficits are nonnegative. The ball coordinate lies in a cap of height $O(h)$, hence volume $O(h^{(j+1)/2})$ by slicing, while each interval coordinate lies within $O(h)$ of $b$ since each corresponding component of $\theta$ is bounded below.

We spell out why this affects a positive-measure set of projections, not just a distinguished direction. Let $E_0$ be the span of $\theta_0,e_2,\ldots,e_j$. For $E$ in a fixed open neighborhood of $E_0$ in the Grassmannian, $L_E=\pi_E|_{\mathbb R^j}$ is invertible onto $E$, with least singular value bounded below. For $u$ in a fixed spherical patch around $e_1$ in $\mathbb R^j$, the unit normal
$$
                 \theta(E,u)=\frac{(L_E^*)^{-1}u}{|(L_E^*)^{-1}u|}
$$
is close to $\theta_0$, by continuity. Here the adjoint is taken as a map from $E$ to $\mathbb R^j$. At the projected point $aL_E u+\pi_E(0,v)$ this is a supporting normal of $\pi_E P$. The points
$$
                 y=(a-\delta)L_E u+\pi_E(0,v),\qquad
                        0<\delta<h,
 \tag{6}
$$
are in $\pi_E P$ and have support deficit at most $h$ in that normal. This whole set has $j$-volume at least $c h$, uniformly on this open family of $E$, by the determinant bound and spherical coordinates (for $j=1$, a one-sided interval).

For $h=c_0 n^{-\gamma}$ with $c_0$ sufficiently small, each point in (6) is missed by the projected random hull with probability bounded below by a positive constant: it suffices that its indicated cap in $P$ be empty. The cap mass is at most $1/(2n)$, and the argument applies to both models. The events need not be simultaneous. Integrating over (6) and the open set of planes proves the required mean lower bound. Likewise for $h=c_0 t^\gamma$, each indicated cap has relative volume less than $t$, so its projection is cut away in that direction from $\pi_E(P[t])$. This gives the floating-body lower bound. The moment lower bound for every $p>0$ follows from the mean lower bound and the second moment upper bound by Paley–Zygmund.

Finally, for any prescribed $R>1$ choose $a,b$ with $1<\sqrt{a^2+kb^2}<R$ and use $K=\operatorname{conv}(P\cup B^d)$. On a smaller fixed patch around $\theta_0$, $h_P(\theta)$ exceeds $1$ by a fixed amount. The support and the projected points used above remain valid. Any point of the corresponding $h$-cap of $K$ can be written $(1-\beta)x+\beta y$ with $x\in P$, $y\in B^d$, $\beta=O(h)$ by that support gap, and $x$ in the $2h$-cap of $P$ for small $h$. Enlarging that product cap by distance $O(h)$ retains the same volume bound: in the first factor the longitudinal width is $O(h)$ and the transverse widths are $O(\sqrt h)$, and in the remaining coordinates all widths are $O(h)$. The previous lower proof therefore applies unchanged. This completes (1).
