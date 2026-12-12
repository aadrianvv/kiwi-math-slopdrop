# A strict gain over the greedy exit exponent for cones

Let $d\ge2$, and let $K\subset\mathbb R^d$ be a closed convex pointed cone with nonempty interior. The order is given by differences in $K$. Write $U=\mathbb R^d\setminus K$ and let $\lambda_1$ be the first Dirichlet eigenvalue of the negative spherical Laplacian on $U\cap S^{d-1}$. Put
$$
 p=\sqrt{\lambda_1+(d/2-1)^2}-(d/2-1).
$$
For standard Brownian motion, the cone-order exponent of the [universality note](../../p5d-fixed-covariance.md) satisfies
$$
 \gamma_K(I_d)>p/2.
$$
This improves the exponent produced by the greedy Brownian entrance procedure for each fixed cone. For covariance $\Sigma>0$ first replace $K$ by $\Sigma^{-1/2}K$. In particular, if this transformed cone is a planar wedge of angle $0<\alpha<\pi$, then
$$
 \gamma_K(\Sigma)>\frac{\pi}{2(2\pi-\alpha)},
$$
by the first eigenvalue on an interval of length $2\pi-\alpha$.

The proof is the clipping argument of the [planar note](planar-lower.md). We give the changes, including the entrance estimates.

## The exit law

Fix $v\in\operatorname{int}K$ and write $Z(t)=B(t)-v$ for standard Brownian motion started at $-v$. Let $\tau$ be its exit time from $U$. Then
$$
 \Pr(\tau>t)\sim c_v t^{-p/2},\qquad c_v>0 .
$$
This is the classical cone exit asymptotic of DeBlassie (1987) and [Bañuelos and Smits (1997)](https://doi.org/10.1007/s004400050111), in the form stated explicitly in [Denisov and Wachtel (2015), p. 3, equations (1)–(3)](https://arxiv.org/pdf/1110.1254). The spherical domain here is connected and regular. Indeed a linear functional strictly positive on $K\setminus\{0\}$ identifies its section in the positive hemisphere by central projection with a compact convex body of full relative dimension. Its boundary is Lipschitz, and the spherical exterior is connected, since every exterior point there can be continued away from the convex body to the equator and thence to the opposite hemisphere. The domain contains a hemisphere, so $0<p\le1$ by domain monotonicity and the degree-one eigenfunction on a hemisphere.

We need a uniform chance to steer the path after surviving to time $R^2$. There is a compact set $H\subset U$ such that
$$
 \Pr(\tau>R^2,\ Z(R^2)/R\in H)\ge c R^{-p}\quad(R\ge1).                 \tag{1}
$$
Indeed, the survival probability is bounded above and below by constant multiples of $R^{-p}$ throughout this range. Set $t=R^2$. If $\|Z(t)\|>A R$ for $A>2\|v\|$, at least one of the increments over $[2^{-j-1}t,2^{-j}t]$, $j\ge0$, exceeds $c_0 A R 2^{-j/4}$ in norm, for a sufficiently small absolute $c_0$. On survival, we can charge this to survival to the beginning of that interval followed by an independent Gaussian increment. The total probability is at most
$$
 C R^{-p}\sum_{j\ge0}2^{(j+1)p/2}\exp(-c A^2 2^{j/2}).
$$
Take $A$ sufficiently large. Also the law of $Z(t)/R$ restricted to survival has density bounded by $C R^{-p}$, by imposing survival only to $t/2$ and using the Gaussian density for the second half. In the fixed ball of radius $A$, the volume of the interior strip of $U$ within distance $\eta$ of its boundary tends to zero with $\eta$. Removing this strip for small $\eta$ proves (1).

It follows that any fixed open ball with closure in $U$, dilated by $R$, can be visited before exit with probability at least $c R^{-p}$. Likewise the exit position can be required to lie in $R$ times any fixed open neighborhood of any given nonzero point of $\partial K$, with at least this probability. In fact, after (1), Brownian scaling and full support allow steering along polygonal paths in $U$, uniformly over the compact starting set by a finite covering. For the exit assertion, end the path in the interior of $K$ after crossing within the specified neighborhood, keeping the path strictly in $U$ until it reaches that neighborhood. The two steering conclusions also hold with constant positive probability from any fixed compact starting set inside $U$ in scaled coordinates.

## A corridor in every cone

Take a bounded transverse section of $K$ through $v$. Intersect it with a line through $v$ to find two nonzero boundary rays on whose positive span $v$ lies in the relative interior. By scaling the two boundary points separately obtain $x,y\in\partial K$ with $(x+y)/2=v$. Put $z=(x-y)/2$. Then
$$
 z\in U,\qquad y+z=v,\qquad x-z=v.
$$
Indeed if $z$ belonged to $K$ then $x=v+z$ would be interior. This realizes the geometric role of the two perpendicular exits and the intermediate ball in the planar proof.

Use the same stopped greedy pieces with displacement in $v+K$, and require every step of an anchored chain to lie in $v+K$. The number of steps is finite by applying any linear functional strictly positive on $K\setminus\{0\}$, and the step condition is preserved on deleting points. With $R=k^{1/p}$ the same union bound and truncated expectation now give
$$
 \Pr(T_k>A k^{2/p})\le C A^{-p/2}.
$$
Hence (2) of the planar proof holds with the Euclidean norm and scale $R$, for some fixed $C_0$.

Choose $\eta>0$ so small that the closed ball of radius $2\eta$ about $z$ lies in $U$ and the closed ball of radius $4\eta$ about $v$ lies in $K$. Fix $D$ so large that $32C_0<D\eta$. In each piece measure position from its start and subtract $v$, so it starts at $-v$. Among the first $k$ pieces require an exit within $DR\eta$ of $DRy$. In the second group of $k$ require a special piece which reaches the closed ball of radius $DR\eta$ about $DRz$, performs the 32 inserted blocks of the planar proof, then exits within $DR\eta$ of $DRx$. The steering estimates with $R^p=k$ give individual probabilities at least $c/k$ for the first exit and the special-piece entrance. The inserted blocks remain within $2DR\eta$ of $DRz$ on their displacement caps. This ensures survival during insertion, and a uniformly positive conditional chance of the prescribed final exit.

Every inserted point, measured from the beginning of the first group, belongs to $v+K$. Indeed the first prescribed exit and the position in the special piece contribute $DR(y+z)$ up to $3DR\eta$ error, hence an element of $K$, in addition to the greedy translation vectors and other increments in $K$. From the inserted points to the final special exit the differences are $DR(x-z)$ up to $3DR\eta$ error. These lie in $v+K$ as well after increasing $D$ so that $\|v\|\le D\eta$. Later greedy steps preserve this. Thus the same bonus event (3) and clipping induction give anchored chains of $k^{1+\epsilon}/8$ steps with probability bounded below at time $O(k^{2/p})$. In a unit interval the positive functional used above increases by at least its value on $v$ per step. The oscillation estimate gives the same logarithmic thinning as in the planar proof, so $\gamma_K(I_d)\ge (1+\epsilon)p/2$ for some $\epsilon>0$ depending on the cone.
