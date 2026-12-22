# Alternate elementary proof of the proportional Rademacher–Vempala obstruction

The two-plane analytic lead and fixed-dimensional shallow-waist companion are already kernel-complete. This note gives a distinct, potentially much easier proof of the remaining proportional-dimensional companion, avoiding Gaussian column singular values entirely.

For 0<γ<1 choose an integer J≥1/(1−γ), δ=8^{−J}, η=δ²/1000, α=1/2+100η. Let m=2n and use the analytic homogeneous gauge
$$
 f_m(t)=\frac{\alpha}{m}(1-(1-t^2)^m),\qquad
 g(x)=\|x\|(1-f_m(\langle e,x\rangle/\|x\|)),\quad g(0)=0.
$$
Let T={g≤1}. Since 0≤f≤α/m, it contains the unit ball and is contained in the ball of radius R=(1−α/m)^{-1}; it is even and positive homogeneous with positive continuous analytic radial function. A polynomial boundary equation is
$$
 P(x)=\|x\|^2 A(x)^2-\|x\|^{4m},\quad
 A(x)=(1-\alpha/m)\|x\|^{2m}+(\alpha/m)(\|x\|^2-\langle e,x\rangle^2)^m.
$$
At x≠0, P=||x||^{4m}(g²−1); on P=0 radial derivative equals 2||x||^{4m}>0. Thus the boundary is regular analytic.

## Convexity on good linear subspaces

For u∈[0,1], h_m(u)=u−(1−(1−u)^m)/m is increasing and convex, by the Lipschitz bound |a^m−b^m|≤m|a−b| on [0,1] and convexity of powers. Thus h_m(t²) is convex for |t|≤1. Consequently αt²−f_m(t) is convex and its Jensen inequality bounds the f_m Jensen gap by weighted variance αpq(t−u)². For nonzero x,y write r=||x||,s=||y||,w=r+s,d=||x+y||. If α ell(v)²≤β||v||² on the subspace, where ell(v)=<e,v>, applying this to x/r−y/s and the weighted variance identity gives
$$
  r f_m(\ell(x)/r)+s f_m(\ell(y)/s)-w f_m(\ell(x+y)/w)
  \le \beta(w^2-d^2)/w\le 2\beta(w-d).
$$
Since f increases with |t| and is bounded by α/m, the perspective error w f(A/w)−d f(A/d) ≤ (α/m)(w−d). Hence g(x+y)≤g(x)+g(y) whenever 2β+α/m≤1, which holds for β=α(1−δ²) and all sufficiently large n.

If the distance of e to the sampled span S is at least δ, then every v∈S satisfies ell(v)²≤(1−δ²)||v||² by projection onto its one-dimensional span. Thus the full sampled linear section is convex, and consequently all subset/affine sections are convex.

## Probability (no Gaussian matrices)

For any fixed family of k sampled vectors the span dimension is at most k. Uniform ball probability of the δ angular tube around a fixed subspace is at most 2^n δ^{n−k} by enclosing in orthogonal rectangle and inscribing product balls of half radius. Orthogonal invariance of iid samples from a uniform ball and averaging the fixed test axis over an independent ball point show the same bound on the probability that the random span lies within δ of the fixed axis. For T between balls of radii 1,R, its normalized uniform law is dominated by R^n times the uniform outer-ball law, hence iid k law by R^{nk}. Since m=2n and k≤n, Bernoulli gives (1−α/m)^k≥1−kα/m≥1/2 and R^k≤2. For k≤γn, J(n−k)≥n and the final bound is
$$
 R^{nk}2^n\delta^{n-k}\le 4^n8^{-J(n-k)}\le2^{-n}.
$$

## Persistent volume-distance waist

Use axial coordinates (z,y). Let h=√(η/n), positive band z∈[h,(1+η)h], and transverse annulus 1+η²/(4n)<||y||≤1+η²/(2n). Then z²∈[η/n,4η/n], r=√(z²+||y||²) is at least 1 and at most 1+3η. For t²≤1, Bernoulli and the elementary quadratic upper bound (1−q)^m≤1−m q+m²q² yield
$$
 \alpha t^2(1-m t^2)\le f_m(t)\le\alpha t^2.
$$
Here m t²≤8η. From α=1/2+100η, η≤1/200,
(1/2+η)r≤α(1−8η), so r f_m(z/r)≥(1/2+η)z².
Also r−||y||≤z²/2. Hence g≤||y||−η z²≤1−η²/(2n) on the peak slab, and the same holds after axial reflection. The translated axial band z−(1+η/2)h has squared height ≤η³/(4n). There g≥r−α z²/r≥||y||−z²>1, so that translate is disjoint from T.

Every convex D either misses one of the reflected peak points or contains the vertical segment and therefore the translated waist point, which lies outside T. Consequently the peak slab is covered by T△D and two measure-preserving preimages of T△D, so volume of T△D≥one-third peak-slab volume, with no measurability restriction on D.

For d=n−1, power gap b^d−a^d≥d(b−a) with a≥1 implies annulus volume at least η²/8 times transverse unit ball volume. Slab length is ηh. Hence distance numerator ≥η³h V_d/24. On the other hand T lies in the Euclidean ball with R^n≤2; slicing the unit ball and bounding (1−z²)^{(n−1)/2}≤exp(−(n−1)z²/2) gives V_n≤√(2π/(n−1)) V_d≤4 V_d/√n. Thus volume(T)≤8 V_d/√n and relative distance≥η³√η/192>0 independent of n.

The exact proof is independent of the original near-critical quartic/Gaussian singular-value approach; manuscript claim (existence of such bodies for every fixed γ) is unchanged. Current source drafts: SaturatedGauge/Body/Waist/BallVolume/Distance/Section/Parameters/Complete and Dec23Tuple* by collaborating lanes. Only strict-compiled modules should be published as checked. Note: this does NOT formalize the separate exact sampled-span crossover of the original hourglass.
