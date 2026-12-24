# The bubble hypothesis and bubble complexity of the Brownian-net backbone

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r428.md). This is not peer review or formal verification.

The process here is the stationary **backbone** of the standard Brownian net. In particular the backwards arms in the question are not dual-net paths.

## 1. Statements

Use [Schertzer–Sun–Swart, *The Brownian web, the Brownian net, and their universality*, §8.2, pp. 70–72, preprint numbering](https://arxiv.org/pdf/1506.00724#page=71), denoted by SSS. Let $N$ be the space-time image of the paths from time $-\infty$. Use the following **intrinsic** path convention for the backbone, as in the time-reversal prescription after SSS (8.2):

* $S$ consists of splits: points through which two backbone paths are strictly separated for some open interval immediately afterwards.
* $M$ consists of mergers: the same definition with time reversed, again on the backbone.

At $z\in S$ let $\phi(z)$ be the first reunion of its forward leftmost and rightmost paths, or $\partial_+$ if none. At $z\in M$ reverse this definition, with cemetery point $\partial_-$. The two cemetery points map to one another. A finite mutual pair is the bottom and top of a bubble. The lifetime of a point is the absolute time difference to its image, possibly infinite. Write $\mathrm I.n$ for first entry into the cemetery pair in $n$ steps and $\mathrm{II}.n$ for first entry into a finite mutual pair in $n$ steps.

**Theorem.** With probability one:

1. There is no infinite sequence of distinct points $z_0,z_1,\dots$ with $\phi(z_i)=z_{i+1}$ for all $i$, or with $\phi(z_{i+1})=z_i$ for all $i$. Every orbit enters a mutual pair.
2. On the backbone each of the classes $\mathrm{II}.0,\mathrm{II}.1$ is dense. The union of all the classes $\mathrm I.n$ for $n\ge1$ and $\mathrm{II}.n$ for $n\ge2$ is locally finite in the plane.

This proves the bubble hypothesis and complexity assertions of SSS Conjectures 8.1 and 8.2 **for the intrinsic two-arm convention**, with local finiteness even for the indicated union. SSS describe ambient special-point types “that lie on” the backbone image, but then require reversal along the backbone paths themselves. If mere incidence with the image is used even for mergers, the prescribed map is almost surely undefined at some such points, as proved in §2; we do not identify these two readings. We also record the short deduction of SSS Conjecture 8.3 on potential most recent common ancestors from prior local equivalence and long-split finiteness. It is not a separate novelty claim.

The main estimate is that a small split requiring **two further expansions** of its lifetime interval is rare enough to sum over geometric scales. A single expansion need not be summable. At a deterministic time just before the split we look for either a long backwards survival, three nearby particles, or a second particle that manages both to meet the first family and to keep a descendant outside. For the last event we split according to how early or how close to the reunion the first contact is.

## 2. Prior inputs and conventions

We use these results about the standard net (variance one and extreme drifts $\pm1$):

* [Sun–Swart, *The Brownian net*](https://arxiv.org/pdf/math/0610625), in particular Theorem 1.5, Propositions 1.8, 1.12, 1.13 and 1.15, §§2.1–2.2 and the deterministic-time decomposition in the proof of Theorem 1.11. We use compactness of the path family, the image-set property, extremal paths and their finite-dimensional laws, and the Poisson and reversal laws of the backbone. See also SSS §§3–4.
* [Schertzer–Sun–Swart, *Special points of the Brownian net*](https://arxiv.org/pdf/0806.2326), denoted by SP, especially Theorems 1.7, 1.11–1.12 and Lemma 3.12 for special points, and Proposition 3.6 for the last corollary. For relevant-point counts compare SP Proposition 2.9 and SSS Proposition 4.7. We give the upper estimates needed below directly.

Here are consequences used throughout. Paths that stay in the backbone image for all times belong to the backbone; in particular we may concatenate at contacts, even at random times. Through any backbone point the extreme continuations exist: take finite maxima or minima (pointwise, using the image-set property), then use compactness and a countable dense time set. This works in both directions. All paths here through bounded regions remain finite on bounded time intervals; elementary bounds are recalled below. The intrinsic points in $S,M$ are respectively of types $(p,pp)_s$ and $(pp,p)$ by SP Lemma 3.12. Conversely any ambient $(p,pp)_s$ on the backbone is a backbone split, and its full forward extremes agree with the backbone extremes, by the continuation rule SP Theorem 1.12(d). At a split there is a nontrivial interval of separation, and if the extremes reunite the reunion is an intrinsic merger. The reverse assertions follow by backbone reversal.

At a deterministic time $h$ the positions are a Poisson process of intensity 2. Conditional on these positions, the future path families from them are obtained from a fresh net and are independent of the backbone past. Indeed, the deterministic-slice construction uses independent web increments before and after $h$, with all continuations allowed there; the decomposition from [Sun–Swart, (8.9)–(8.11)](https://arxiv.org/pdf/math/0610625#page=51) applies also to paths from the infinite past (or restrict first at an earlier deterministic time). By reversal the same conditional statement holds backwards. The extreme pair from each of the positions is a left-right Brownian pair. Given finitely many starting positions these evolve as in [Sun–Swart, §2.2](https://arxiv.org/pdf/math/0610625#page=23): in particular, pairs from distinct positions are independent until the first contact between the pairs, and same-handed paths are coalescing Brownian motions with common drift. Up to and after stopping times the consistent subsystem laws apply, by the Markov construction and continuity in starting positions (or approximate the stop from above by grid times). In particular, a specified pair after such a stop has its own pair law given the current state, even with other paths present. Deterministic-time restarts from positions measurable in the past use the same rules.

**Convention check.** The phrase about meeting points lying on the backbone in SSS must for (8.2) be understood as meeting of two backbone arms. Ambient points of type $(pp,p)$ that are merely touched by the backbone need not have a backwards split there. Indeed, at deterministic $h$ take an isolated backbone site $x$. The left paths from $x-2^{-j}$ coalesce with the left path $L_x$ from $x$ at positive times tending to zero relative to $h$, almost surely, by the Brownian hitting bound and summability (condition on the slice). Each contact is an ambient merger on the backbone. For large $j$, every backbone path through the contact comes from $x$ at $h$, by isolation and continuity uniformly on local paths. It therefore stays at or above $L_x$ before contact. A second distinct incoming backbone class would then give three incoming classes, counting the external path strictly below $L_x$ before contact, contrary to SP's structure theorem. Thus including all such ambient contacts would not even give the indicated reverse first-reunion map.

For clarity we will use the following two almost-sure bounds for the paths. Fix a bounded space-time box and $\gamma>0$.

* At dyadic $r\downarrow0$, every backbone path through this box moves by at most $r^{1-\gamma}$ from that point within time $C r^2$, eventually for each fixed $C$. Indeed use grid times of step $r^2$ and spatial mesh $r$. For each box grid cell bracket it by a left and a right web path started one time step before its bottom, at horizontal distances about $r^{1-\gamma}/2$ on the two sides. The chance either moves by $r^{1-\gamma}/4$ before the top plus $Cr^2$ is at most $C'e^{-c r^{-2\gamma}}$. Sum over $O(r^{-3})$ cells and use the containment property (Sun–Swart Proposition 1.8) on the good event. Apply reversal for the past. The same argument works for any fixed geometric sequence of $r$'s.
* For all sufficiently large integers $n$, paths through this box stay within horizontal distance $O(n)$ over time $2n$ in either direction. Use a pair of barriers started just before the box at $\pm 10n$ and Gaussian tails, and reverse. For a compact box this also yields boundedness over every fixed finite enlargement of the time interval.

These statements are simultaneous for countably many choices. The counting and existence events below can be taken in completed probability spaces. For example a split is the left endpoint of a separation interval of two backbone paths, so is witnessed with rational time strictly inside that interval. The path family is compact and restrictions, extrema through a point and first contacts have Borel descriptions (for extrema at rational times use maximization on a compact fiber; for a positive-length excursion use first contacts measured from a rational interior time). Equivalently one can test existence of finitely many distinct witnesses by projection in path space and use universal measurability.

## 3. Elementary pair and lifetime estimates

For a pair $L,R$ from one point put $D=R-L$. It is nonnegative, with drift 2 and bracket rate $2\mathbf1_{\{D>0\}}$. In particular
$$
                 \mathbb E D_\delta=2\delta,\qquad
                 \mathbb E D_\delta^2=o(\delta).                     \tag{1}
$$
For the second assertion use the first on $D_\delta\le\delta^{1/4}$ and the marginal Brownian tails on the complement. Until its first zero, from $d>0$ this gap is a Brownian motion of variance rate 2 and drift 2. With $\Phi$ the standard normal CDF, its survival to time $u$ is
$$
 S(d,u)=\Phi\big((d+2u)/\sqrt{2u}\big)
               - e^{-2d}\Phi\big((-d+2u)/\sqrt{2u}\big)
                 \le C d(1+u^{-1/2}).                                \tag{2}
$$
This follows by reflection and exponential tilting. Surviving until $u$ and ever reaching $[0,1]$ thereafter has probability at most
$$
                     C e^{-u}d/\sqrt u .                             \tag{3}
$$
Indeed after survival the hitting probability is at most $e^2 e^{-2D_u}$. Remove the drift up to $u$ with likelihood $e^{D_u-d-u}$ relative to drift zero, then use the driftless survival estimate.

Here and below $\mathcal E(\delta,v)$ denotes $D>0$ throughout $[\delta,v]$. By (1)–(2),
$$
                 \mathbb P(\mathcal E(\delta,v))
                      \le C\delta(1+v^{-1/2}),\qquad 0<2\delta<v.    \tag{4}
$$

**Long splits.** In any bounded box only finitely many splits or mergers have lifetime at least a given fixed $u>0$. For $u\ge1$ the probability of even one with *finite* lifetime at least $u$ is at most $C_B e^{-c u}$, where $C_B$ grows at most polynomially for boxes $[-n,n]^2$.

To see this, start with splits and partition time into intervals $(h,h+\delta]$ of deterministic mesh $\delta\downarrow0$. A split $z$ there is reached from a Poisson site $a$ at time $h$, eventually in the spatial projection of the box enlarged by one on either side. Its pair $L_a,R_a$ dominates the split arms outwards by concatenation. In time measured from $h$ it satisfies $\mathcal E(\delta,u/2)$ for $\delta<u/4$. If the lifetime is finite with reunion $w$, then $D_a$ also reaches $[0,1]$ after $u/2$ for all sufficiently fine meshes: at the time of $w$ the gap tends to zero. Indeed any subsequential limits of the bracketing backbone paths through $(a,h)$ pass through $z$, so at the time of $w$ they both pass through $w$. Here one may use any sequence of reaching ancestors, by compactness.

At each mesh count qualifying sites using (4), or (1) and (3) with $u/2-\delta$ for the finite-lifetime restriction. Sum over $O_B(1/\delta)$ times by the intensity-two law. Each finite list of distinct splits has distinct witnesses (site, mesh time) eventually: distinct times separate and distinct spatial positions at a common time have distinct nearby ancestors. Fatou's lemma gives the assertions, and reversal gives them for mergers. This proof uses only upper estimates, not the exact relevant-point intensity.

**Nesting.** If $z_1=\phi(z_0)$ is finite, then $\phi(z_1)$ is either $z_0$ or strictly farther back than $z_0$ in the orientation from $z_0$ to $z_1$, allowing a cemetery point. Indeed the two separated arms from $z_0$ are among the paths into $z_1$. At the time of $z_0$, either all those ancestors coincide there, giving the pair, or they are still separated. In the latter case if $z_2=\phi(z_1)$ is finite, every path through $z_1$ also passes through $z_2$. The same argument works reversed. Thus in a distinct forward chain the time intervals strictly expand, and each new split can reach the starting point and each new merger can be reached from it (concatenate or extend the previous chain paths).

A chain of bounded lifetimes is then impossible by the box bounds and long-split finiteness. A chain of unbounded finite lifetimes starting in a fixed box would require, for arbitrarily large integers $n$, points of finite lifetime at least $n$ inside a box $[-C n,C n]^2$, by taking the integer part of the lifetime and using the path bound. This is excluded by (3) and Borel–Cantelli. This proves the forward assertion and entry into mutual pairs, since strict expansion precludes longer cycles.

## 4. Two further expansions are locally rare

Call a split $z$ **deep** if its lifetime is finite, $z_1=\phi(z)$ does not map back to $z$, and either

* $\phi(z_1)=\partial_-$, or
* $z_2=\phi(z_1)$ is finite and $\phi(z_2)\ne z_1$ (possibly $\phi(z_2)=\partial_+$).

Define deep mergers by reversal. We show these sets are locally finite.

### 4.1. Geometric alternatives and the deterministic mesh

Fix a box, and dyadic $r\downarrow0$. Write
$$
 \gamma=1/64,\quad H=r^{2-8\gamma},\quad
 w=r^{1-\gamma},\quad W=r^{1-5\gamma}.
$$
Consider a deep split $z=(x,t_0)$ in the box with reunion $z_1=(x_1,t_1)$ and
$$
                        r^2\le t_1-t_0\le4r^2.
$$
Use the almost-sure small-time path bounds of §2 at scales $r$ and $\sqrt H$. In particular the relevant displacements over $5r^2$ and $2H$ are eventually at most $w$ and $W$, respectively (use a smaller exponent loss if needed, and a slightly enlarged box). All assertions that use these bounds are restricted to good scales, which almost surely include every sufficiently small one.

Use the mesh $(h,h+\delta]$ containing $t_0$ with $\delta\downarrow0$, and measure pair times from $h$. The reaching site $a$ at $h$ from §3 has the event
$$
                E=\mathcal E_a(\delta,v),\qquad v=r^2/2.
$$
Since the reverse arms from $z_1$ are still separated at $t_0$, among the ancestors of $z_1$ there is a site $y\ne x$ at $t_0$. Its chosen incoming path gives a second site $b$ at $h$, distinct for all sufficiently fine meshes, with $|b-a|\le Cw$.

**Long reverse interval.** If the reverse lifetime of $z_1$ is at least $H$ (including infinity), take as two sites at $h$ the two reverse extremes from $z_1$. At $t_0$ they bracket $x$ and are different; at $h$ both are within $Cw$ of $a$. They are separated going backwards for at least $H/2$, for small $r$ and sufficiently fine meshes. If both sites differ from $a$ we are in the three-site alternative below. Otherwise take the other for $b$. The two outward reverse extremes from $a,b$ must then stay apart for at least $H/2$.

**Short reverse interval.** Otherwise $z_2$ is finite with time $t_2<t_0$. Every path through $z_1$ passes through $z_2$. By the second expansion, at time $t_1$ some path from $z_2$ is at $x'_1\ne x_1$. Its position $y'$ at $t_0$ cannot be $x$ since all paths through $z$ pass through $z_1$. At time $h>t_2$ this path too is within $CW$ of $a$, by the common starting point at $t_2$ and the small-time bounds. If $y'\ne y$, there are at least three sites including $a$ within $CW$ of $a$ at $h$. Otherwise concatenate at $y$ so that **the same** $b$ has paths both to $x_1$ and to $x'_1$.

In this last alternative, reflect if necessary so that $y<x$. Then $x'_1<x_1$: the path reaching $x'_1$ cannot touch either arm from $z$ between $t_0$ and $t_1$, or it would be continuable from $z$. For sufficiently fine meshes $b<a$. Denote the first contact time of $R_b$ with $L_a$ by $\tau$. Put $u=t_1-h\in[r^2,5r^2]$. The two paths from $b$ give
$$
              \tau\le u,\qquad L_b(u)<L_a(u),\qquad D_a(u)\to0.     \tag{5}
$$
Indeed $R_b(u)\ge x_1\ge L_a(u)$, and $L_b(u)\le x'_1<x_1$ while $L_a(u)\to x_1$ by compactness as in §3. Moreover $D_a$ dominates the original arm gap throughout the interval from $t_0$ to $t_1$.

At any mesh there are $O(1/\delta)$ grid times and the possible $a$ are in a fixed bounded interval. We estimate the probability of at least one witness by summing expectations using the ordinary Poisson factorial moments at each grid time. Constants may depend on the original box. No independence between times is used.

* The three-site alternative costs $O(W^2/r)$ by (4), since the event $E$ given the positions costs $O(\delta/r)$.
* The two-site long reverse alternative costs $O(w^2/(r\sqrt H))$: the forward condition $E$ and the backward paths are conditionally independent given the slice, and (2) bounds the reverse two-site survival by $C w/\sqrt H$. The latter uses the left path from the left site and the right path from the right site; their gap until meeting has drift 2.

The bounds are $O(r^{1-10\gamma})$ and $O(r^{2\gamma})$, respectively. It remains to sum the case (5). The following estimates are at a **single** grid time and for fixed $a$, already integrated in $b<a$ (up to the constant intensity factor).

### 4.2. First contact of two families

Set
$$
       \alpha=1/8,\qquad s=r^{2+2\alpha},\qquad e=r^{2+4\alpha},
       \qquad U=5r^2 .
$$
Take $r$ small enough that $s<v/2$, $2e<v/2$, and subsequently $2\delta<s$. Write $E_s=\mathcal E_a(\delta,s)$. For events concerning the entire $a$-pair and the $b$-pair stopped at $\tau$, we may sample independent pairs and stop the second at contact. This follows from independence before contact and the autonomous continuation of the $a$-pair at contact (§2). We use this stopped identity, **not** independence of both full pairs.

**Early contact $\tau\le s$.** In the independent representation write $R_b=b+\widetilde R$ with a common test path $\widetilde R$ from zero when integrating over $b$; only first moments are being computed. The length of possible starting positions is bounded by $\sup_{t\le s}|\widetilde R(t)|+\sup_{t\le s}|L_a(t)-a|$. Thus
$$
 \int_{b<a}\mathbb P(E,\tau\le s)\,db
       \le C\delta\,\sqrt s/r
             +\mathbb E\big[\mathbf1_E\sup_{t\le s}|L_a(t)-a|\big].
$$
On $[0,\delta]$ the last product has expectation $O(\delta/\sqrt r)$ by Cauchy–Schwarz and (4). For the subsequent increment, given $D_a(\delta)=d>0$, kill the gap on hitting zero. At time $s$ its remaining survival probability to $v$ is bounded by $C h_0(D_a(s))/r$, by (2), where $h_0(d)=1-e^{-2d}$ is the probability of surviving forever. Reweighting by $h_0$ therefore bounds the conditional expected product for the increments by
$$
                      (C/r)h_0(d)(d+\sqrt s).                       \tag{6}
$$
Indeed the center of the two paths until killing is an independent driftless Brownian motion of variance rate $1/2$. Under conditioning the gap to survive forever, its generator is $\partial^2+2\coth(d)\partial$. Its expected supremum over a time interval of length $s\le1$ is at most $C(d+\sqrt s)$: the drift of its square is at most $C(1+d^2)$, giving the second moment bound by Gronwall, and the gap is a nonnegative submartingale so use Doob's inequality. These bounds follow also by first stopping in compact subintervals of $(0,\infty)$ and then removing the stops under survival. This proves (6). By (1) and $h_0(d)\le2d$ we obtain
$$
 \limsup_{\delta\downarrow0}\delta^{-1}
        \int_{b<a}\mathbb P(E,\tau\le s)\,db
               \le C\big(\sqrt r+\sqrt s/r\big).                     \tag{7}
$$

**Later contact, with room before reunion.** If $s<\tau\le u-e$ then the two left paths have not coalesced by $\tau+e$ by (5). Require only $E_s$ up to $\tau$. At contact the left-left separation is $D_b(\tau)$, so conditional on the joint past to $\tau$ the survival cost is bounded by $C D_b(\tau)/\sqrt e$, by the driftless hitting bound. Thus the probability for fixed $a,b$ is at most
$$
 \frac C{\sqrt e}\mathbb E[\mathbf1_{E_s}\mathbf1_{\{s<\tau\le U\}}D_b(\tau)]
                     \le C\,\frac{\delta}{\sqrt s}\frac{U}{\sqrt e}.
$$
For the second bound use the independent stopped representation. Given the entire first pair, $\tau\wedge U$ is a bounded stopping time for the independent second pair with a fixed moving boundary; its expected gap at this stop is at most $2U$. Integrating over $|a-b|\le Cw$ and dividing by $\delta$ costs at most
$$
                            C w U/\sqrt{s e}.                         \tag{8}
$$

**Near reunion.** Suppose $u-e<\tau\le u$. For $\eta>0$ let $\sigma_\eta$ be the first time in $[v,U]$ with $D_a\le\eta$, or $+\infty$ if none. For the actual split, for all sufficiently small $\eta$ and then all sufficiently fine meshes,
$$
                      u-e\le \sigma_\eta\le u .                     \tag{9}
$$
The lower bound uses the strictly positive minimum of the original arm gap on $[t_0+r^2/4,t_1-e]$; the upper bound follows from (5). Thus $|\sigma_\eta-\tau|\le e$. This replacement is essential: $u$ itself is not a deterministic time, nor a function solely of the $a$-pair at the mesh.

In the independent stopped representation the contact implies
$$
                     b=L_a(\tau)-\widetilde R(\tau).
$$
For fixed sample paths and finite $\sigma_\eta$, these values lie in the range of $L_a-\widetilde R$ on $[\sigma_\eta-e,\sigma_\eta+e]\cap[0,U]$, an interval lying after $s$. Its length is at most the sum of the two moduli of continuity over lags $2e$ on $[s,U]$. Conditional on $E_s$ the future increments of each of these two individual paths have Brownian laws with unit absolute drift. The expected modulus is at most $C\sqrt{e\log(2+U/e)}$, by covering with $O(1+U/e)$ intervals of length $4e$ and integrating the Gaussian maximum bound. Consequently the integral in $b$ of the probability of $E_s$, $\tau\le U$ and $|\tau-\sigma_\eta|\le e$, divided by $\delta$, costs at most
$$
                          C\sqrt{(e/s)\log(2+U/e)}                    \tag{10}
$$
uniformly in $\eta$, by (4).

### 4.3. Summation

After summing over grid times and integrating over the bounded range of $a$, the costs (7), (8), (10) are respectively
$$
 O(r^{1/2}+r^\alpha),\qquad
 O(r^{1-\gamma-3\alpha}),\qquad O(r^\alpha\sqrt{\log(2/r)}).
$$
In taking limits, at each mesh take the union of the deterministic witness events estimated above: three sites, long reverse survival, early contact, later contact with the left paths distinct for $e$ more time, or contact near $\sigma_\eta$. Existence of a deep split at a good scale implies this union for every sufficiently small $\eta$ and then every sufficiently small $\delta$, by (5) and (9), even if the selected alternative varies. Hence the bounds transfer by taking lower limits of events, first along $\delta\downarrow0$ and then $\eta\downarrow0$. All five bounds are summable over dyadic $r$. Almost surely there are therefore no such small deep splits in a fixed box for all sufficiently small scales. The long-split bound and reversal finish local finiteness of deep points.

These points together with those of infinite lifetime are exactly the classes claimed locally finite. A distinct inverse chain, after discarding at most two initial cemetery points, has decreasing lifetimes, and its points can all be connected by paths to or from its first finite point by nesting (every earlier expansion contains the previous arms). They stay in a bounded box after discarding at most one infinite lifetime. All but finitely many are deep, impossible. This completes part 1 of the theorem and the local-finiteness part of part 2.

## 5. Dense simple and one-step bubbles

We produce both kinds of points arbitrarily soon after a deterministic-time backbone seed. The proof uses a competition among disjoint scales, not independence between nested trials.

### 5.1. A small split with controlled position

For a pair from a common point let $T_b$ be the first time its gap hits $b>0$. Then $\mathbb E T_b\le b/2$ by stopping (1)'s drift identity. We claim, for absolute constants $c,C>0$ and small $r$,
$$
 \mathbb P\left(T_r\le Cr^2,\quad
     \sup_{0\le t\le T_r}\left|\tfrac{L_t+R_t}2-L_0\right|\le r/2\right)
                          \ge c r .                                \tag{11}
$$
First $\mathbb P(D_t>0)\le C_0\sqrt t$ for $0<t\le1$. To see this, use Itô's formula on $S(D_u,t-u)$ from (2), up to $t-\epsilon$. Its drift vanishes off zero, and at zero is $2\partial_d S(0,t-u)\le C(1+(t-u)^{-1/2})$ since the bracket rate there is zero. The formula is smooth to the boundary at positive remaining time, and Fatou's lemma as $\epsilon\downarrow0$ gives the bound. Therefore
$$
     2t(1-\mathbb P(T_r\le t))
         \le \mathbb E D_{t\wedge T_r}
         \le r\mathbb P(T_r\le t)+C_0r\sqrt t .
$$
Take $t=Cr^2$ with fixed $C$ sufficiently large. This yields the required order for the hit. Conditional on the gap path, the center is a Brownian motion run at a clock of speed between $1/2$ and 1. This follows directly from [Sun–Swart, Lemma 2.2 and (2.2)–(2.8)](https://arxiv.org/pdf/math/0610625#page=20): the clocks use the difference of the independent moving drivers, and the center uses their independent half-sum and the common driver at coincidence. Thus the additional confinement costs at most a fixed factor, proving (11).

### 5.2. Success in an excursion

Take a backbone site at deterministic time $h$ and its outer pair $L,R$. Use the filtration of past paths and web increments up to time $t$. The strong Markov statements about the ongoing pair at stops for this filtration follow also by approximating the stop from above by deterministic grid times, by §2 and the Feller property. Whenever we add a new path at a random position we will do so at a countably valued grid time, not assume a fresh entire net at an arbitrary random point.

Suppose the outer pair has just attained gap $4r$ from below during a positive excursion. With conditional probability at least $c r$ the gap returns to zero before reaching $8r$, with the following extra feature: inside the excursion a second split has occurred whose forward extremes first reunite at that same outer return.

Indeed round the hitting time up to the next time on a deterministic grid of step $r^2$. With conditional probability bounded below, up to this time the gap stays in $[3.5r,4.5r]$, by independent Brownian motion away from zero. At that grid time start a new left path $L'$ from the right endpoint. The new right path is the continuation of $R$. The pair $L',R$ and the outer $L$ run independently until contact between the groups. By (11) and independent confinement of $L$ within $r/2$ of its grid-time position, with conditional probability at least $c r$ the new gap reaches $r$ in time $Cr^2$ with the stated center confinement. During this event the outer gap stays between $2r$ and $6r$ and there is no contact of $L$ with $L'$.

Now, with probability uniformly bounded below, $L'$ meets $L$ before $R$, without the outer gap reaching zero or $8r$. For example, over $r^2$ keep the two outer motions within $r/8$ of their respective current positions and drive $L'$ within $r/8$ of a line moving left by $6r$, until first contact. This costs a fixed positive probability by Brownian scaling with bounded scaled drifts and independence up to contact. The left paths coalesce, and from the resulting outer gap at most $6.25r$ the chance of returning to zero before $8r$ is bounded below by the drifted Brownian exit formula. This verifies the conditional claim. The secondary split is the last coincidence of $L',R$ before their gap first reached $r$. From there their continuations are the extremes by concatenation and containment, and they remain separated up to the outer return. All these paths are backbone paths by deterministic-time restart and hopping.

### 5.3. Competing scales

Fix a small $r_1$, and take $m$ levels $r_j=r_1\,3^{1-j}$. Set $a=4r_m$. Starting at gap zero, run one cycle until first hitting $a$ and then first returning to zero. The cycle may last forever. Conditional on the past at its start, its duration $V$ obeys, for each $T>0$,
$$
                  \mathbb E(V\wedge T\mid\text{past})\le C_T a         \tag{12}
$$
by $\mathbb E T_a\le a/2$ and integration of (2). After hitting $a$, the probability to reach $4r_j$ before return is
$$
                   \frac{1-e^{-2a}}{1-e^{-8r_j}}\ge c\,a/r_j.
$$
Apply §5.2 on first reaching that level. Each successful trial has cycle maximum in $[4r_j,8r_j)$, so the successes are disjoint for different levels within a cycle. Consequently a cycle succeeds with conditional probability at least $c m a$. Success is determined by return, and entails a secondary split in the positive excursion that ends the cycle.

Restart on each return until success or nonreturn. The probability of needing the $k$-th cycle is at most $(1-cma)^{k-1}$. Thus the expected sum of the truncated durations in (12) up to and including the final cycle is bounded by $C_T/m$. On failure to have a completed success within time $T$ the sum is at least $T$, except on the null event of infinitely many attempts. Let $m\to\infty$. Almost surely there is such an excursion completed before $h+T$ for each $T>0$, by first taking a countable sequence of horizons.

Finally, for all sufficiently short times after $h$, any backbone path visiting the immediate neighborhood of the seed comes from that seed at $h$, by isolation and local uniform continuity. Both outer extremes stay in the neighborhood. For any of the successful excursions completed there, let $z_*$ be the initial split of the excursion and $w_*$ its return. The pair gives the forward extremes from $z_*$: paths through it may be continued from the seed. Every path through $w_*$ comes from the seed and hence passed through $z_*$, and the outer arms stayed apart between them. Thus $z_*,w_*$ are a mutual pair. The secondary split maps to $w_*$ but is not $z_*$, so it is of class $\mathrm{II}.1$. This reasoning applies simultaneously to the countably many seeds at rational time slices. These points are dense in the backbone by continuity of the paths. Both asserted classes are therefore dense, completing the theorem.

## 6. Potential most recent common ancestors

Consider SSS (8.3) with all net paths from time zero: meeting points of two such paths that are strictly ordered on the entire preceding interval $(0,t)$. This set is locally finite in $\mathbb R\times(0,\infty)$, as in SSS Conjecture 8.3. Here is the direct consequence of earlier results.

Fix $0<u<T$ and a bounded spatial window; look at meeting times in $[u,T]$. The path pieces on $[u/2,t]$ witnessing any such meeting are contained in some bounded space-time rectangle, simultaneously for this window. For example take left and right barriers from times before $u/2$ to exclude entrance from arbitrarily far on either side: a left path from far on the right stays to the right of the window throughout $[u/2,T]$ and forbids crossing from its right to its left, and symmetrically on the other side. Such barriers exist by Gaussian tails and containment. It therefore suffices to work in each fixed rectangle $[-n,n]\times[u/2,T]$.

In the stationary backbone image even arbitrary continuous path segments in such a rectangle which stay in the image, meet in the window and are strictly ordered from $u/2$ until meeting, witness intrinsic mergers of reverse lifetime at least $u/2$. Indeed they can be extended at each end by backbone paths and the image-set property applies. Thus the number of such meeting points is finite by §3. This finiteness is a property of the image in the rectangle alone (existence of any fixed finite list of distinct witnesses is a path-space projection as in §2). By [SP, proof of Proposition 3.6, (3.3)](https://arxiv.org/pdf/0806.2326#page=31) the image of the net from time zero restricted to the rectangle has equivalent law to that of the backbone there. Hence the same finite bound in the almost-sure sense applies to that image, which contains the required path pieces. Countably many windows suffice.
