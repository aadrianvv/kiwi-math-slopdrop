# The entire path family of the covering branching-coalescent

Research draft. This is [Swart's Banff notes, §5.3, Conjecture 5.8](https://www.ceremade.dauphine.fr/~toninelli/Banff_lecture_notes_Jan.pdf#page=93), with the interpolation convention specified below. It is **not** the biased annihilating branching process itself. The result concerns all graphical paths, not only occupied sets from a prescribed start.

## 1. Statement and method

On $\tfrac12\mathbb Z$ use independent Poisson clocks. At each integer, at rate $p$, put one arrow to a uniformly chosen neighbor at distance $1/2$. At each strict half-integer, at rate $1-p$ put one such arrow, and at rate $p$ put arrows to **both** neighbors. Every arrow event blocks vertical continuation at its tail. An open path follows one of the offered arrows at each event at its current site, staying there until the event. Use all forward paths from arbitrary starts and also bi-infinite paths. Let $U_p$ be their interpolated closure, in the forward path space of [the notes, §§2.6–2.8](https://www.ceremade.dauphine.fr/~toninelli/Banff_lecture_notes_Jan.pdf#page=31): continuous path graphs in squeezed space, including the compactification at infinity, with the induced Hausdorff topology.

**Theorem.** As $p\downarrow0$ the random compact path collection
$$
                \Theta_p U_p,\qquad
                \Theta_p(x,t)=(p x,\tfrac12p^3 t)
$$
converges in law in the Hausdorff topology on compact path collections to the standard Brownian net $\mathcal N$ (variance one, extreme drifts $\pm1$).

The microscopic step paths are not literally elements of the continuous path space. For definiteness interpolate a jump at time $v$ to site $j$ by replacing the step on $[v,v+\min(1,(v'-v)/2)]$ by linear motion from the old site to $j$, where $v'$ is the next event at $j$. Thus interpolation is completed before the next jump; use the post-event convention at the initial instant. In unscaled space this changes positions by at most $1/2$ at any time. Equivalently one may take closed step graphs in the ambient space of compact subsets of squeezed space and then take the compact collection closure there: their distance to these continuous graphs tends uniformly to zero after scaling. The same limit holds for any interpolation giving a compact family with uniformly vanishing scaled displacement from the steps.

We use [Sun–Swart, *The Brownian net*](https://arxiv.org/pdf/math/0610625), denoted SS, particularly the hopping characterization (Theorem 1.3), the left-right pair and finite-system construction (§2), and the image-set property (Proposition 1.13). The topology on forward continuous paths is the usual one used there (convergence of start times and convergence at converging times in the domains, in squeezed space). Swart already gives the single-edge scaling heuristic immediately after Conjecture 5.8. Compare the noncrossing convergence criteria of [Schertzer–Sun–Swart, Theorem 6.11](https://arxiv.org/pdf/1506.00724#page=53) and the different discrete systems of [*Universality of the Brownian net*, Theorem 1.1 and Remark 1.5](https://arxiv.org/pdf/2401.09370#page=5). Our upper inclusion uses a one-interval hit comparison and the image-set property instead of joint dual-wedge convergence. In this covering system the dual has a small extra killing term at a singleton; it is favorable for this comparison.

## 2. Extremal skeleton

Take paths from deterministic scaled times and lattice positions converging to prescribed positions, with a common rounding at identical starts. A rightmost path always chooses the right arrow at a split, and a leftmost the left. Use sign $\sigma=+1$ or $-1$ respectively. Any path at or to the left of a rightmost path cannot cross to its right; the reverse holds for leftmost paths. These facts refer throughout to the underlying step paths, since jumps are nearest-neighbor and events have distinct times a.s. The graphical system has no explosion even for arbitrary path choices in a bounded region of starts over bounded times: from each possible starting site the chance of $k$ successive moves in a time window of length $T$ is bounded by $2^k T^k/k!$ by counting ordered clock sequences. Take countably many windows and sites.

For one extreme path $Z$ in unscaled units let $H$ be the indicator of being at a strict half-integer and $B_u=\int_0^u H_v\,dv$, measuring elapsed time from its start. The compensated path is a martingale:
$$
 M_u=Z_u-Z_0-\tfrac{\sigma p}2 B_u,\qquad
       \langle M\rangle_u=\tfrac14\big(pu+(1-p)B_u\big).
$$
Also $J_u=H_u-H_0-pu+(1+p)B_u$ is a martingale with bracket $pu+(1-p)B_u$, since each jump toggles $H$. For $U=2T/p^3$ this gives $\mathbb E B_U=O_T(p^{-2})$ and $\mathbb E\sup_{u\le U}J_u^2=O_T(p^{-2})$. It follows uniformly in $t\le T$ in $L^2$ that
$$
       \tfrac{p^2}2 B_{2t/p^3}\to t,\qquad
            p^2\langle M\rangle_{2t/p^3}\to t .                     \tag{1}
$$
Thus each scaled path converges to Brownian motion of drift $\sigma$ by the martingale invariance principle (jumps bounded by $p/2$).

We give details for **joint** convergence. For any finite list of these paths the martingale parts in a subsequential limit are continuous martingales in the common filtration with individual brackets equal to elapsed time. Their mixed brackets satisfy on their common time domain
$$
                     d\langle M^i,M^j\rangle_t
                             =\mathbf1_{\{Z^i_t=Z^j_t\}}\,dt,         \tag{2}
$$
now using scaled limiting symbols. Indeed individual tightness gives joint tightness, and the prelimit predictable mixed brackets are jointly tight with continuous limits by the variation bound by half the sum of the two diagonal brackets over each interval. Their increments vanish off coincidence because distinct sites have independent clocks. Pass the martingale and product martingale identities to the limit, using (1) and uniform integrability: the diagonal brackets have bounded second moments, and bounded jumps plus the martingale moment inequalities give bounded fourth moments of the suprema on fixed windows. Under a representation with uniform convergence on common compact intervals, the limiting bracket measure is therefore supported on coincidence, by testing intervals of strict separation. On coincidence the bracket of the difference is zero as a measure there, by the occupation-density formula for continuous semimartingales. This gives exactly (2).

After meeting, same-handed paths stay together and a left-right pair stays ordered left below right. For the passage to this statement, two paths before first contact have the law of independent chains up to meeting. The first meeting converges jointly with their stopped paths to the Brownian first meeting: for independent unrestricted chains use (1), and note that after first hitting zero the limiting difference crosses zero immediately, whereas the lattice difference cannot change sign without hitting zero. This works also for a coincident limiting start, and on finite windows on the event of no hit. For a later starting time condition first at that deterministic time; the future arrows are fresh. Equivalently, include the first-contact times in a subsequential limit: before each such time the stopped difference is the independent Brownian difference stopped at its first zero, and after it coalescence or the required order holds by the step-path rule. This proves the assertions pairwise simultaneously.

For precision, these properties specify the full finite-system law of SS §2.2. For a left and right path alone, (2) with the ordering rule is the left-right SDE of SS (1.11): integrate the individual martingale parts while apart and their common noise while together, filling unused driver intervals with independent Brownian noises. The vector of resulting drivers is Brownian by its bracket, and weak uniqueness is SS Proposition 2.1. Remove duplicate same-handed paths and partition the spatially ordered active list as in SS §2.2 into adjacent left-then-right pairs and remaining singletons (ties are ordered left then right). Until the first contact between different blocks all cross-block brackets vanish. Thus the blocks run independently until that contact.

Here is a justification of the last inference that does not assume strong solutions of the sticky SDE. Extend the blocks after first contact with fresh independent individual block laws, ignoring inter-block interactions. The extended block martingale equations hold with orthogonal noises across blocks. Such a system from deterministic starts has product law, by induction on the number of blocks. Indeed on a bounded time horizon tilt by density $1+\epsilon I$, where $I$ is the terminal value of any bounded stopped martingale integral in the first block, initially zero, and $|\epsilon|$ is small. By orthogonality and integration by parts, the other blocks retain their martingale equations in the joint filtration, and all their ordering constraints hold. Their joint law is unchanged by induction. Thus $\mathbb E[f I]=0$ for every bounded functional $f$ of the other blocks. Under any strictly positive bounded density of those blocks, the first block therefore still has its martingale equations: use bounded stopped integrals with bounded predictable tests and then localize. Its pathwise brackets and ordering constraints persist. By individual weak uniqueness its law is unchanged, proving independence. This argument applies also conditionally at each restart by the stopped martingale identities. Hence the evolution to first inter-block contact is the independent one asserted. At contact coalesce or cross and repartition; there are only finitely many such operations since each two labels cross or coalesce at most once in the SS construction. Insert new starts at their prescribed times. This proves joint convergence to the required skeleton.

## 3. Tightness and the lower inclusion

At each fixed $p$, the interpolated collection is precompact: in bounded space-time regions the relevant clocks are locally finite and there are positive minimum interpolation durations among the finitely many relevant events. Thus the local equicontinuity criterion of [the notes, Lemma 2.27](https://www.ceremade.dauphine.fr/~toninelli/Banff_lecture_notes_Jan.pdf#page=37) holds. Only jumps at adjacent sites within one time unit of a window need be included for these local slopes. Measurability of the closure follows also by using rational start times, all lattice sites and all finite lists of branch choices with a fixed continuation rule thereafter. This countable family is dense since in a bounded time segment only finitely many jumps occur along each path, starts can be approximated from the right, and one may truncate bi-infinite paths far in the past.

For tightness on the scaled level, fix a bounded box and $\eta>0$. Partition it into cells of time size $\delta$ and spatial size at most $\eta/16$. From one time step before each cell, bracket the cell by a leftmost path and a rightmost path from lattice sites about $\eta/3$ beyond its respective spatial ends. If each of these paths moves by less than $\eta/8$ for $3\delta$, every path visiting the cell is trapped between them for the next $\delta$ and cannot have displacement $\eta$. Use step paths for containment, allowing the interpolation errors $O(p)$ at the two times; all inequalities have fixed slack for sufficiently small $p$. For each fixed $\delta$ the limiting upper bound on the probability of barrier failure is $C_\eta\delta^{-1}\exp(-c\eta^2/\delta)$ by (1), Brownian reflection and the union bound for the bounded box, for small $\delta$. Thus the estimate tends to zero as $\delta\downarrow0$. Enlarging the box and decreasing the displacement threshold transfers the bound to closures. By [the notes, Proposition 2.29](https://www.ceremade.dauphine.fr/~toninelli/Banff_lecture_notes_Jan.pdf#page=38) this gives tightness (along any null sequence the finitely many initial laws may be treated separately).

Take any subsequential limit $\mathcal U$, jointly with the marked extreme paths from a countable dense deterministic set of starts. Use a representation with almost sure convergence. By §2 the limiting marked paths have the SS skeleton law and belong to $\mathcal U$. Further, $\mathcal U$ is closed under hopping at crossing times. Indeed approximate two limit paths by underlying open paths. When their strict order has reversed at two common observation times, the approximations must have met in between, allowing concatenation. For a crossing as defined in SS §1.4, choose times of the new strict order arbitrarily close above the crossing and times of the old strict order approaching the last such time before the crossing. On a possible intervening equality interval the two limiting paths coincide, so every limiting concatenation there gives the same hop. Approximation uses common times after both starts, which is possible by continuity at any initially strict ordering. Repeat for finite hops, and take closure. By SS Theorem 1.3 this gives in the coupling
$$
                             \mathcal N\subseteq \mathcal U.          \tag{3}
$$

## 4. A backward interval comparison

For a bounded open interval $I=(a,b)$, consider the event that some step path started from the full lattice at a fixed scaled time reaches $I$ after scaled time $t>0$. Follow the ancestor set of the terminal lattice interval backwards through the arrows. At each arrow event replace membership of the tail by the logical OR of the memberships of the heads. This is exact for reachability. The ancestor set remains an interval of sites until empty, since an internal site with two neighbors in the interval stays in it and sites at distance more than one cannot join. Only finitely many relevant updates occur over finite unscaled times, by bounded total boundary rate. In particular there is a hit if and only if this interval survives.

Take boundaries at the midpoints of edges between the interval and its exterior, in unscaled units. At either boundary call the positive direction outward, and put $F=1$ if the exterior site is a strict half-integer and $F=0$ otherwise. Each move has size $1/2$ and toggles $F$. When at least two sites remain, the two boundary chains move independently until adjacency, with outward and inward rates
$$
  \begin{array}{c|cc}
       & \text{outward}&\text{inward}\\ \hline
  F=1  &(1+p)/2&p/2\\
  F=0  &p/2&(1-p)/2 .
  \end{array}                                                        \tag{4}
$$
Indeed an exterior site joins if it offers an arrow inwards, while an endpoint is removed if it offers only an arrow outwards. For a singleton the outward rates are unchanged. The two inward moves in the independent model kill at total rate $p$ when the sole site is integer and $1-p$ when it is half-integer. In reality any event at that site kills, with rates $p$ and 1 respectively. Thus the actual interval is bounded in survival by the two independent boundary chains killed at first meeting: just add extra killing at rate $p$ in the latter half-integer singleton case.

For one independent boundary with outward coordinate $Y$, correct it to
$$
                         Y+\frac{1-p}{2(1+p)}F .
$$
By (4) the corrected drift in either phase equals $p^2/(2(1+p))$. Indeed in phase 1 the two signed displacements are $p/(1+p)$ and $-1/(1+p)$, and in phase 0 they are $1/(1+p)$ and $-p/(1+p)$. The bracket rate is $p/2+O(p^2)$ uniformly in phase. The correction is bounded, so scaling gives independent Brownian boundaries with unit variance and outward drift one. The initial scaled distance tends to $b-a$. Their first meeting times converge by the same unrestricted difference argument as before (use the raw chains for the no-skipping property). The limiting first hit has no atom at the specified $t>0$. Consequently
$$
 \limsup_{p\downarrow0}\mathbb P(\text{full-start hit of }I\text{ after }t)
                  \le S(b-a,t),                                     \tag{5}
$$
where $S(d,t)$ is survival to $t$ of Brownian motion from $d$ with drift 2 and variance rate 2 killed at zero.

This is the full-start Brownian-net hit probability. One can use the expanding-interval duality of [the notes, Theorem 1.5](https://www.ceremade.dauphine.fr/~toninelli/Banff_lecture_notes_Jan.pdf#page=17). Alternatively use the SS parity-lattice approximation of the standard net with branching $\epsilon$, space unit $\epsilon$ and time unit $\epsilon^2$. Backward from an interval, membership on the previous parity line is certain at sites whose two successors are inside, and possible only at the two edge sites otherwise, independently there with probability $(1+\epsilon)/2$ each. The two boundaries therefore jump by one lattice unit independently with outward probability $(1+\epsilon)/2$, killed at meeting, also for the last singleton. Scaling yields exactly $S(b-a,t)$. SS Proposition 8.4 gives convergence of the full-start images at this time, and SS Proposition 1.12 excludes fixed finite endpoint atoms, proving the identity for open intervals.

## 5. No extra paths

Fix rational $s<t$ and a bounded open rational interval $I$ in the coupling of §3. If any path in $\mathcal U$ with start at or before $s$ hits $I$ at time $t$, then for any fixed $0<\delta<t-s$ the same hit eventually occurs for an underlying step path started before $s+\delta$. This follows by path convergence, openness and the uniform interpolation bound. Restrict it to start at $s+\delta$, using full-lattice starts. By (5) and then $\delta\downarrow0$,
$$
 \mathbb P(\exists\pi\in\mathcal U:\ \sigma_\pi\le s,\ \pi(t)\in I)
                             \le S(b-a,t-s).
$$
The right side equals the probability of a hit by $\mathcal N$ **from time $s$ itself**, an event included on the left by (3). Thus outside a single null event, for every such $s,t$, the time-$t$ positions from $\mathcal U$ with starting times at most $s$ belong to the closed time-$t$ image of $\mathcal N$ from time $s$. This follows by testing the countable intervals; spatial infinities already belong to the image by the trivial paths.

For each rational $s$ this inclusion extends along each such path to all later times by continuity and compactness of the family from time $s$. The restriction of the path to start at $s$ therefore belongs to $\mathcal N$ by the **image-set property**, SS Proposition 1.13. Send rational $s$ down to the actual starting time, including $-\infty$, and use closure. The trivial path at starting time $+\infty$ is already in the compactified net. Hence $\mathcal U=\mathcal N$ almost surely, proving convergence.
