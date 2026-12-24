# Compactified path space in the BAB limit

Research addendum to [BAB-LIMIT.md](BAB-LIMIT.md). At the end of [Swart's Banff notes, §5.3, p. 95](https://www.ceremade.dauphine.fr/~toninelli/Banff_lecture_notes_Jan.pdf#page=95), the requested topology in Conjecture 1.7 is further specified: compact sets of the **extended** line, and locally uniform convergence in continuous-path space. We spell out both points. Microscopic paths themselves jump and require interpolation to be elements of continuous-path space.

Write $E=\mathcal K([-\infty,\infty])$, with the Hausdorff distance after applying $\tanh$, adjoining the empty set as an isolated state. Set
$$
             K^q_t=\overline{(q/2)A_{8t/q^3}},
$$
taking closure in the extended line. **If $K^q_0\Rightarrow K$ in $E$, then $K^q$ converges in law on Skorokhod space to the continuous standard branching-coalescing point set from $K$. Its continuous interpolations specified below converge in law on $C([0,\infty),E)$ with locally uniform topology.** As in (C1), the dynamics are independent of the initial randomness.

First take deterministic converging starts. Empty starts present no issue. For each $q$, paths are càdlàg in $E$: on a given bounded time interval, if initially unbounded on one side, infinitely many initial sites arbitrarily far that way experience no rings throughout, by independence. On a bounded side the outer front has bounded jump rate and cannot escape in finite time. Now use finite windows and the small compactified diameters of the two tails. The finite positions in the limiting process are precisely those of (C1) from $K\cap\mathbb R$, since paths from either infinity at a deterministic initial time are trivial. Infinities present initially persist, and on each side where the starting set has no infinity the limit stays bounded on that side over compact times, by [Sun–Swart, (8.12) and its proof](https://arxiv.org/pdf/math/0610625#page=51) (also immediate when there are no finite starting points).

By (C1), use a representation with uniform local Fell convergence on $[0,T]$ for fixed $T$, since the limit is continuous. This controls Hausdorff matching of points in any fixed bounded window in both directions, allowing partners just outside it: use uniform convergence of the truncated distance tests in [ALL.md](ALL.md) on a finite fine net of that window. At fixed $q$ the compactified paths are recovered by closing their finite sets. For the limit adjoin the prescribed initial infinities to the finite positions.

If $+\infty\notin K$, the right edges of the prelimit initial sets are eventually bounded above. By (N10), transferred in [BAB-LIMIT.md, §3](BAB-LIMIT.md) with the constant space and time conversions there, the scaled right edges stay bounded above in probability uniformly over $[0,T]$. If instead $+\infty\in K$, choose a finite scaled initial point $x_q\to+\infty$. Then for every $\epsilon>0$ some $B<\infty$ has
$$
   \liminf_{q\downarrow0}\mathbb P\big(
       K^q_t\cap[x_q-B,x_q+B]\ne\varnothing\text{ for all }0\le t\le T
                                   \big)\ge 1-\epsilon.
$$
Indeed translate by $-x_q$. On every sequence there is a subsequence of translated starts converging in the compact local Fell space to a set containing zero. By (C1) the limiting processes contain a Brownian-net path from zero for the whole time interval. For example the rightmost path from zero is a Brownian motion with drift one. Choose $B$ so this path stays in $[-B+1,B-1]$ with probability at least $1-\epsilon$; uniform local matching gives the claim. The left tail follows by reflection.

Consequently for large $R$, except with arbitrarily small probability as $q\downarrow0$, in each tail beyond $\pm R$ either both paths have no points throughout $[0,T]$ or both have at least one at every time, according to absence or presence of the corresponding infinity in $K$. Matching within each such tail costs at most $1-\tanh R$. This proves uniform convergence in probability in the compactified metric in the representation, hence the asserted Skorokhod convergence. Random initial laws follow by representing the initial convergence almost surely and conditioning.

For explicit continuous interpolation use a deterministic time mesh $q$ in scaled units. Between consecutive nonempty values $U,V$ in $\tanh$ coordinates take at fraction $\theta$ the compact set
$$
        \big\{(1-\theta)u+\theta v:
              u\in U,\ v\in V,\ |u-v|\le d_H(U,V)\big\}.
$$
This matches both endpoints, is Borel in the pair of sets (closed compact correspondence), and is Lipschitz in $\theta$ with constant $d_H(U,V)$. The empty path stays empty; no nonempty start can become empty. Undo $\tanh$ on the extended line. The discrepancy of the interpolation from the original path on $[0,T]$ is at most twice its mesh oscillation on $[0,T+1]$, which tends to zero in probability by the continuous-limit convergence. This gives the claimed locally uniform law, with the same conclusion for any other continuous interpolation with vanishing uniform discrepancy on compact intervals.
