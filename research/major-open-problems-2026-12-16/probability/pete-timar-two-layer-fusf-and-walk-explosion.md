# Two-layer free spanning forests and explosion of the base walk

Let \(T\) be any infinite locally finite tree with positive edge conductances \(a_{uv}\) and put the same conductances on the two copies of \(T\) in \(T\times K_2\). Put a fixed conductance \(w>0\) on each rung \(\{u^+,u^-\}\). Let \(X\) be the minimal continuous-time random walk on \(T\) jumping from \(u\) to \(v\) at rate \(a_{uv}\), let \(\zeta\) be its explosion time, and let \(S\) be an independent exponential time of rate \(2w\). In the free uniform spanning forest (FUSF),
\[
 \mathbb P\bigl[\text{the path from }o^+\text{ to }o^-
                  \text{ exists and uses rung }v\bigr]
            =\mathbb P_o(X_S=v,\ S<\zeta).
 \tag{1}
\]
In particular the FUSF is connected almost surely exactly when the base walk is nonexplosive, and is disconnected almost surely otherwise.

Consequently, if \(T\) is a unimodular random rooted tree of finite expected degree, FUSF on \(T\times K_2\) is connected almost surely; more generally the weighted version holds under finite expected total conductance at the root. Together with [the all-fiber classification for regular trees](pete-timar-all-finite-cross-sections-large-degree.md) and the trivial \(K_1\) case, this answers [Pete–Timár, Problem 6.12, author PDF p. 24](https://arxiv.org/pdf/2006.06387#page=24) negatively: no finite connected \(H\) has \(\widetilde{\operatorname{disco}}(H)<\infty=\operatorname{disco}(H)\). The original paper is *Annals of Probability* 50 (2022), 2218–2243, [DOI 10.1214/22-AOP1581](https://doi.org/10.1214/22-AOP1581). The regular-tree \(K_2\) connectivity is prior, as is the explicit regular-tree distance distribution in the weighted setting of [Alexy–Borbényi–Imolay–Timár, Theorem 1.2 and §2](https://arxiv.org/pdf/2011.12904#page=2). Here no degree bound, transitivity or uniformity of the base conductances is needed for (1).

## 1. Finite two-layer trees: the unique rung and its electrical law

Every simple path from \(o^+\) to \(o^-\) in a two-layer tree uses exactly one rung, always in direction \(+\) to \(-\). To see this, project the path to the base. Each used base edge is crossed exactly twice, once in each direction: it is a separating edge for this closed projection, and a simple path uses each of its two physical copies at most once. The support of the used base edges is a finite subtree. For any nonroot vertex of that subtree, its subtree degree is the number of arrivals along base edges, at most two because there are only two fiber vertices. At the root at most one such arrival is possible, since the path starts at \(o^+\) and ends at \(o^-\). Thus the support is a line segment beginning at \(o\). At every nonterminal intermediate bag the two base arrivals already use both fiber vertices, so it cannot also use a rung. At the far endpoint \(v\) the arrival and departure use distinct physical copies of its one used base edge, requiring a rung there. If the support has no base edge, the rung is at \(o\). The path is consequently the base geodesic from \(o\) to \(v\) in layer \(+\), the rung at \(v\), and the reverse geodesic in layer \(-\).

On a finite base tree \(B\), apply the signed spanning-tree path current identity ([Benjamini–Lyons–Peres–Schramm, Theorem 4.1](https://doi.org/10.1214/aop/1008956321)). The probability that the weighted UST path from \(o^+\) to \(o^-\) uses the rung at \(v\) is the current through that rung for unit injection at \(o^+\) and extraction at \(o^-\); no negative traversal is possible by the preceding argument. By reflection of the two layers, take the voltage to be \(u\) on layer \(+\) and \(-u\) on layer \(-\). If \(L_B\) is the positive conductance Laplacian on \(B\), the current is
\[
  2w\,u(v),\qquad (L_B+2wI)u=\delta_o.
 \tag{2}
\]
Since the rate-per-edge walk has generator \(-L_B\), the vector in (2) is also the probability distribution of its location at an independent killing time of rate \(2w\).

## 2. Passing from finite free boundaries to the minimal walk

Exhaust \(T\) by finite base balls \(B\) and extend each nonnegative vector \(f_B=2w(L_B+2wI)^{-1}\delta_o\) by zero. Its sum is 1. For a fixed \(v\), the path through rung \(v\) is the particular finite path described above; its appearance in the UST is a cylinder event. Thus \(f_B(v)\) converges to the probability on the left side of (1). Equivalently, any pointwise subsequential limit \(f\) has \(\ell^1\)-norm at most 1, and satisfies
\[
                  (L_T+2wI)f=2w\delta_o
\tag{3}
\]
at every fixed vertex, since eventually its entire star is inside \(B\).

The minimal killed-walk vector \(f_{\min}(v)=\mathbb P_o(X_S=v,S<\zeta)\) is also nonnegative and has sum at most one. For clarity, calculate it first with the base walk killed upon exiting a finite ball. The resulting vectors solve (3) at vertices inside the ball with zero exterior values, by the symmetric finite killed generator and the exponential resolvent. Increasing the ball gives monotone convergence to \(f_{\min}\): any trajectory up to \(S<\zeta\) has made only finitely many jumps and is contained in some ball. Hence \(f_{\min}\) solves (3) locally as well. There is only one \(\ell^1\) solution of (3). Otherwise the absolute maximum of a nonzero \(\ell^1\) difference \(h\) would be positive and attained, at some \(u\), while
\[
 \left(\sum_{v\sim u}a_{uv}+2w\right)|h(u)|
       \le \sum_{v\sim u}a_{uv}|h(v)|
       \le \left(\sum_{v\sim u}a_{uv}\right)|h(u)|,
\]
a contradiction. This proves (1), including for an explosive base walk.

Summing the disjoint rung events gives the probability \(1-h(o)\) that the fiber pair is connected, where \(h(o)=\mathbb E_o[e^{-2w\zeta}]\) and \(e^{-2w\infty}=0\). Under nonexplosion every fiber pair is connected simultaneously almost surely, by countability. At least one of the two matching edges over each base-tree edge belongs to FUSF, because those two edges form a finite cut that every large finite tree must cross. Hence the whole forest is connected.

Conversely, if explosion has positive probability from some vertex, let \(J_n\) be the successive jump times and start the walk there. By the strong Markov property
\[
 \mathbb E[e^{-2w\zeta}\mid\mathcal F_{J_n}]
                =e^{-2wJ_n}h(X_{J_n}).
\]
Since \(\zeta=\lim_n J_n\), the left side tends almost surely to \(e^{-2w\zeta}\). On explosion this is positive, so \(h(X_{J_n})\to1\), proving \(\sup_{v\in T}h(v)=1\) for the deterministic network. Global FUSF connectivity has probability at most \(1-h(v)\) for every \(v\), hence probability zero. The explosive case is nonvacuous even for simple unweighted trees: give each vertex at level \(j\) exactly \(2^{j+2}\) children. The walk moves outward at every jump with positive probability, and on this event the mean holding times along the ray are summable.

## 3. Unimodularity excludes explosion at finite mean total conductance

For a fixed network let \(p_s(x,y)\) denote the symmetric minimal kernel with walk killed at explosion. Its symmetry and subprobability row sums follow, for example, by increasing finite absorbing restrictions. Put \(c(x)=\sum_{y\sim x}a_{xy}\). For a unimodular rooted law with \(\mathbb Ec(o)<\infty\), the mass-transport principle at each \(s\) gives
\[
 \mathbb E\sum_y p_s(o,y)c(y)
      =\mathbb E\!\left[c(o)\sum_y p_s(o,y)\right]
      \le\mathbb Ec(o).
\]
Integrating from \(0\) to \(t\), the left side is \(\mathbb E\int_0^{t\wedge\zeta} c(X_s)\,ds\), which is the expected number of jumps by \(t\), including infinity on explosion by \(t\). This equality follows by applying the jump-rate compensator up to the \(n\)-th jump and then using monotone convergence. The expectation is at most \(t\mathbb Ec(o)<\infty\), so explosion has probability zero for almost every rooted network. Nonexplosion at its root implies it everywhere on that connected network, since from the root any given vertex can be reached along a finite path with positive probability before any explosion.

In particular, for unit base conductances the finite mean condition is exactly finite expected degree. In the definition of \(\widetilde{\operatorname{disco}}\), a finite value would require at least one law with finite expected degree and positive-probability FUSF disconnection. For \(H=K_1\) the FUSF is the tree, and for \(H=K_2\) the result just proved excludes this possibility. The classification of the only \(H\) with \(\operatorname{disco}(H)=\infty\) now gives the claimed negative answer.