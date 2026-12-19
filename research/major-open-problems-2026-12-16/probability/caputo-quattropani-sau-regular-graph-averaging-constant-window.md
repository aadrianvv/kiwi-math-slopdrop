# A constant L² cutoff window for averaging on random regular graphs

Proposed proof, 19 December 2026. This answers the fixed-degree cutoff-window question of [Caputo–Quattropani–Sau, arXiv:2603.00705, Remark 3.3](https://arxiv.org/pdf/2603.00705#page=14), and gives the second-order centering of a bounded window also for \(3\le d\le10\). Their Theorem 1.1 already proves the first-order cutoff location and a window at most order \(\log\log n\). Their Proposition 2.2, Proposition 2.4 and (3.16) already contain the tree return estimate and the deterministic lower comparison. The new input here is that the **endpoint meeting** error from a failure of tree embedding is \(O(1/n)\), even though the probability of such a failure without the endpoint condition is larger. This is a fixed-\(d\) window theorem, not a cutoff-profile statement, nor a uniform estimate for growing \(d\).

Fix \(d\ge3\) and draw a uniform simple \(d\)-regular graph \(G_n\) (along allowable \(n\)). Put all unit mass at vertex 1 and run the edge-rate-one averaging process \(\eta_t\). Write the squared \(L^2\) distance averaged over the clocks, for a given graph, as
\[
  D_{G_n}(t)=\mathbb E_{\delta_1}^{G_n}\|\eta_t/\pi-1\|_{L^2(\pi)}^2,
  \qquad \pi\equiv 1/n .
\]
In the notation of CQS, let
\[
 r_d=d(1-\gamma_d),\qquad
 \gamma_d=\begin{cases}
 2\sqrt{d-1}/d,&d\le10,\\
 (3\sqrt{d-1}-\sqrt{d-9})\sqrt{d-1}/(4d),&d\ge11,
 \end{cases}
\]
and \(\beta_d=-3/2\) for \(d\le9\), \(\beta_{10}=-1/2\), and \(\beta_d=0\) for \(d\ge11\). Center at
\[
                 t_n^*=\frac{\log n+\beta_d\log\log n}{r_d}.            \tag{1}
\]
For every \(\varepsilon>0\),
\[
 \lim_{a\to+\infty}\limsup_n\mathbb P\bigl(D_{G_n}(t_n^*+a)>\varepsilon\bigr)=0,
 \qquad
 \lim_{a\to+\infty}\liminf_n\mathbb P\bigl(D_{G_n}(t_n^*-a)>\varepsilon\bigr)=1 .
                                                                            \tag{2}
\]
For each fixed \(d>10\), a bounded window is the same order as the relaxation-scale window asked for in Remark 3.3.

## 1. A meeting bound after one cycle

The coupled walks of CQS carry two labelled walkers. Every edge rings at rate one; if either walker is on an endpoint, that walker is put at an independently uniform endpoint. In particular each marginal is a continuous-time simple random walk with rate \(1/2\) on each edge. When the walkers are not adjacent and not co-located they move independently in their generator.

Let \(U\) be any infinite simple \(d\)-regular graph with one cycle, obtained by attaching trees to a finite simple cycle. Uniformly in the cycle length and starting points we claim
\[
 \mathbb P^{\operatorname{CRW}(U)}_{x,y}(X_u=Y_u)
       \le C_d e^{-\kappa_d u}b^{\,\operatorname{dist}_U(x,y)}
 \quad(u\ge0),\qquad 0<b<1.                                             \tag{3}
\]
The graph distance \(R=\operatorname{dist}_U(x,y)\) has at most one non-increasing neighbor move at an off-cycle endpoint, and at most two at a cycle endpoint: when the other site is in its own attached branch, the move toward that branch is unique; otherwise the only exceptions on the cycle are the two directions around it. At \(R\ge2\) the drift contribution of each coordinate to \(R\) is therefore at least \((d-2)/2\) off the cycle and \((d-4)/2\) on it. If \(R=1\), the common edge gives a coalescing move at rate \(1/2\), with no other contribution decreasing the distance. Each endpoint still has at least \(d-2\) different edges giving moves increasing distance, so the distance drift is at least \(d-2-1/2>0\). At \(R=0\), its drift is \(d/2\).

Let \(h(x)\) be the distance to the cycle and put \(f(j)=8(1-(3/4)^j)\). For either marginal, \(f(h)\) has nonnegative drift off the cycle: at positive depth its upward and downward rates are \((d-1)/2\) and \(1/2\), and \(d-1>4/3\). On the cycle its drift is \(d-2\), from the \(d-2\) outward edges. These drift statements for single-coordinate functions do not change under coupling. Thus the function \(J(x,y)=R+f(h(x))+f(h(y))\) has drift bounded below by a positive constant, for all \(d\ge3\) and all pairs. The possible jumps of \(J\) and the total rate of affected clocks are uniformly bounded (for fixed \(d\)); \(0\le J-R\le16\). Taylor's inequality for small \(\epsilon>0\) now gives \({\cal L}e^{-\epsilon J}\le-\kappa_d e^{-\epsilon J}\). Applying the semigroup inequality and \(e^{-\epsilon J}\ge e^{-16\epsilon}\) at a meeting proves (3) with \(b=e^{-\epsilon}\).

Take \(b\) sufficiently close to one throughout. The same calculation without the \(f\)-terms on the pure \(d\)-regular tree gives
\[
 \mathbb E_{x,y}^{\operatorname{CRW}(\mathbb T_d)}
 b^{\operatorname{dist}(X_u,Y_u)}
 \le e^{-\kappa u} b^{\operatorname{dist}(x,y)} .
                                                                    \tag{4}
\]
For a single marginal on that tree and any deterministic target \(z\), the distance to \(z\) has outward drift \((d-2)/2>0\) off \(z\) and \(d/2\) at \(z\), the same bounded-jump argument giving
\[
  \mathbb E_x b^{\operatorname{dist}(S_u,z)}
       \le e^{-\kappa' u} b^{\operatorname{dist}(x,z)} .                  \tag{5}
\]
All constants henceforth can depend on fixed \(d\).

## 2. An endpoint-weighted exploration estimate

Let \(p_G(t)=\mathbb P^{\operatorname{CRW}(G)}_{1,1}(X_t=Y_t)\), and let \(p_{\mathbb T}(t)\) be the corresponding return from a shared root on the tree. We show, for any fixed \(C_0<\infty\),
\[
 \mathbb E_{G_n} p_{G_n}(t)\ \le\ p_{\mathbb T}(t)+O_{d,C_0}(1/n),
            \qquad 0\le t\le C_0\log n .                               \tag{6}
\]

Explore the \(d\)-regular configuration model, as in CQS Lemma 2.6. Expose all unpaired stubs of the currently occupied vertices at time zero and immediately after any jump. Call an exposed pairing *bad* if its partner stub belongs to a vertex already discovered, and *clean* otherwise. The exposed graph is connected, with the first bad pairing creating its first cycle. One may run the pair process using a rate-\(2d\) uniformizing Poisson stream with independent marks: assign one slot to every edge incident to either occupied vertex and dummy slots if necessary; a chosen real edge gets the original independent destination coins. Exposures are instantaneous, and each stream point causes at most \(2d\) exposures. We may impose a cap of \(\lceil(\log n)^2\rceil\) stream points; its failure has probability \(o(n^{-2})\) uniformly on the stated time range by the Poisson tail. With the cap in force, conditional on any exploration history each old vertex accounts for at most \(d\) partner stubs out of \(dn-O_d((\log n)^2)\) unpaired stubs. The probability of two or more bad pairings is \(O_d((\log n)^8/n^2)=o(1/n)\), by summing the products of the two uniform conditional bad-pairing bounds over the capped exposure slots.

In the uniform simple model, paths without a bad pairing contribute at most \(p_{\mathbb T}(t)\), by the usual tree coupling up to the first cycle, as in (2.13) of CQS. To bound the other contribution, work without conditioning on simplicity, then divide by the probability of a simple configuration (bounded away from zero for fixed \(d\)). First bad pairings that themselves make a loop or multiple edge cannot contribute on the simple event and may be discarded. After one valid bad pairing, complete the exposed unicyclic graph to an infinite simple \(d\)-regular unicyclic graph by attaching new disjoint trees at all free stubs. The coupled walk on this completion can be driven by the same uniformizing stream and coin tosses, agreeing with the finite-graph walk up to the second bad pairing: each additional clean pairing merely labels a fresh vertex of the completion. Therefore the conditional probability of a meeting at the terminal time **and no second bad pairing** is bounded by the completion's unconditional meeting probability (3). There is no conditioning of the driving clocks on avoiding a second pairing.

Immediately before a candidate first bad pairing at time \(s\) the explored graph is a tree. The stub owner \(x\) is one of the currently occupied vertices, let \(y\) be the other (which can equal \(x\)), and write \(V_s\) for the vertices explored so far. If that stub is paired to an old vertex \(z\), the new distance between \(x,y\) is at least
\(\min\{\operatorname{dist}_{\mathbb T}(x,y),1+\operatorname{dist}_{\mathbb T}(z,y)\}\)
(in fact equality), because the only new shortcut is the edge \(xz\). For any pair of nonnegative lengths \(b^{\min(A,B)}\le b^A+b^B\). Thus the conditional contribution to a meeting at \(t\), from this one exposure slot becoming the first bad pairing and no second, is at most
\[
 \frac{C}{n}e^{-\kappa_d(t-s)}
 \left[\, |V_s|\, b^{\operatorname{dist}_{\mathbb T}(x,y)}
       + \sum_{z\in V_s} b^{\operatorname{dist}_{\mathbb T}(z,y)} \right]. \tag{7}
\]
Only the prefix before the first bad pairing is used in the tree distances; it can be coupled to an ordinary full coupled-walk path on \(\mathbb T_d\) by using fresh tree vertices for clean partners. While probability weight from the first bad event is charged in (7), the prefix bounds below are obtained by **dropping** the pre-bad restriction after comparison to the full tree walk.

Here are the uniform bounds for summing (7). Write \(T_j\) for the tree's uniformization times, \(T_0=0\), \(N_s\) for their count before or at \(s\), and \(R_s\) for the tree pair distance. At a positive stream time \(s\), each of the two walkers moves by at most one edge. The set \(V_s\) is contained in the union of radius-one neighborhoods of positions of the two walkers up to that stream point; this includes any newly paired neighbors in the currently exposed slots. Therefore, for a fixed numerical factor depending on \(d,b\), the brackets in (7) for every slot at \(s\) are bounded by the predictable quantity
\[
 H_s=(N_{s-}+2)b^{R_{s-}}+1+
 \sum_{j:T_j<s}\ \sum_{W,W'\in\{X,Y\}}
         b^{\operatorname{dist}_{\mathbb T}(W_{T_j},W'_{s-})}.             \tag{8}
\]
Indeed, the currently updated locations differ by at most one from their previous values; each old radius-one neighborhood costs another factor at most \(b^{-1}\), and the at most two newly occupied centers add only \(O_d(1)\). This also bounds slots exposed successively at the same stream time. Time-zero contributions in (7) are at most \(C/n\) directly.

For deterministic \(s\), \(\mathbb E[(N_s+2)b^{R_s}]\le C(1+s)e^{-\kappa s/2}\) by (4), Cauchy–Schwarz and \(b^{2R_s}\le b^{R_s}\). For each \(T_j<s\), conditional on the tree past at \(T_j\), \(W'\) has the usual marginal semigroup from its current site, even when \(W\ne W'\). With the target \(W_{T_j}\) fixed in this conditioning, (5) bounds its contribution by \(e^{-\kappa'(s-T_j)}\). Summing those conditional bounds has expectation at most \(1+2d/\kappa'\) by the Poisson intensity of the stream. Hence \(\sup_{s>0}\mathbb E H_s<\infty\). Predictability and at most \(2d\) exposures per stream point now bound the sum of (7) by a constant times
\[
 \frac1n\mathbb E\sum_{j:0<T_j\le t} e^{-\kappa_d(t-T_j)} H_{T_j}
   =\frac{2d}{n}\int_0^t e^{-\kappa_d(t-s)}\mathbb E H_s\,ds=O_d(1/n).
\]
This is an annealed bound before conditioning on simplicity, valid also when the first bad pairing would occur at the last explored edge. Adding the two-bad and cap errors and conditioning only for these error terms gives (6).

## 3. The bounded window

By CQS (2.1) the quantity \(D_G(t)\) is \(n p_G(t)-1\). Their (3.11) and (3.16) give
\[
 p_{\mathbb T}(t)\asymp_d t^{\beta_d}e^{-r_dt},
                     \qquad t\to\infty .
\]
Thus (6) at \(t=t_n^*\) gives \(\mathbb E_{G_n}D_{G_n}(t_n^*)=O_d(1)\). The comparison of CQS Proposition 2.4 gives \(p_G(t)\ge p_{\mathbb T}(t)\) for every deterministic \(d\)-regular \(G\). At \(t_n^*-a\) it yields \(D_G(t_n^*-a)\ge c_d e^{r_da}-1+o(1)\) for each fixed \(a\); this proves the early half of (2).

For the late half, the averaging variance contraction of Aldous–Lanoue, used as CQS (1.10), gives \(D_G(t+a)\le e^{-a\,\operatorname{gap}(G)}D_G(t)\), with the gap of the rate-\(1/2\)-per-edge walk. This gap is bounded below by a positive \(d\)-dependent constant \(g_d\) with high probability by the usual random regular quasi-Ramanujan estimate, precisely CQS (2.12). Hence
\[
 \mathbb P(D_{G_n}(t_n^*+a)>\varepsilon)
 \le o(1)+\varepsilon^{-1}e^{-g_da}\,\mathbb E_{G_n}D_{G_n}(t_n^*) .
\]
Taking \(n\to\infty\), then \(a\to\infty\), proves (2). The bound on meeting trajectories with a cycle is only \(O(1/n)\); this argument does not identify their precise contribution and therefore does not assert an exact cutoff profile.
