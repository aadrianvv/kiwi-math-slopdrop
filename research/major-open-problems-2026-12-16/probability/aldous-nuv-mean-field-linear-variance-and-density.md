# Linear variance and a \(\sqrt n\)-scale density bound for the mean-field nearest-unvisited walk

**Theorem.** Give the edges of the complete graph \(K_n\) independent exponential lengths of mean \(n\). In the resulting shortest-path metric, start the nearest-unvisited walk at a fixed vertex, and stop upon discovering the last vertex. Write \(X_n\) for its total physical length. The same statements hold from an independent uniform start. There are absolute constants \(c,C>0\) such that, for \(n\ge4\),
\[
 \operatorname{Var}(X_n)\ge cn,\qquad
 X_n\ \text{has a Lebesgue density }p_n,\qquad
 \|p_n\|_\infty\le Cn^{-1/2}.                                      \tag{1}
\]
In particular no interval of width \(o(\sqrt n)\) carries a positive limiting probability.

**Scope and priority.** In [Aldous, *The Nearest Unvisited Vertex Walk on Random Graphs*, §§4.2 and 5.4, published pp. 861–862 and 865–866](https://escholarship.org/content/qt90j8z5bk/qt90j8z5bk.pdf#page=16) (published online 2021, issue 2022; [December 2019 preprint](https://arxiv.org/abs/1912.13175)), the author suggests an order-\(n\) variance lower bound from nearest-neighbor pairs, noting simulations make it unclear. Equation (1) proves the stated variance lower order for the actual **shortest-path metric on exponential edges**, without claiming to isolate the contribution of mutual-nearest-neighbor edges. It improves the previous [censored experiment bound \(n/\log n\)](aldous-nuv-mean-field-variance-information-lower.md). Neither an upper variance bound, an actual asymptotic variance constant, nor a lower bound for the variance of the graph-conditional average over starts is asserted. The [exponential-grid and Euclidean result](aldous-nuv-linear-variance-grid-euclidean.md) uses a separate gadget mechanism. The mean length order and the metric packing estimate in §3 are due to Aldous and to related [Bringmann–Engels–Manthey–Raghavendra Rao work on shortest-path metrics](https://www.cse.iitm.ac.in/~bvrr/conf/BEMR13.pdf#page=9); their results do not give the score covariance estimate below. Independent direct intercity costs, as in Bandyopadhyay–Sajadi, are a different model. Focused primary-source searches located no matching mean-field variance-order or density conclusion.

## 1. Conditional scale scores and genuinely unused edges

Write the physical edge length as \(W_e=nZ_e\), so the variables \(Z_e\) are independent exponentials of mean 1. All comparisons in §§1–2 use these dimensionless coordinates. Fix a start. By the tour record we mean all successive selected geodesics, not only their target vertices. With probability one, every simple candidate path comparison needed below is strict: for a common start, different simple paths have different edge-incidence vectors. The same is true with any one or two edges deleted. After conditioning on all but one or two edge coordinates, one may therefore discard null tie points or lines in the remaining variables. The complete graph remains connected after deleting two edges for \(n\ge4\).

Increasing an edge absent from the tour record preserves the entire record. At the first step, the selected geodesic is unchanged and every competing length either stays fixed or increases. Repeat at each subsequent identical discovery step. Consequently, with the other edge weights fixed, edge \(e\) is used precisely when \(Z_e<\tau_e=\tau_e(Z_{-e})\), up to a null tie, with \(\tau_e\ge0\). There is a direct finite description: follow the baseline tour with \(e\) deleted, and take the maximum of zero and the bounds on the insertion length obtained by comparing each baseline step length with the portion off \(e\) of each candidate simple path using it. In particular \(\tau_e\) is finite and measurable. On the non-use interval the chosen tour record and its length are constant in \(Z_e\).

The usual score for a multiplicative change \(Z\mapsto e^u Z\) at \(u=0\) is \(\sum_e(Z_e-1)\). Define its edgewise replacement and sum by
\[
 S_e=\min(Z_e,\tau_e)-\mathbf1_{\{Z_e<\tau_e\}},\qquad S=\sum_e S_e.
\]
For \(Z_e<\tau_e\) this equals the ordinary score; on the complement it is its conditional expectation because an exponential conditioned on \(Z_e\ge\tau_e\) is \(\tau_e+\operatorname{Exp}(1)\). Thus \(\mathbb E[S_e\mid Z_{-e}]=0\), and direct integration yields
\[
 \mathbb E[S_e^2\mid Z_{-e}]=
 \int_0^{\tau_e}(z-1)^2 e^{-z}\,dz+\tau_e^2e^{-\tau_e}
 =1-e^{-\tau_e}=\mathbb P(e\text{ is used}\mid Z_{-e}).                \tag{2}
\]
For any bounded measurable test \(F\), replacing the ordinary score by \(S_e\) leaves its pairing with \(F(X_n)\) unchanged: the latter is constant in \(Z_e\) on the tail being averaged. This also applies to \(F(x)=x\), by integrability. Positive homogeneity of the entire walk implies \(X_n(e^u Z)=e^u X_n(Z)\), so differentiation of the product exponential densities gives
\[
       \mathbb E[X_n F'(X_n)]=\mathbb E[F(X_n)S].                    \tag{3}
\]
We use (3) for bounded \(C^1\) tests with bounded \(xF'(x)\), and for \(F(x)=x\). In the bounded case both density differentiation and \(F(e^u X_n)\) differentiation are dominated. In the linear case \(X_n\le (n-1)\sum_e W_e\) gives domination under exponential densities in a neighborhood of \(u=0\).

## 2. Two-edge cross terms are paid only by pairs on the same realised step

Fix distinct edges \(e,f\), condition on all the other weights, and denote their dimensionless coordinates by \(x,y\). Let the baseline deletion tour be that with **both** \(e,f\) removed. At a baseline departure, one may restrict competitors to simple paths whose interior vertices are already visited and whose endpoint is unvisited: any path meeting an unvisited vertex sooner loses to its positive-length proper prefix. Each candidate using either removed edge uses it at most once. Comparing with the fixed baseline path length therefore gives an inequality of one of three forms, \(x\ge a_j\), \(y\ge b_j\), \(x+y\ge c_j\). Take the maxima from all baseline steps and paths, with zero included, to obtain fixed \(a,b,c\). Off the null ties, **both edges are unused if and only if**
\[
                       x\ge a,\qquad y\ge b,\qquad x+y\ge c .         \tag{4}
\]
Indeed all baseline geodesics remain selected if the inequalities hold; if any comparison fails, the first failing step occurs at the same state as in the baseline and the selected geodesic uses one or both deleted edges. Equivalently, if neither is used then both can be removed without any change. Adding just \(e\) to the deletion graph changes it precisely for \(x<a\); just \(f\) changes it for \(y<b\). Define the pair event
\[
                A_{ef}=\{x\ge a,\ y\ge b,\ x+y<c\}.
\]
On \(A_{ef}\), consider the **first** actual departure whose geodesic differs from the baseline. This departure starts at the same vertex with the same visited set. Its geodesic is strictly shorter than the baseline geodesic. It cannot use neither removed edge, which was feasible in the baseline, or use just one, which was feasible with that edge alone and would already have caused a change there. It therefore uses **both**. The first changed geodesic, not just the first changed target, is used here.

For completeness the exact covariance calculation is as follows. Conditional on the fixed other edges, the independent rate-one coordinates \(x,y\) satisfy \(\mathbb E[S_e\mid y]=0\). Subtract \(y-1\) from \(S_f\) in the covariance, leaving only the tail \(y\ge t(x)=\tau_f(x)\), where the difference is \(t(x)+1-y\). If \(x<a\) and \(f\) is unused, \(e\) is used, since the tour is the one with \(f\) deleted. Hence \(S_e=x-1\) throughout that tail and its integral against \((t(x)+1-y)e^{-y}\) vanishes. If \(x\ge a\) and \(f\) is unused, \(e\) is also unused, for the same deletion reason. By (4), \(t(x)=\max(b,c-x)\) in this range. Similarly, when \(y\ge b\), \(\tau_e(y)=\max(a,c-y)\), so this is \(S_e\) on the remaining integration region. Integration by parts in \(y\), using \([(y-t)e^{-y}]'=(t+1-y)e^{-y}\), now gives
\[
 \mathbb E[S_e S_f\mid Z_{\{e,f\}^c}]
   =\int_{x\ge a} e^{-x}\!\int_{t(x)}^{c-a}(y-t(x))e^{-y}\,dy\,dx,
\]
with a zero integral if the upper endpoint is below the lower one. Put \(D=(c-a-b)_+\). Shifting \(x=a+u,y=b+v\), the nonzero region has \(0\le v\le D\) and \(u\ge D-v\). Its inner \(u\)-integral is
\(\int_{D-v}^\infty e^{-u}[v-(D-u)_+]\,du=e^{-(D-v)}-e^{-D}\).
Consequently
\[
 \mathbb E[S_e S_f\mid Z_{\{e,f\}^c}]
   =e^{-a-b-D}(D-1+e^{-D})
   \le e^{-a-b}\big[1-(1+D)e^{-D}\big]
   =\mathbb P(A_{ef}\mid Z_{\{e,f\}^c}).                            \tag{5}
\]
The inequality is \(e^D-e^{-D}\ge2D\). It also covers \(D=0\).

Let \(H_i\) be the number of edges in the actually chosen \(i\)-th geodesic. In one realised graph, every occurring \(A_{ef}\) has its pair on one of these actual geodesics, regardless of which pair-deleted baseline is used to certify it. Thus the number of occurring pair events is at most \(\sum_i\binom{H_i}{2}\), a deterministic fact about the common realised tour, not a simultaneous high-probability union bound over edge pairs. The number of distinct used edges is at most \(\sum_i H_i\). Summing (2) and (5) yields
\[
                      \mathbb E S^2\le\mathbb E\sum_i H_i^2 .        \tag{6}
\]

## 3. Quadratically summable step hopcounts

Here all distances and step lengths \(L_i\) are in physical units \(W_e\) of mean \(n\). The departure vertices of the walk are all distinct. Those with \(L_i>r\) are pairwise at distance \(>r\): the later one was still unvisited at the earlier departure. Their radius-\(r/2\) balls are disjoint, giving for each integer \(m\ge1\)
\[
 \#\{i:L_i>r\}\le n/m+\#\{v:|B(v,r/2)|<m\}.                       \tag{7}
\]
Its use below is uniform in the starting vertex. In Dijkstra exploration from any fixed vertex, the waiting time from \(k\) reached vertices to \(k+1\) is exponential of rate \(k(n-k)/n\), independently over \(k\). Indeed the cut residual clocks are independent exponentials by memorylessness, the newly activated edges from the just-reached vertex are fresh, and the minimum leaves all surviving residuals independent. Up to \(m\le n/2\) the rates are at least \(k/2\); the exponential moment at \(1/4\) of the time to \(m\) vertices is at most \(e m\), using \(-\log(1-z)\le2z\) for \(z\le1/2\). For the full flooding time the same argument gives at most \(e^{H_{n-1}}\le en\), since \(\sum_{k<n}n/[k(n-k)]=2H_{n-1}\), now with \(H_{n-1}\) the harmonic number. Hence \(\mathbb P(\operatorname{diam}>r)\le en^2 e^{-r/4}\) by a union over roots.

Choose \(m=\lfloor e^{r/16}\rfloor\) for \(0\le r\le 16\log(n/2)\). Taking expectations in (7) and applying the preceding moment at time \(r/2\) gives
\[
 \mathbb E\#\{i:L_i>r\}\le C n e^{-r/16}.
\]
For larger \(r\), bound this expectation by \(en^3 e^{-r/4}\) using the diameter estimate. Integrating \(2r\) against these tails proves \(\mathbb E\sum_i L_i^2\le Cn\).

Fix \(0<\delta<1/e\). If \(H_i\ge q\) but \(L_i<\delta q\), the departure vertex has a simple \(q\)-edge path of physical length at most \(\delta q\) (take the prefix). For each fixed departure candidate vertex, a union over at most \(n^q\) paths and the simplex bound for \(q\) independent exponentials of mean \(n\) gives probability at most
\[
                    n^q(\delta q/n)^q/q!\le(e\delta)^q.
\]
No randomness or independence of the achieved departure vertex is used; there are \(n\) candidates, each used at most once. Therefore \(\mathbb E\#\{i:H_i\ge q\}\le\mathbb E\#\{i:L_i\ge\delta q\}+n(e\delta)^q\). Sum with weights \(2q-1\): the first term is at most \(\delta^{-2}\mathbb E\sum_i L_i^2\) and the series in the second term converges. This proves \(\mathbb E\sum_i H_i^2=O(n)\) and, by (6), \(\mathbb E S^2=O(n)\).

## 4. Variance and density

The used edges connect all vertices, so \(X_n\) is at least the minimum spanning tree cost. There are at most \(n^{n-1}\) possible spanning trees (encode each nonroot vertex by its parent toward a fixed root). For every \(t\ge0\), the exponential weight sum on any tree has small-ball probability at most \((t/n)^{n-1}/(n-1)!\). Thus
\[
 \mathbb P(X_n\le t)\le \frac{t^{n-1}}{(n-1)!}
       \le \left(\frac{et}{n-1}\right)^{n-1}.                       \tag{8}
\]
In particular \(\mathbb E X_n\ge cn\). Taking \(t_0=(n-1)/(2e)\) and integrating (8) on \((0,t_0)\) also gives
\[
 \mathbb E X_n^{-2}\le t_0^{-2}+
  2\int_0^{t_0}\mathbb P(X_n\le t)\,t^{-3}dt
 \le t_0^{-2}\big[1+2\cdot 2^{-(n-1)}/(n-3)\big]=O(n^{-2}).
\]
Since \(S\) has mean zero, (3) with \(F(x)=x\) gives \(\operatorname{Cov}(X_n,S)=\mathbb E X_n\). Cauchy–Schwarz and (6) prove the variance part of (1). For a nonnegative smooth \(\varphi\) compactly supported in \((0,\infty)\), put \(G(x)=\int_0^x\varphi(t)dt\) and \(F(x)=G(x)/x\). The function and \(xF'(x)=\varphi(x)-G(x)/x\) are bounded. Equation (3) gives
\[
 \mathbb E\varphi(X_n)=\mathbb E[(1+S)G(X_n)/X_n]
   \le \|\varphi\|_1 \sqrt{\mathbb E(1+S)^2\,\mathbb E X_n^{-2}}
   \le Cn^{-1/2}\|\varphi\|_1 .
\]
This test-function inequality on \((0,\infty)\) proves absolute continuity and the stated density bound (there is no mass at zero). Every assertion holds for any fixed start; by exchangeability of \(K_n\) the independent uniformly rooted length has the same annealed law.
