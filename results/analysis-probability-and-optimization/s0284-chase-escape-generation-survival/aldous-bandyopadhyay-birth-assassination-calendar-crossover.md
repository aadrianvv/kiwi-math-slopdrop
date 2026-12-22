# Birth-and-assassination: the calendar extinction-time crossover

Let \(T_\lambda\) be the actual time of extinction in the birth-and-assassination process begun with one individual. Each individual gives birth at rate \(\lambda\) while alive. Its death time is its parent's death time plus an independent copy of \(S\geq0\); the root's parent dies at time zero. Assume \(\mathbb P(S>0)>0\) and that \(M(v)=\mathbb E e^{vS}\) is finite on a neighborhood of a point \(u>0\) such that \(uM'(u)=M(u)\). Thus \(u\) is the unique interior minimizer of \(M(v)/v\). Put
\[
  \lambda_c=\frac{u}{M(u)},\qquad \delta_\lambda=\log(\lambda_c/\lambda),\qquad
  \sigma^2=1+u^2\operatorname{Var}_{u}(S),\qquad c=\frac{\pi^2\sigma^2}{2},
\]
where the service law denoted by the subscript \(u\) is tilted by \(e^{uS}/M(u)\).

**Theorem.** If \(t\to\infty\), \(\lambda=\lambda(t)\to\lambda_c\) and \(\delta_\lambda(ut)^{2/3}\to a\in\mathbb R\), then
\[
 \frac{\log\mathbb P_\lambda(T_\lambda>t)}{(ut)^{1/3}}\longrightarrow-b(a),
 \qquad
 \int_0^{b(a)}\frac{x^2}{a x^2+c}\,dx=1.                          \tag{1}
\]
For \(a<0\) the unique solution satisfies \(0<b(a)<\sqrt{c/(-a)}\); the convention \(T_\lambda=\infty\) on survival is used. If \(\delta_\lambda>0\), \(\lambda\to\lambda_c\) and \(\delta_\lambda(ut)^{2/3}\to+\infty\), then \(\log\mathbb P_\lambda(T_\lambda>t)\sim-\delta_\lambda ut\). At the critical point the constant is \(b(0)=(3c)^{1/3}\). For mean-one exponential service, for example, \(\lambda_c=1/4\) and the critical log tail is \(-(3\pi^2t/2)^{1/3}(1+o(1))\). In a monotone coupling \(T_\lambda=T_{\lambda_c}\) eventually almost surely as \(\lambda\uparrow\lambda_c\); all fixed positive moments converge without rescaling. The nontrivial scaling in (1) is for rare long lifetimes.

**Scope and priority.** The original [Aldous–Bandyopadhyay Open Problem 65, §8.5, p. 1104](https://www.stat.berkeley.edu/~aldous/Papers/me107.pdf#page=58) asks for scaling of the *elapsed extinction time* as \(1/\lambda\) decreases to \(\inf_{v>0}M(v)/v\). It was already present in [the January 2004 preprint, PDF p. 60](https://arxiv.org/pdf/math/0401388v1#page=60). This theorem treats the interior-tilt case, including bounded and exponential service; it does not claim endpoint-tilt or heavy-service variants. [Kortchemski, Corollary 7 and Theorem 8, PDF pp. 9, 17–18](https://igor-kortchemski.perso.math.cnrs.fr/articles/preypredatortree.pdf#page=9) established the killed-branching representation and critical extinction, and at the end of §3 explicitly proposed determining the chance of reaching large genealogical generations, noting that in this model the underlying branching is countably infinite and its Laplace intensity is singular at zero. Our generation estimate below also treats its critical logarithmic scale. No total-progeny equivalent is claimed. [Bordenave, 2008](https://arxiv.org/abs/0801.4499) studies total progeny, and [Bordenave, 2014](https://doi.org/10.1214/EJP.v19-2361) treats near-critical survival forever and progeny, not the finite-time near-critical tail. The critical generation constant has the same form as [Aïdékon–Jaffuel's result for a fixed number of independent displacements](https://doi.org/10.1016/j.spa.2011.04.006); [Gantert–Hu–Shi](https://arxiv.org/abs/0811.0262) and [Mallein](https://arxiv.org/abs/1502.07390) are closely related killed-branching small-deviation methods. The tunable finite-horizon loss in (1), the countable mixed-sibling reproduction estimate, and the conversion to elapsed time are the content here.

## 1. Killed genealogy and its marked first moment

At each possible vertex give the parent its own service \(S\) and independent Poisson potential birth ages \(y_i>0\) of rate \(\lambda\). If its absolute birth time is \(B_v\) and the parent of \(v\) dies at \(C_{\operatorname{par}v}\), the reserve at \(v\) is \(X_v=u(C_{\operatorname{par}v}-B_v)\), with \(X_{\varnothing}=0\). For its potential children the increments from \(X_v\) are
\[
                       D_i=u(S_v-y_i).
\]
A child is born exactly when its reserve is nonnegative and its parent is in the actual tree. Equality at a positive birth age has probability zero. The actual death time of a born vertex is \(C_v=\sum_{w\preceq v}S_w\). Every actually born vertex has finitely many children. For any finite elapsed time the whole birth process is dominated by the immortal rate-\(\lambda\) Yule process, so it is nonexplosive. In particular \(T_\lambda=\sup_{v\text{ born}} C_v\): if a vertex with death after \(t\) is born after \(t\), its lineage must already have been alive at \(t\).

The finite exponential tilt is especially simple. Campbell's formula yields
\[
 \mathbb E_\lambda \sum_i e^{D_i} f(S_v,y_i)
 =e^{-\delta_\lambda}\,\mathbf E f(\widehat S,Y),
\]
where \(\widehat S\) has the tilted service law and \(Y\) is independent exponential of rate \(u\). Iterate this identity, recording both marks. The expected sum of any nonnegative path function over potential generation \(k\) is its expectation for the independent tilted mark pairs, multiplied inside the expectation by \(e^{-\delta_\lambda k-X_k}\) from root zero. From reserve \(x\) replace \(X_k\) in the exponent by \(X_k-x\). The identity is valid for the infinite Poisson lists by nonnegativity. Here and below \(X_j\) on the tilted walk is the sum of the increments \(u(\widehat S_j-Y_j)\), from the indicated starting point. Its mean increment is zero, its variance is \(\sigma^2\), and \(\mathbf E\widehat S=1/u\). It has a finite exponential moment about zero, as does \(\widehat S\).

## 2. A small-deviation strip estimate with a service cutoff

Write \(w=n^{1/3}\), and for any fixed continuous positive \(h\) on \([0,1]\) put \(J(r,s)=\int_r^s c/h(z)^2\,dz\). For integers \(0\leq j\leq k\leq n\), the tilted walk starting at any point in the \(j\)-th slice of the strip \(0\le X_i\le wh(i/n)\) has
\[
 \mathbf P(\text{stays in the strip from }j\text{ to }k)
 \leq \exp\{-wJ(j/n,k/n)+o(w)\},                              \tag{2}
\]
uniformly over \(j,k\) and starting points. For a sufficiently large constant \(L\), the matching logarithmic lower bound from \(j=0,x=0,k=n\) still holds with the extra requirement \(\widehat S_i\leq L\log n\) for every edge.

For completeness, on a block of length close to \(A w^2\), with \(A\) fixed, bracket \(h\) by its maximum and minimum on that block. Donsker's theorem gives the Brownian comparison on that block with variance \(\sigma^2\). For a constant strip of width \(d\) between \(\min h\) and \(\max h\), the killed heat kernel has eigenvalues \(c k^2/d^2\). For all sufficiently large \(A\), the survival upper bound for any starting point is \(C e^{-cA/d^2}\); the lower bound with start and end in a fixed closed interval in \((0,\min h)\) is \(C^{-1}e^{-cA/d^2}\). These follow by the sine series and its leading term, uniformly in \(d\). For each fixed \(A\) the walk bounds hold for large \(n\) with factors \(2C\) and \((2C)^{-1}\). Uniformity in widths and rescaled starts follows by subsequence compactness and the Brownian convergence; at a boundary start the closed survival event has Brownian probability zero, which only helps the upper bound. For interior starts the boundaries of the survival and endpoint conditions have probability zero. For the lower bound, imposing the mark cutoff changes the probability in one block by at most \(O(Aw^2)\mathbf P(\widehat S>L\log n)=o(1)\), which can be absorbed in the same fixed-factor comparison. It is not subtracted from the probability of the entire rare path.

For the upper bound, drop at most one incomplete block at the end of \([j,k]\). For the lower bound, divide the remaining horizon into blocks of lengths \(Aw^2(1+o(1))\) to avoid any final remainder. Successive endpoints are required in the fixed inner interval. The rate sums are uniform Riemann sums for \(J\); incomplete blocks have cost \(O(A)=o(w)\) at fixed \(A\), and the accumulated prefactor contributes \(O(w/A)\). Let \(n\to\infty\) and then \(A\to\infty\). To start the lower bound at zero, first take \(\lceil\epsilon w/s_0\rceil\) increments in some fixed interval \([s_0,s_1]\subset(0,\infty)\) with bounded marks, an event of one-step probability \(p_0>0\). Such an interval exists because \(S\) has a bounded positive part of positive probability and \(Y\) has a full exponential density. This initial run has probability \(\exp(-O(\epsilon w))\) and ends at height between \(\epsilon w\) and \(2\epsilon s_1 w/s_0\). Use a fixed inner interval including this rescaled range and send \(\epsilon\downarrow0\) after the block limits. The prefix is in the strip for small enough \(\epsilon\), and discarding its time makes \(o(w)\) change in \(wJ\).

## 3. Exact near-critical generation scale

Let \(Z_n\) count the actual vertices at generation \(n\). If \(\delta_\lambda n^{2/3}\to a\in\mathbb R\), we prove
\[
                w^{-1}\log\mathbb P_\lambda(Z_n>0)\longrightarrow -b(a).
                                                                    \tag{3}
\]
Take a small fixed terminal width \(\eta>0\) and set \(h(1)=\eta\), \(h'=-a-c/h^2\) by running backward. If \(a<0\), use \(\eta<\sqrt{c/(-a)}\). Then \(h\) stays positive and bounded and
\[
                    as+J(0,s)+h(s)=h(0).                         \tag{4}
\]
Its initial width tends to \(b(a)\) as \(\eta\downarrow0\), by separation of variables. The integral is strictly increasing in its upper endpoint and tends to infinity at the right boundary of the permitted range. This characterization also gives continuity of \(b(a)\) in \(a\), including at zero.

For the upper bound, a surviving genealogy either first crosses above the upper edge of this strip at some generation \(j\le n\), or has a vertex at \(n\) entirely within it. In the first case count the first-crossing vertices by the marked first moment, use \(e^{-X_j}\le e^{-wh(j/n)}\), and apply (2) through \(j-1\). Their expected number for each \(j\) is at most \(\exp\{-w[aj/n+h(j/n)+J(0,j/n)]+o(w)\}=\exp(-wh(0)+o(w))\). The error is uniform, since \(\delta_\lambda n/w\to a\) and one missing slice contributes \(o(w)\). At the terminal generation in the strip the bound is \(\exp\{-w[h(0)-\eta]+o(w)\}\), by \(X_n\ge0\). The sum of \(n\) terms has the same logarithmic cost.

For the lower bound let \(U\) count vertices at \(n\) within the strip whose path has every parent service at most \(L\log n\). The lower part of §2 and \(X_n\le \eta w\) give \(\mathbb EU\ge\exp\{-w[h(0)]+o(w)\}\). We prove a second-moment bound
\[
                        \mathbb EU^2\le\exp\{-w[h(0)-2\eta]+o(w)\}.       \tag{5}
\]
The diagonal expectation is at most \(\exp\{-w[h(0)-\eta]+o(w)\}\). For distinct ordered endpoints with common ancestor of generation \(j<n\), denote its reserve by \(x\). From a child at reserve \(y\) inside the next slice the expected number of accepted descendants is at most
\[
             \exp\{y-\delta_\lambda(n-j-1)-wJ((j+1)/n,1)+o(w)\}
\]
by (2), dropping the cutoff from these descendant trees; a child outside that slice contributes zero. The two descendant trees are independent after revealing the siblings and their common parent's service. Thus the product of those bounds sums over the siblings to at most
\[
 \exp\{2x-2\delta_\lambda(n-j-1)-2wJ((j+1)/n,1)+o(w)\}
  \,\mathbb E\!\left[\mathbf 1_{\{S\le L\log n\}}\Big(\sum_i e^{D_i}\Big)^2\right].
\]
The last factor is \(\exp(o(w))\), uniformly for rates near \(\lambda_c\). Indeed \(\sum_i e^{D_i}=e^{uS}\sum_i e^{-uy_i}\); the Poisson sum has uniformly bounded second moment, and \(\mathbb E[e^{2uS}\mathbf1_{\{S\le L\log n\}}]\le n^{uL}M(u)\). This cutoff is essential for the argument when the untruncated second moment is infinite, as for critical exponential service.

At those ancestors the expected sum of \(e^{2x}\) is bounded by the first moment and (2) by
\[
                   \exp\{-\delta_\lambda j+wh(j/n)-wJ(0,j/n)+o(w)\}.
\]
Putting the factors together, the normalized logarithmic upper bound for pairs splitting at \(s=j/n\) is
\[
  -2a-2J(0,1)+as+J(0,s)+h(s)=-h(0)+2\eta.
\]
This proves (5) after summing over \(j\). The second-moment inequality gives the rate lower bound \(-h(0)-2\eta\), while the upper bound was \(-h(0)+\eta\). Let \(\eta\downarrow0\).

For subcritical rates the additional simple bounds are
\[
          e^{-\delta_\lambda n}\mathbb P_{\lambda_c}(Z_n>0)
                   \leq \mathbb P_\lambda(Z_n>0)\leq e^{-\delta_\lambda n}.    \tag{6}
\]
The lower bound retains an actual chosen critical generation-\(n\) path under independent thinning of the potential Poisson births. Its choice uses the critical tree, not the thinning labels. The upper bound is the marked first moment, since \(X_n\ge0\) for actual vertices. Equations (3) and (6) also describe the outer subcritical leading rate.

## 4. Elapsed time and absence of an ordinary divergent scale

Fix \(0<\epsilon<1\), and let \(n_\pm=\lfloor(1\pm\epsilon)ut\rfloor\). For \(\lambda\to\lambda_c\),
\[
 \mathbb P_\lambda(Z_{n_+}>0)-e^{-C_\epsilon t}
       \ \leq\ \mathbb P_\lambda(T_\lambda>t)\
       \leq\ \mathbb P_\lambda(Z_{n_-}>0)+e^{-C_\epsilon t},               \tag{7}
\]
for a constant \(C_\epsilon>0\) and sufficiently large \(t\). If \(T_\lambda>t\) without a generation-\(n_-\) vertex, some vertex in a generation \(j<n_-\) has death time greater than \(t\). Its death time in the first-moment representation is \(\sum_{i=1}^{j}\widehat S_i+S'\), where \(S'\) is its own independent *untilted* service. Drop the path constraint after bounding its \(e^{-X_j}\) factor by one on the born event. Uniformly over \(j<n_-\), the corresponding tilted probability is \(e^{-C t}\) by a Chernoff bound and the mean \(1/u\). Multiplying by \(e^{-\delta_\lambda j}\) and summing loses only \(e^{o(t)}\), also when approaching from above. Conversely, if \(Z_{n_+}>0\) and \(T_\lambda\leq t\), at least one generation-\(n_+\) vertex has the death time of its parent at most \(t\). The sum of \(n_+\) tilted services then lies below \(t\). The analogous lower-tail Chernoff bound gives the other error in (7). No independence between a successful genealogy and its elapsed time is assumed.

In the window, (3) applies to both generation indices with respective parameters \(a(1\pm\epsilon)^{2/3}\). Their stretched exponential probabilities dominate the errors. Send \(\epsilon\downarrow0\) in (7) for (1). In the outer subcritical approach, (6) applies with error in the log \(O(t^{1/3})=o(\delta_\lambda t)\); the errors of (7) are again negligible because \(\delta_\lambda\to0\). This proves the claimed equivalent.

Finally \(\mathbb P_{\lambda_c}(Z_n>0)\to0\) by (3), so the critical actual genealogy has finite depth almost surely. It is finitely branching and hence finite. Realize all lower rates by independent marks on potential critical births, and label possible vertices before thinning. On each realization all the finitely many actual critical edges are retained for every rate sufficiently close to \(\lambda_c\). This proves eventual equality of extinction times in that coupling. The critical stretched exponential tail has all fixed positive moments, so dominance gives convergence of those moments, too.
