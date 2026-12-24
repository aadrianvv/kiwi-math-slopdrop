# The cycle has worst-order stationary multiple cover time among regular graphs

Research manuscript. Not externally refereed. The statement concerns independent stationary starts, not starts all at the same vertex.

## 1. Statement and positioning

**Theorem.** For every finite connected simple \(d\)-regular graph \(G\) on \(n\ge2\) vertices and every integer \(k\ge1\), run \(k\) independent half-lazy simple random walks in parallel, with independent uniform starting vertices. If \(C^{(k)}_{\mathrm{disc}}\) is the first integer time when their union of ranges is all of \(G\), then, with a universal constant,
\[
 \mathbb E C^{(k)}_{\mathrm{disc}}\le C (n/k)^2\log^2(1+k). \tag{1}
\]
The same upper bound holds for nonlazy simple random walks. The cycle attains this order for \(2\le k\le n\), by the known cycle bound, so (1) determines the worst order in that range. No assertion is made that the cycle maximizes the exact mean, and no parallel worst-start characterization follows.

This proves the quantitative conjecture of Rivera, Sauerwald and Sylvester in [the 2021 ICALP paper, §6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol198-icalp2021/LIPIcs.ICALP.2021.107/LIPIcs.ICALP.2021.107.pdf#page=12) and in [the 2023 journal paper, §6, p.631](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/22B76C31532C71701E21D60A598012A1/S0963548322000372a.pdf/multiple-random-walks-on-graphs-mixing-few-to-cover-many.pdf#page=38), with \(\log(1+k)\) taking care of the trivial \(k=1\) endpoint. They give \(\log^2 n\) in general in Theorem 3.1, and give the sharp order for the cycle in Theorem 5.1; the 1994 [Aldous–Fill Proposition 6.17](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch6.S4.html) also has a \(\log^2n\) upper bound for regular graphs. [Hermon–Sousi](https://arxiv.org/abs/2104.00665) prove a universal stationary linear speed-up, which is an important different bound and need not give (1) in the subpolynomial \(k\) regime. [Alon et al. (SPAA 2008)](https://www.cs.tau.ac.il/~nogaa/PDFS/aakklt2.pdf) initiate parallel covering including the substantially different common/worst-start problem. Croydon's [resistance modulus of random-walk local times](https://doi.org/10.1112/tlms/tlv003) and [Ding–Lee–Peres's Gaussian/resistance cover-time characterization](https://annals.math.princeton.edu/2012/175-3/p08) are related methods, not the fixed-time stationary multi-walker estimate below. Targeted searches did not locate the conjectured universal replacement \(\log n\mapsto\log(1+k)\).

## 2. Fixed-time occupation concentration from a massive Dirichlet form

Use continuous-time walks driven by independent rate-one Poisson clocks with transition matrix \(P=(I+P_{\mathrm{SRW}})/2\) at each ring. Write \(A=I-P\), so the generator is \(-A\) and \(A\) is real symmetric on counting-measure \(\ell^2(V)\). For fixed \(t>0\) put \(s=1/t\), \(G_t=(sI+A)^{-1}\), and take any number \(g\ge\max_x G_t(x,x)\). The metric
\[
  \rho_t(x,y)^2=(\delta_x-\delta_y)^{\mathsf T}G_t(\delta_x-\delta_y)
\]
is the Euclidean metric of the vectors \(G_t^{1/2}\delta_x\); its diameter is at most \(2\sqrt g\). Define \(L_t(x)=\sum_{i=1}^k\int_0^t{\bf1}_{X_i(r)=x}\,dr\) and \(u=kt/n\), its common mean.

We prove the following bounds for every \(h>0\):
\[
\begin{split}
 \Pr\{|L_t(x)-L_t(y)|>C\rho_t(x,y)(\sqrt{uh}+\sqrt g\,h)\}&\le2e^{-h},\\
 \Pr\{|L_t(x)-u|>C\sqrt g(\sqrt{uh}+\sqrt g\,h)\}&\le2e^{-h}. \tag{2}
\end{split}
\]
Set \(Q(w)=w^{\mathsf T}(sI+A)w\). For \(f=\delta_x-\delta_y\) and \(v=\rho_t(x,y)>0\) (skip \(x=y\)), Cauchy–Schwarz in the \(Q\)-norm gives
\[
 \left|\sum_z f(z)w(z)^2\right|
   \le |w(x)-w(y)|(|w(x)|+|w(y)|)\le 2\sqrt g\,vQ(w),
 \qquad f^{\mathsf T}G_tf=v^2.
\]
For \(f=\delta_x-{\bf1}/n\) take \(v=\sqrt g\). Then \(f^{\mathsf T}G_tf=G_t(x,x)-t/n\le v^2\) and \(|w(x)^2-\|w\|_2^2/n|\le(g+t/n)Q(w)\le2\sqrt g\,vQ(w)\). Here \(G_t{\bf1}=t{\bf1}\), so every diagonal is at least \(t/n\).

For either centered \(f\), let \(H=-A+\lambda\,\operatorname{diag}(f)\). If \(|\lambda|\le(4\sqrt g\,v)^{-1}\), the form inequality gives \(H\le sI/2-A/2\), hence \(sI-H\ge(sI+A)/2\). Feynman–Kac for one uniform-start walk identifies the moment-generating function of its \(f\)-occupation with \(n^{-1}{\bf1}^{\mathsf T}e^{tH}{\bf1}\). Since \(H{\bf1}=\lambda f\) and \(f\) sums to zero, twice differentiating the quadratic form yields the exact identity
\[
 {\bf1}^{\mathsf T}e^{tH}{\bf1}
 = n+\lambda^2 \int_0^t(t-r)\,f^{\mathsf T}e^{rH}f\,dr .
\]
The integral operator satisfies \(\int_0^t e^{rH}dr\le e(sI-H)^{-1}\): on each spectral coordinate use \(e^{rH}=e^{sr}\,e^{-r(sI-H)}\), and \(sr\le1\). Positivity and inverse form comparison bound the remainder by \(2e\lambda^2 t f^{\mathsf T}G_tf\). By independence and \(1+a\le e^a\), the log moment-generating function for the sum over \(k\) paths is at most \(2e\lambda^2 u v^2\) on the indicated interval for both signs of \(\lambda\). Chernoff's inequality, with \(|\lambda|\) the minimum of the quadratic optimizer and \((4\sqrt g\,v)^{-1}\), proves (2). In particular this is a fixed deterministic time result, not a result at an inverse local-time stopping rule.

## 3. Resistance tree and chaining

Let \(R\) be the unit-edge effective-resistance metric of the graph. The original form of \(A=(I-P_{\mathrm{SRW}})/2\) corresponds to edge conductances \(1/(2d)\). Thus \(\rho_t(x,y)^2\le 2d R(x,y)\) by the variational formula for the energy norm of \(\delta_x-\delta_y\), since \(Q(w)\ge w^{\mathsf T}Aw\). We use the resistance spanning-tree consequence of Kahn–Linial–Nisan–Saks's regular-graph argument: there is a spanning tree whose sum of edge effective resistances in \(G\) is at most \(C n/d\). This exact formulation is recorded in [Chandra–Raghavan–Ruzzo–Smolensky–Tiwari, printed p.4](https://homes.cs.washington.edu/~ruzzo/papers/resist.pdf#page=4), with \(R_{\rm span}\) explicitly defined in §2. Traversing that tree depth-first produces a finite ordered tour through all vertices of total length \(O(n)\) when its traversed edges have length \(2dR\). Any two visited vertices at cumulative tour-length difference \(r\) have \(2dR\)-distance at most \(r\), by the resistance triangle inequality. Greedily select a new tour vertex when its accumulated length since the last selection first exceeds \(a^2\). All tour visits between successive selections are within \(\rho_t\)-distance \(a\) of the former selection, and there are at most \(1+Cn/a^2\) selections. This proves an \(a\)-net bound (no claim about the volumes of individual resistance balls is needed).

Put \(a_j=2\sqrt g\,2^{-j}\), and choose nets \(\mathcal N_j\) with these bounds, starting with \(\mathcal N_0=\{x_0\}\). For each point of \(\mathcal N_j\) choose a parent in \(\mathcal N_{j-1}\) at \(\rho_t\)-distance at most \(a_{j-1}\). At any sufficiently fine finite level the net is all of \(V\), so every point is reached by a finite chain; no nestedness is needed. There are at most \(C(2+n/g)4^j\) parent links at level \(j\). In (2), test each level-\(j\) link with \(h_j=h+\log(C_0(2+n/g))+4j\), and test the anchor with \(h_0\). Summing failure probabilities over the links and anchor is at most \(Ce^{-h}\). Writing \(B=h+\log(2+n/g)\), sum the bounds along every chain, using \(\sum_{j\ge1}2^{-j}\sqrt{B+4j+C_1}\le C\sqrt B\) and the analogous linear sum. We have proved
\[
 \Pr\left\{ \max_x|L_t(x)-u|>
    C\left[\sqrt{g u\,(h+\log(2+n/g))}+
         g(h+\log(2+n/g))\right]\right\}
    \le Ce^{-h}. \tag{3}
\]
This uniform occupation bound is also a fixed-time simultaneous blanket estimate, whenever its right-hand threshold is less than \(u\). It does not merely bound the expected number of unvisited vertices.

## 4. Diffusive diagonal bound and the expected cover time

For \(1\le t\le n^2\) take \(g=C_0\sqrt t\). Indeed, [Oliveira–Peres, Theorem 2](https://arxiv.org/pdf/1807.06858#page=3) gives \(P^j(x,x)-1/n\le C/\sqrt{j+1}\) for the half-lazy walk on every regular graph. A Poisson clock gives \(e^{-rA}(x,x)-1/n\le C/\sqrt{r+1}\) by splitting its number of rings below and above \(r/2\). Therefore
\[
 \max_x G_t(x,x)
 =\max_x\int_0^\infty e^{-r/t}e^{-rA}(x,x)\,dr
 \le t/n+C\sqrt t\le C_0\sqrt t.
\]
Write \(T_* = M^2(n/k)^2\log^2(1+k)\) for a sufficiently large absolute \(M\). If \(1\le T_*\le t\le n^2\), we have \(u/g \asymp k\sqrt t/n\ge cM\log(1+k)\) and \(\log(2+n/g)\le C\log(1+k)\). In (3) take \(h=\varepsilon u/g\) with fixed small positive \(\varepsilon\), then take \(M\) sufficiently large so its deviation threshold is at most \(u/2\). The joint continuous-time cover time obeys
\[
 \Pr\{C^{(k)}_{\rm ct}>t\}\le C\exp(-c k\sqrt t/n)
 \qquad (1\le T_*\le t\le n^2), \tag{4}
\]
since all \(L_t(x)>0\) on the good event.

For the literal discrete-time claim it is enough to prove the new regime \(k<\sqrt n\). In the rest, the primary paper's [Theorem 3.1](https://arxiv.org/pdf/2011.07893#page=7) already yields \(C(n/k)^2\log^2 n\le4C(n/k)^2\log^2(1+k)\): it explicitly covers all integer \(k\ge1\) for half-lazy walks (the proof includes the large initial-coverage regime \(k\gtrsim n\log n\)). For \(k<\sqrt n\), \(T_*\ge c n\). The worst-start expected cover time of one half-lazy walk is at most \(Cn^2\), by the same regular resistance spanning tree and the commute-time traversal bound of Chandra et al. Corollary 2.5 (insert a factor two for half-laziness). If \(T_*\ge n^2/2\) this directly gives (1).

Otherwise couple each discrete walk to its independent Poisson clock. By time \(m/2\), each clock has at most \(m\) rings except with probability at most \(k e^{-c'm}\). Whenever all clocks obey this, the discrete ranges up to step \(m\) contain all of the continuous ranges up to \(m/2\). Thus (4) gives
\[
 \Pr\{C^{(k)}_{\mathrm{disc}}>m\}\le C e^{-c k\sqrt m/n}+k e^{-c'm},
 \qquad \lceil 2T_*\rceil\le m\le 2n^2 .
\]
Sum this tail up to \(2n^2\): the first term sums to \(O(1+(n/k)^2)\) by integrating in \(\sqrt m\), and the second is \(O(k e^{-c'' n})=O(1)\). After \(2n^2\) steps the residual expectation on the failure event is at most \(Cn^2\) by letting one walk cover the graph anew, conditionally on the current positions. This costs \(O(n^2[e^{-ck}+k e^{-c'n^2}])=O((n/k)^2)\). Adding the initial \(\lceil2T_*\rceil\) proves (1). Finally, attach independent holding coins to the embedded nonlazy walks; each half-lazy range by synchronous step \(m\) lies in its corresponding nonlazy range by step \(m\), proving the nonlazy upper bound.
