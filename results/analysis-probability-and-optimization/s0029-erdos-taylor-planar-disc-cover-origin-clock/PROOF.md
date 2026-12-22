# The origin-return clock and the Erdős–Taylor test for eventually covering every planar disc

Let \(S\) be the simple nearest-neighbour walk on \(\mathbb Z^2\), started at 0. Let \(D_r=\{x\in\mathbb Z^2:|x|<r\}\), \(T_r=\inf\{n:D_r\subset S[0,n]\}\), \(R_n=\sup\{r:D_r\subset S[0,n]\}\), and \(L_n(0)=\sum_{j=0}^n1_{\{S_j=0\}}\).

**Theorem.** Almost surely,
\[
 \frac{L_{T_r}(0)}{(\log r)^2}\longrightarrow\frac4\pi,\qquad
 \frac{(\log R_n)^2}{L_n(0)}\longrightarrow\frac\pi4.
 \tag{1}
\]
For a deterministic nondecreasing deadline \(f:\mathbb N\to[2,\infty)\), put
\[
 I(f)=\sum_{r\ge3}\frac{\log r}{r\log f(r)}.
\]
Then \(\Pr(T_r<f(r)\text{ for all sufficiently large integers }r)=1\) if \(I(f)<\infty\), and is zero if \(I(f)=\infty\). More precisely,
\[
 \limsup_{r\in\mathbb N,\,r\to\infty}\frac{\log T_r}{\log f(r)}
   =\begin{cases}0&I(f)<\infty,\\+\infty&I(f)=\infty,\end{cases}
 \quad\text{a.s.}
 \tag{2}
\]
For an arbitrary deterministic \(f\ge2\), the eventual-cover test applies to its nondecreasing lower envelope \(\inf_{s\ge r}f(s)\). These conclusions also hold for closed discs. For example, a deadline with \(\log f(r)=(\log r)^2\log_2 r(\log_3 r)^b\), where \(\log_j\) is the \(j\)-fold logarithm, works eventually exactly when \(b>1\).

**Exact prior and scope.** [Erdős–Taylor, 1960, printed p. 153 / PDF p. 17](https://users.renyi.hu/~p_erdos/1960-17.pdf#page=17) ask explicitly for a necessary and sufficient growth rate for the deterministic time by which *all* sites at distance at most \(r\) have been entered, for all but finitely many \(r\) almost surely. Their nearby Theorem 7 is about gaps between returns to the origin, not whole-disc covering. [Révész, *Covering Problems*, 1993/94, §3](https://doi.org/10.1137/1138034) proves almost-sure bounds and uses the origin excursions for a one-sided cover estimate (original pp. 443–445, formulas (3.4), (3.15)); for instance its lower radius bound gives eventual coverage for \(\log f(r)=(\log r)^2(\log_2 r)^{1+\varepsilon}\) up to constants. [Dembo–Peres–Rosen–Zeitouni, 2004, Theorem 1.4](https://annals.math.princeton.edu/2004/160-2/p02) proves the in-distribution law with constant 4, strengthening Kesten and Révész; that is the usual modern in-probability reading of [#1164](https://www.erdosproblems.com/1164). [Hough–Peres, 2007, (1)](https://arxiv.org/pdf/math/0409239#page=1) prove the exact fast-cover LIL, \(\limsup(\log R_n)^2/(\log n\log_3 n)=1/4\). Neither a one-time law nor that fast-cover limsup answers the older eventual-cover question. We use Hough–Peres's annular-excursion method and their i.i.d. covering estimate as inputs; the improved coupling, origin-clock identity, and eventual-cover test are the new conclusions. A targeted search did not locate them stated previously.

## 1. A summable annular covering estimate

For each large \(r\), set \(P=r(\log r)^3\), \(\phi_r=(\log r)^2/\log\log r\), and use the external vertex boundaries of \(D_{2r}\) and \(D_P\). Record the first exit to the outer boundary, and thereafter each next hit of that outer boundary after an intervening visit to the inner boundary. Let \(N_r\) count the recorded outer hits up to \(T_r\). Counting or omitting the initial exit changes this by at most one. Between one recorded outer hit and the next inward hit of the inner boundary there is no visit to \(D_r\).

Let \(H\) be the harmonic measure from infinity on the inner boundary. Call a *reference path* a walk started according to \(H\) and stopped on the outer boundary. We use two inputs from [Hough–Peres, §2.3, Lemma 2.7 and the estimate before (27)](https://arxiv.org/pdf/math/0409239#page=7): for every fixed \(\epsilon>0\), the union of the subsets of \(D_r\) hit by independent reference paths covers with failure probability \(O_\epsilon(\phi_r^{-1})\) when the number of paths is at least \((2/3+\epsilon)\phi_r\), and covers with probability \(O_\epsilon(\phi_r^{-1})\) when the number is at most \((2/3-\epsilon)\phi_r\). The entrance law \(\mu_y\) on the inner boundary for a walk started at any outer boundary point \(y\) has pointwise ratio to \(H\) between \(1-\delta_r\) and \(1+\delta_r\), with \(\delta_r=O((\log r)^{-2})\). The same ratio holds for mixtures. In particular these inputs are for the unconfined intervening walk and for the individual whole excursions, not for fresh independent walks started from the origin.

The published Lemma 2.6 alone only has error \(O((\log\log r)^{-2})\), not summable at \(r=e^j\). The following two one-sided samplings retain the stronger i.i.d. bound. For sufficiently many real outward paths, after the initial one, use the decomposition \(\mu_y=(1-\delta_r)H+\delta_r\nu_y\). Independent Bernoulli flags choose when to use the next unused independent reference path intact; otherwise generate from \(\nu_y\). The real union contains the union of the reference paths used. For \(m=\lceil(2/3+\epsilon)\phi_r\rceil\) real noninitial outward paths, the number used is at least \(\lceil(2/3+\epsilon/2)\phi_r\rceil\) except with probability \(e^{-c_\epsilon\phi_r}\) (for all large \(r\)). No independence between the cover event and the flag count is needed.

For the other direction, generate each noninitial real path by acceptance–rejection from successive independent reference paths. At entrance point \(x\) accept a candidate with probability \(\mu_y(x)/[(1+\delta_r)H(x)]\), taking zero on \(H\)-null points. Keep its full outward path if accepted and obtain the new exit point \(y\) from it. Its accepted law is exact, since acceptance only tests the start and an independent uniform mark. The conditional acceptance probability before any proposal is the deterministic \(1/(1+\delta_r)\), including when the preceding path and endpoint have been revealed. Hence \(m=\lfloor(2/3-\epsilon)\phi_r\rfloor\) noninitial real paths need at most \(\lfloor(2/3-3\epsilon/4)\phi_r\rfloor\) proposals except with probability \(e^{-c_\epsilon\phi_r}\), for \(0<\epsilon<2/3\). All their contributions are contained in the union of those proposals.

We can also dominate the **initial** origin-to-outer path by a separate slab of \(A=\lceil K\log r\rceil\) independent reference paths, except with summable error at \(r=e^j\). Indeed, each reference path hits 0 before outer exit with probability at least \(c\log\log r/\log r\), by the potential-kernel computation in §2 below (or Hough–Peres Corollary 2.2). Use the suffix from the first hit of 0 on the first successful reference path. By the strong Markov property it has exactly the required origin-to-outer law, conditional on existence of a success; if none succeeds, supply a fresh true initial path. Failure of the slab costs at most \(\exp(-cK\log\log r)\), which can be made \(O((\log r)^{-3})\). The slab is independent of the later proposal stream, and \(A=o(\phi_r)\). Thus if \(m\) noninitial real paths together with the initial path cover unusually early, then, outside the errors just bounded, a deterministic total of at most \(\lfloor(2/3-\epsilon/2)\phi_r\rfloor\) independent reference paths covers. The fact that the union of the used random paths is contained in the union of these deterministic prefixes is sufficient; do not condition the reference laws on the success, acceptance, or cover events.

If cover occurs partway through an outward path, it is included in the union up to that path's next completed outer hit. Conversely cover by a given completed outer hit forces no more recorded outer hits by \(T_r\) than its index. The off-by-one and integer parts can be absorbed by decreasing \(\epsilon\). The resulting estimate for each fixed \(\epsilon>0\) is
\[
 \Pr\bigl(|N_r/\phi_r-2/3|>\epsilon\bigr)
    \le O_\epsilon(\phi_r^{-1}+(\log r)^{-3}).
 \tag{3}
\]
The right side is summable for \(r=e^j\). No independence across \(r\) is required.

## 2. Converting annular crossings to the origin clock

Write \(0=\sigma_0<\sigma_1<\cdots\) for the return times to 0, and let \(Y_{i,r}\) be the number of recorded outer hits inside the \(i\)-th origin excursion. They are i.i.d. for fixed \(r\): each starts at 0, and the rule for its first outer hit merely waits for exit to \(\partial D_P\), which necessarily crosses the inner boundary, regardless of earlier excursions. All subsequent recorded hits before its return are after a new visit to the inner boundary. Consequently the count up to \(\sigma_m\) is precisely \(\sum_{i\le m}Y_{i,r}\).

Let \(a(x)\) be the simple-walk potential kernel, \(a(0)=0\), \((P_{\!S}-I)a(x)=1_{\{x=0\}}\), and \(a(x)=(2/\pi)\log|x|+c_*+O(|x|^{-2})\) (Lawler–Limic, *Random Walk: A Modern Introduction*, Proposition 4.4.2 and Theorem 4.4.4). The chance that one origin excursion reaches the outer boundary is
\[
 p_r=1/G_{D_P}(0,0)\sim\frac{\pi}{2\log r},
\]
by the geometric number of visits to 0 before exit and \(G_{D_P}(0,0)=\mathbb E_0 a(S_{\tau_{\partial D_P}})=(2/\pi)\log P+O(1)\). After a recorded hit in this excursion the walk returns to the inner boundary before it can hit 0. From \(x\) on the inner boundary, stopping the potential-kernel martingale at the next outer hit or at 0 gives, uniformly,
\[
 q_r(x)=\Pr_x(\tau_0<\tau_{\partial D_P})
   =\frac{(2/\pi)\log(P/(2r))+O(r^{-1})}{(2/\pi)\log P+c_*+O(P^{-1})}
   \sim\frac{3\log\log r}{\log r}.
 \tag{4}
\]
In this formula the outer conditional expected value of \(a\) is within the uniform \(O(P^{-1})\) error due to unit boundary overshoot. This also supplies the initial-slab probability used above.

Thus \(Y_{i,r}\) is stochastically bounded above and below by a Bernoulli\((p_r)\) indicator times an independent geometric variable on \(\{1,2,\ldots\}\), with parameters \(\inf_x q_r(x)\) and \(\sup_x q_r(x)\), respectively. This follows by the strong Markov property at successive inner hits: each time the conditional chance of ending before another outer hit lies between these constants. For \(Z\) any such comparison variable with parameter \(q\), uniformly for sufficiently small absolute \(|\lambda|\),
\[
 \log\mathbb E e^{\lambda q Z}=\lambda p_r+O(\lambda^2 p_r).
\]
Indeed \(q\) times a geometric variable has mean 1 and uniformly bounded exponential second moments near zero. Hence the sum of \(m\asymp(\log r)^2\) comparison variables has fixed-relative-error deviations from \(mp_r/q\) bounded by \(2e^{-c mp_r}\). The constant may depend on the relative tolerance, not on \(r\). Since \(p_r/q\sim \pi/(6\log\log r)\), at \(m_\pm=\lfloor(4/\pi\pm\epsilon)(\log r)^2\rfloor\) the two crossing counts up to \(\sigma_{m_\pm}\) are respectively below and above \(N_r\), outside summable error along \(r=e^j\), by (3). Here \(0<\epsilon<4/\pi\), and the fixed strict gaps in their leading constants absorb the relative errors.

Monotonicity of the crossing count in chronological time yields \(\sigma_{m_-}<T_r<\sigma_{m_+}\) there eventually a.s. Take countably many \(\epsilon\downarrow0\). Since \(T_r\) and \(L_{T_r}(0)\) are increasing in \(r\), and successive tested \(\log r\)'s have ratio tending to 1, the inequalities give the first limit in (1) at all radii. Equivalently the first return index by which \(D_r\) is covered is asymptotic to \((4/\pi)(\log r)^2\). Invert this last assertion at \(\sigma_m\), then use \(R_{\sigma_m}\le R_n\le R_{\sigma_{m+1}}\) whenever \(\sigma_m\le n<\sigma_{m+1}\) (so \(L_n(0)=m+1\)), to obtain the second limit of (1). Open and closed discs are sandwiched by open discs of radii \(r\) and \(r+1\).

## 3. Deadline test and joint law

Let \(g(r)=\log f(r)\). For \(a>0\), set \(m_a(r)=\lfloor a(\log r)^2\rfloor\), and \(b_a(i)=\lceil e^{\sqrt{i/a}}\rceil\), so \(i\le m_a(r)\) iff \(b_a(i)\le r\) on the integers. Integral comparison for the monotone function \(1/g(\lceil e^{\sqrt{x/a}}\rceil)\), then the change \(x=a(\log u)^2\), give
\[
 \sum_i\frac1{g(b_a(i))}<\infty\quad\Longleftrightarrow\quad I(f)<\infty.
 \tag{5}
\]
The return durations \(V_i=\sigma_i-\sigma_{i-1}\) are i.i.d., and [Erdős–Taylor, (2.5)](https://users.renyi.hu/~p_erdos/1960-17.pdf#page=3) gives \(\Pr(\log V_i>x)\sim\pi/x\).

If (5) converges, for every fixed \(\eta>0\) all but finitely many \(i\) satisfy \(\log V_i\le\eta g(b_a(i))\) a.s. Thus \(\log\sigma_{m_a(r)}\le \log m_a(r)+\eta g(r)+O(1)\) eventually. Convergence of the nonincreasing series in (5) implies \(i/g(b_a(i))\to0\), by its sum from \(\lceil i/2\rceil\) to \(i\). In particular \(\log m_a(r)/g(r)\to0\). Choose \(a>4/\pi\) in the a.s. clock sandwich and take a countable sequence \(\eta\downarrow0\) to obtain the zero case of (2).

If (5) diverges, for every fixed \(A>0\), \(\log V_i>A g(b_a(i))\) infinitely often a.s. by independence and the same tail bound. This also holds if \(g\) is bounded, by the unbounded support of \(V_i\). Choose \(0<a<4/\pi\); at those radii \(r=b_a(i)\), the lower clock bound gives \(T_r\ge\sigma_{m_a(r)}\ge V_i\) for all large \(i\). Intersect over integer \(A\). This proves the infinite case of (2). For arbitrary deadlines, eventual \(T_r\le f(r)\) is equivalent by monotonicity of \(T_r\) to eventual \(T_r\le\inf_{s\ge r}f(s)\); the zero/infinite ratios for that envelope also decide the strict inequality in the original problem.

The same clock gives a joint version of the known in-distribution law without additional cover estimates. For \(0=t_0<t_1<\cdots<t_k\) and \(x_1,\ldots,x_k>0\),
\[
 \lim_{n\to\infty}\Pr\!\left[
   \frac{\log T_{\exp(\sqrt{nt_j})}}n\le x_j\ (1\le j\le k)\right]
 =\exp\!\left(-4\sum_{j=1}^k\frac{t_j-t_{j-1}}{\min_{\ell\ge j}x_\ell}\right).
\]
Indeed \(\max_{i\le m}\log V_i\le\log \sigma_m\le\max_{i\le m}\log V_i+\log m\), and the ranges of return indices between successive deterministic clocks have independent maxima. Squeeze all times simultaneously by the a.s. clock bounds with indices \(\lfloor(4/\pi\pm\epsilon)nt_j\rfloor\), apply the return tail, and let \(\epsilon\downarrow0\). The \(k=1\) case recovers the prior Dembo–Peres–Rosen–Zeitouni law; the second identity of (1) likewise recovers the prior Hough–Peres limsup by the classical origin-local-time LIL.
