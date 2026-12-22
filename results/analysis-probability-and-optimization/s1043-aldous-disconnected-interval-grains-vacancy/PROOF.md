# Disconnected interval grains: sharp vacancy without any spatial-extent condition

**Original question.** In *Probability Approximations via the Poisson Clumping Heuristic* (1989), [H12, equations (H12d–e), printed p.163](https://www.stat.berkeley.edu/users/aldous/Book2/book.pdf#page=173), Aldous considers Poisson translates of random collections of disjoint intervals and proposes the coverage probability $\exp(-L\psi)$, with $\psi=\theta\,\mathbb EN\,e^{-\theta\mathbb EB}$ for intensity $\theta$, component count $N$ and total grain length $B$. [H18, printed p.166](https://www.stat.berkeley.edu/users/aldous/Book2/book.pdf#page=176) explicitly asks to make this claim rigorous for disconnected grains. **Exact substantial prior.** [Hall, *Distribution of Size, Structure and Number of Vacant Regions in a High-Intensity Mosaic* (1985), Theorem 2 and (4.10), pp.244–245](https://link.springer.com/content/pdf/10.1007/BF02451430.pdf#page=8) already proves this coverage formula and the compound-Poisson total-vacancy law for a uniformly oriented random general polygon (a countably supported choice of finite unions of convex polytopes), under his smoothness and logarithmic spatial-extent conditions (4.4)–(4.6). He explicitly specializes (4.10) to finite unions of intervals. Rescaling the observation interval to unit length gives Hall's intensity $\lambda=\theta L$, grain scale $\delta=1/L$, and critical parameter $\xi=\tau/m$ for $\psi_\theta L\to\tau$; hence the earlier scope really does overlap. He also states the connected-interval obstruction (4.7), proved in [*Macroscopic properties of a linear mosaic*](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/abs/macroscopic-properties-of-a-linear-mosaic/B5D6C5D8AC79C1BD1474724C111CB7E2). [Janson (1986), §1](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6382-11511_2006_Article_BF02399201.pdf#page=1) instead imposes convex Euclidean grains. The new scope here removes **every spatial-extent tail restriction** for arbitrary finite-union interval grain laws with finite second moments of total length and component count, and gives a global Palm comparison, uniform count total variation, location/length marked convergence, and the short-window equivalent. It is not a first proof of H12e in Hall's class or a first observation of failure for sufficiently heavy interval lengths.

## 1. Statement

Let $K$ be a random nonempty compact finite union of nondegenerate intervals with disjoint components separated by positive gaps (merge touching intervals). Denote its component count by $N$ and its total length by $B$. Assume $\mathbb E(N^2+B^2)<\infty$; locations and gaps of the grain may have arbitrary tails. On $\mathbb R\times\{\text{grains}\}$ take a Poisson process with intensity $\theta\,dx\,Q(dK)$ for the law $Q$ of $K$, and set $M_\theta=\bigcup (x+K)$. Put $m=\mathbb EN$, $a=\mathbb EB$, and $\psi_\theta=\theta m e^{-\theta a}$. For each complementary interval $(T,T+D)$ of $M_\theta$, record $(\psi_\theta T,\theta mD)$. As $\theta\to\infty$ the resulting marked point process converges on bounded location windows to a Poisson process of intensity $dt\, e^{-z}dz$, $z>0$. In particular, if $\psi_\theta L_\theta\to\tau\in[0,\infty]$,
\[
 \mathbb P([0,L_\theta]\subset M_\theta)\longrightarrow e^{-\tau}.
 \tag{1}
\]
If instead one wants the first nontrivial probability when $\psi_\theta L_\theta\to0$, it is
\[
 \mathbb P([0,L_\theta]\not\subset M_\theta)
 \sim e^{-\theta a}(1+\theta m L_\theta).
 \tag{2}
\]
Thus at fixed positive length the leading failure probability is $L_\theta\psi_\theta$. If $\tau<\infty$, the longest and total vacancy lengths in the window, multiplied by $\theta m$, converge to respectively the maximum and sum of a Poisson($\tau$) number of independent mean-one exponentials, with both taken as zero when the count is zero. In fact for the unmarked number of gap starts in **any** finite-length Borel observation set $W_\theta$, the total variation distance from $\mathrm{Poisson}(\psi_\theta |W_\theta|)$ tends to zero uniformly in $W_\theta$.

As a genuinely disjoint range, take $K=[0,1]\cup[G,G+1]$ with $G>1$ and $\mathbb P(G>t)\asymp(\log t)^{-1/2}$ at infinity. Here $N=B=2$, but any translation of such a grain with $G>2r+1$ has a point outside $[-r,r]$. Hall's (4.6) therefore fails under every centering convention, while the full conclusions below apply. Conversely Hall's size assumptions can be weaker than our second moment for connected grains; no implication in that direction is claimed.

## 2. Exact intensity and Palm law

Write the intervals $[a_i,b_i]$ in order and let $\gamma_i=a_{i+1}-b_i$ for $i<N$, $\gamma_N=\infty$. A fixed compact test interval of length $s$ is intersected by finitely many grains a.s., since its expected number of hitting grains is $\theta H(s)$ with
\[
 H(s)=\mathbb E|K+[0,s]|
    =a+\mathbb E\left[s+\sum_{i<N}\min(s,\gamma_i)\right],
 \qquad 0\le H(s)-a\le ms,\quad (H(s)-a)/s\to m .
 \tag{3}
\]
Thus $M_\theta$ is locally a finite closed union. There are occupied points arbitrarily far in both directions a.s. (e.g. the shifted leftmost endpoints themselves form a homogeneous Poisson process). Distinct germs have no coincident endpoints a.s. by the diffuse location coordinate. A gap start is a right endpoint not covered by another grain; it has length $>s$ precisely when its own next gap exceeds $s$ and no other grain hits its next closed test interval of length $s$. For fixed $s$ the exact coincidence with another germ's endpoint causes no ambiguity. Mecke's identity then gives intensity $\psi_\theta(z)$ for the threshold process $\mathcal N_\theta^z$ of starts with $\theta mD>z$, where
\[
 s=z/(\theta m),\qquad m_s=\mathbb E\sum_i1_{\{\gamma_i>s\}},\qquad
 \psi_\theta(z)=\theta m_s e^{-\theta H(s)},\qquad
 \psi_\theta(z)/\psi_\theta\longrightarrow e^{-z}.
 \tag{4}
\]
In particular $\psi_\theta(0)=\psi_\theta$ exactly.

Write $D_{t,s}(K)=[t,t+s]-K$ for the forbidden germ locations at a given mark $K$, and use $D_{t,s}$ also for the subset of marked germ space. A Palm version at a threshold-$z$ start at 0 is obtained from the original Poisson process by deleting all its germs in $D_{0,s}$ and inserting an independent grain $K-b_i$ with joint law $m_s^{-1}\mathbb E\sum_i1_{\{\gamma_i>s\}}\delta_{(K,i)}$. This is a direct one-germ Mecke formula: the other germs conditioned to avoid $D_{0,s}$ form the independent restriction off it. Denote the Palm threshold-$w$ start process by $\mathcal N^{w;z}_\theta$, with the origin removed if present, where its physical test length is $u=w/(\theta m)$.

## 3. Global Palm difference bound

For every fixed $z,w\ge0$, the coupling from §2 satisfies
\[
 \mathbb E|\mathcal N_\theta^{w;z}\mathbin{\triangle}\mathcal N_\theta^w|=o(1)
 \quad\text{over the entire line};
 \tag{5}
\]
there is no truncation by grain span. Use the overlap and additional-shadow functions
\[
 J_{s,u}(t)=\mathbb E|D_{0,s}(K)\cap D_{t,u}(K)|,\qquad
 \ell(t)=a-J_{0,0}(t).
\]
Here $\ell(t)>0$ for every $t\ne0$: a compact positive-length grain cannot agree a.e. with a nonzero translate. It is continuous, tends to $a$ at infinity by dominated convergence at each compact grain, and $\ell(t)/|t|\to m$ as $t\to0$. For the last fact each grain's one-sided length loss equals $N|t|$ for sufficiently small $|t|$ and is bounded above by $N|t|$ at every $t$. Also
\[
 H(u)-J_{s,u}(t)\ge \ell(t)-ms,\qquad
 \int_{\mathbb R}J_{s,u}(t)\,dt
   =\mathbb E\big[|K+[0,s]|\,|K+[0,u]|\big]
   \le \mathbb E[(B+sN)(B+uN)] .
 \tag{6}
\]
The lower bound follows by retaining $D_{t,0}\setminus D_{0,0}$ except the extra root shadow; the integral is Fubini applied separately at each grain. These are the only bounds needed on long-range dependence.

There are four ways a start can differ.

* **Old start from a deleted grain.** By Mecke the expected count is at most $\theta e^{-\theta H(u)}\mathbb E[N(B+sN)]$: integrate the endpoint flag over germ locations in $D_{0,s}$. This tends to zero.
* **Old start blocked by the inserted grain.** Conditional on the inserted grain shape, integrate the original threshold intensity over the positions whose test intervals it hits; their total length is at most $B+uN$ for that grain. Independence from the original process and the endpoint-biased root law bound the cost by $\psi_\theta(w)\mathbb E[N(B+uN)]/m_s=o(1)$.
* **New start from the inserted grain, other than the root.** Conditional on its selected right endpoint, its other endpoints are at nonzero offsets $t=b_j-b_i$. Each has chance at most $\exp[-\theta(H(u)-J_{s,u}(t))]\le e^z e^{-\theta\ell(t)}$ to be unblocked by the retained Poisson process. Dominated convergence using $\mathbb EN^2<\infty$ gives an $o(1)$ expectation.
* **New start from a retained grain, revealed by deletions.** For its endpoint to be at $t$, its own grain cannot hit the root test interval and the inserted root grain cannot hit its test interval. The remaining retained germs must avoid its test interval, while at least one deleted germ must hit it. By the independent Poisson split and Mecke, the intensity is bounded by
\[
 \theta m\,A_\theta(t)e^{-\theta(H(u)-J_{s,u}(t))}
                  (1-e^{-\theta J_{s,u}(t)}) ,
 \tag{7}
\]
where $A_\theta(t)\le1$ bounds the two root–candidate mutual tests after averaging endpoint choices. Let $\nu(h)=\mathbb E\sum_j1_{\{b_j-a_j\le h\}}$, so $\nu(h)\to0$ as $h\downarrow0$. At $t>0$, a candidate ending at $t$ with component length $>t$ covers the earlier root point and is disallowed. At $t<0$, a root component of length $>|t|$ covers the earlier candidate point and is disallowed. Hence $A_\theta(t)\le\nu(|t|)/\min(m,m_s)$ in either case. Near zero, use (6), $\ell(t)\ge c|t|$, $m_s\to m$, and substitute $v=\theta|t|$; the integral of (7) tends to zero by $\nu(v/\theta)\to0$ and exponential domination. Outside any fixed neighborhood of zero, $\ell(t)$ has positive infimum; use $1-e^{-\theta J}\le\theta J$ and the finite uniform bound on the integral in (6). Again the rate tends to zero.

This proves (5). The same new-retained estimate for **positive** $t$ works when deleting germs which cover 0 but *not* inserting a root grain: then the suppression uses only the later candidate covering the earlier point. Consequently for ordinary conditioning on 0 vacant, the expected number of positive gap starts gained over the entire half-line is $o(1)$.

## 4. Poisson limits, coverage, and a necessary caveat

For unmarked counts, the one-dimensional Poisson Stein equation with bounded solution first difference at most $\min(1,1/\lambda)$ for a set indicator and mean $\lambda$ applies directly to (5): by the Palm identity, the size-biased count in $W$ is a root plus the Palm other count with root uniform in $W$. Their other-count difference is bounded in mean by (5), uniformly in the translated window. Multiplying the Stein first difference by $\lambda$ proves the claimed total variation bound (and the zero-length case is trivial). This is the usual count Palm form of Stein–Chen; see [Barbour–Holst–Janson, *Poisson Approximation*, Ch.1](https://doi.org/10.1093/oso/9780198522355.001.0001).

For marked convergence an elementary Laplace argument also works. Let $f$ be a nonnegative test function constant, say $c_j$, on finitely many disjoint rectangles $B_j$ of bounded rescaled location and length bin $(z_j,w_j]$, and zero elsewhere. Put $Z_\theta=\langle f,\mathcal Q_\theta\rangle$ for the rescaled marked process, and $L_\theta(t)=\mathbb E e^{-tZ_\theta}$, $0\le t\le1$. In differentiating, Campbell's formula inserts one root, contributing $c_j e^{-t c_j}$ if its mark lies in $B_j$. For the other-process expectation on that event, represent the bin by the difference of the exceedance Campbell measures at $z_j$ and $w_j$. Under either threshold Palm law the expectation of the same exponential of the *other* process is $L_\theta(t)+o(1)$ uniformly: $f$ uses finitely many threshold counts, each of which differs by $o(1)$ in mean by (5), and the root is removed. This is uniform in root location by stationarity; if $w_j=\infty$ omit the second term. Since the scaled window exceeds at bounded expected rates, the resulting differential equation is
\[
 L_\theta'(t)=-L_\theta(t)\sum_j c_j e^{-t c_j}\mathbb E\mathcal Q_\theta(B_j)+o(1).
\]
Solving from $L_\theta(0)=1$ and using (4) gives the Poisson Laplace functional with intensity $dx\,e^{-z}dz$. Step approximations on bounded windows extend to continuous compactly supported tests by bounded first moments. At a window boundary the probability of being in a vacancy is just $e^{-\theta a}$; gaps cut by the window endpoints are therefore negligible in distribution. Long marks are tight since the expected number with mark $>A$ tends to $\tau e^{-A}$. These facts give (1) at finite $\tau$ and the maximum and total vacancy laws. If $\tau=\infty$, monotonicity in window length and the finite-$\tau$ result give a zero coverage limit.

For (2), put $Y=\mathcal N^0_\theta([0,L_\theta])$ and $\lambda=\psi_\theta L_\theta$. The unmarked Palm coupling gives $\mathbb E Y(Y-1)\le\lambda(\lambda+o(1))$, so $\mathbb P(Y\ge1)=\lambda+o(\lambda)$ when $\lambda\to0$. Conditioning on 0 vacant, the positive-half-line comparison at the end of §3 bounds $\mathbb E[Y\mid 0\notin M_\theta]\le\lambda+o(1)$. The events $Y\ge1$ and vacancy at 0 exhaust coverage failure (random endpoints are not exactly $L_\theta$ a.s.), so adding their probabilities and subtracting the negligible intersection proves (2), including windows much shorter than $1/\theta$.

**Explicit illustration of the earlier first-moment obstruction.** Take a single random interval of length $B$, with survival probability $1$ below $e^e$ and $1/(t\log t(\log\log t)^2)$ at $t\ge e^e$ (the jump is an atom at $e^e$). Then $a=\mathbb EB=e^e+1<\infty$ and $\mathbb E(B-L)_+=1/\log\log L$ for $L\ge e^e$. At $L_\theta=\tau e^{\theta a}/\theta$ with any fixed $\tau>0$, we have $\psi_\theta L_\theta=\tau$. But the number of grains individually covering the entire window is Poisson with mean $\theta\,\mathbb E(B-L_\theta)_+=\theta/\log\log L_\theta\to\infty$, so coverage tends to one, not $e^{-\tau}$. The finite-second-moment theorem above distinguishes true rare gap separation from this heavy-tail obstruction.
