# Estimating exponential first-passage time still takes linear time with known topology and rate multiset

Research manuscript, 18 December 2026. Independently checked within the project; not externally refereed.

## 1. Statement and scope

In the [Aldous–Li observation model](https://doi.org/10.1007/s10955-017-1838-3), each edge of a finite weighted graph produces an independent Poisson interaction process of rate $w_e$. For fixed marked vertices $u,v$, let $X_w$ be the first-passage time between them for independent exponential edge lengths of rates $w_e$, and $\Gamma(w)=\mathbb E X_w$. The estimator may observe every edge timestamp, stop adaptively, and randomize.

For every sufficiently large integer $m$, there is a **known** connected planar simple graph of maximum degree three, with two known marked vertices and a **known multiset** of positive edge rates, on which every estimator that is within relative error $1/4$ with probability at least $7/8$ for each of the allowed rate assignments has, on some fixed deterministic assignment $w$ with $\Gamma(w)\asymp m$, probability at least $59/80$ of observing longer than $c_0\Gamma(w)$, for a universal $c_0>0$. Its expected observation time is consequently $\Omega(\Gamma(w))$. All weighted degrees lie in $[1,3]$. The topology is even series-parallel and has $\Theta(m^2)$ vertices. The hard assignments match not only the rate multiset, but also the number of high-rate candidate legs on each side separately. The estimator can be told this entire two-class model before observing anything.

[Aldous–Li §5.1](https://www.stat.berkeley.edu/~aldous/Papers/aldous_li.pdf#page=18) uses a collection of short parallel routes to motivate a linear-time obstruction for arbitrary networks. Its heuristic, also in [Xiang Li’s thesis, §6.1](https://escholarship.org/content/qt29k2m4p2/qt29k2m4p2_noSplash_231b87bce5d79fe18983da4e3f854ecf.pdf#page=43), restricts attention to observations lying on complete observed paths; an unrestricted estimator can in fact use all the partially observed paths and singleton edges. The present obstruction holds for the entire timestamp data even with identical known support and rate multiset. In the unrestricted model there is a simpler pointwise obstruction: add an independent rate $C/\Gamma(w)$ to the $u$–$v$ pair (possibly already present). The new mean is at most $\Gamma(w)/C$, and the records through $t$ couple until the first additional interaction, giving total variation at most $Ct/\Gamma(w)$. This gives the unrestricted lower bound directly, but cannot be used when the topology and rate multiset are both known. We do not claim to settle the separate conjecture about the edge-disjoint-path trigger under additional hypotheses.

## 2. Two assignments on one labeled graph

Begin with a unit-rate path of $m$ edges between $u,v$. Take $N=2^L$ with $L=\lceil2\log_2m\rceil$, so $m^2\le N<2m^2$. At $u$ and $v$ attach two complete binary trees of height $L$, with their roots identified with $u$ and $v$, and all tree edges of rate 1. For each matched pair of leaves $\ell_i,r_i$ of the left and right trees, add a new vertex $x_i$ linked to both these leaves; call these two edges the legs of its bridge. Attach a private unit-rate leaf at each $x_i$. The graph is simple and of maximum degree three. Place the two trees facing each other in the plane in matching leaf order and route the base path along the exterior: the bridges do not cross. Equivalently the two trees and bridges can be formed recursively by parallel composition of the two matched-subtree networks, with end tree edges in series; the base path is a further parallel branch and the private leaves are tree attachments. There are $m+1+2(2N-2)+2N=6N+m-3$ vertices.

Let $C=128$, $\theta=1/16$, and set the high and low leg rates to
\[
                             w=\frac{C}{m\sqrt N},\qquad w_0=\frac{\theta}{Nm}.
\]
For sufficiently large $m$ one has $0<w_0<w\le1$, and all weighted degrees are then in $[1,3]$. Let $S$ be a uniformly random size-$N/2$ subset of $[N]$, used only to define two mixtures over deterministic assignments.

* Under model 0, bridge $i$ has left leg high if $i\in S$, and right leg high if $i\notin S$; its other leg is low.
* Under model 1, both legs are high if $i\in S$, and both are low otherwise.

Both have $N$ high and $N$ low legs, and $N/2$ high legs on each side. All remaining rates and all labels are the same.

If the low legs are removed under model 0, the route through the gadget disappears: each helper is attached to only one tree, so every $u$–$v$ simple path is the base path. Denote its passage time by $V$, with $\mathbb E V=m$ and $\mathbb E V^2=m^2+m\le2m^2$. The minimum $G$ of the $N$ low edge lengths is independent of $V$ and is exponential of rate $Nw_0$. A non-base path must use one low leg, so pointwise
\[
                         \min(V,G)\le X_w\le V.
\]
Since $\mathbb E[\min(V,G)\mid V]=(1-e^{-Nw_0 V})/(Nw_0)\ge V-Nw_0 V^2/2$, every null mean lies in $[(1-\theta)m,m]$.

Under model 1 there are exactly $N/2$ high-high bridges. Their two-leg times are independent $\operatorname{Gamma}(2,w)$ random variables. The mean of their minimum is at most $5/(w\sqrt{N/2})$: at rate one the CDF is at least $e^{-1}x^2/2$ for $0\le x\le1$, and the negative log-survival $x-\log(1+x)$ grows at slope at least $1/2$ for $x\ge1$. Integrate these two tail bounds and rescale. Select a bridge minimizing its two-leg time; its index is independent of the tree-edge lengths. The mean cost of the remaining two tree segments to this bridge is exactly $2L$. Consequently
\[
          \Gamma(w)\le 2L+\frac{5\sqrt2}{C}m < \tfrac14m
\]
for every alternative and all sufficiently large $m$.

One may instead take $N=2$, keeping all estimates below unchanged and giving $m+9$ vertices with minimum individual rate $1/(32m)$. The larger choice above isolates the effect of many rare candidate bridges.

## 3. Total variation for complete timestamp histories

Use on each potential leg an independent baseline Poisson clock of rate $w_0$ and an independent latent extra clock of rate $w-w_0$. The data keep all baseline events and keep a leg’s extra events if and only if it is high. All these clocks, the known-edge clocks, and any estimator randomization are independent of $S$. Conditional on all clock histories through time $t$ **before** filtering, let a leg query its bridge index if it has a latent extra event. Each leg queries with probability $p=1-e^{-(w-w_0)t}\le wt$. The probability some index is queried by both sides is at most $Np^2$.

On the complement there are $k$ distinct queried indices. Their $S$-membership vector has the law of fair bits obtained by drawing from a list of $N/2$ zeros and $N/2$ ones **without replacement**. Its total variation distance to $k$ independent fair bits is at most $k(k-1)/(2N)$: sample uniform labels with replacement, condition on no repeated labels, and use the collision bound. In model 0 one complements the right-side membership bits and in model 1 one does not; either transformation of independent fair bits has the same law. Thus on this good query event, the two conditional laws of filtered histories have TV distance at most $k(k-1)/N$. The unconditioned number of queried legs is $\operatorname{Bin}(2N,p)$, so by averaging over the common unfiltered clock histories,
\[
 d_{\rm TV}\bigl(\mathcal L_0(\mathrm{observations\ through}\ t),
                \mathcal L_1(\mathrm{observations\ through}\ t)\bigr)
 \le Np^2+\frac{(2N)(2N-1)}N p^2
 \le 5Nw^2t^2=5C^2(t/m)^2.
\tag{3}
\]
The argument bounds timestamps, not just counts or complete paths. Adding common independent estimator randomization does not increase total variation.

Set $t_0=m/(20C)$; (3) is at most $1/80$. If an estimator stops at $T$ and reports $\widehat\Gamma$, the event $A=\{T\le t_0,\ \widehat\Gamma>m/2\}$ is measurable by $t_0$. A correct model-0 report exceeds $m/2$ and a correct model-1 report is less than $m/2$. Thus
\[
 \mathbb P_0(T\le t_0)\le\mathbb P_0(A)+1/8
                      \le\mathbb P_1(A)+1/80+1/8
                      \le 21/80.
\]
The null mixture average gives a fixed deterministic null assignment with probability at least $59/80$ of $T>t_0$. Since its mean is at most $m$, this proves the asserted lower bound with $c_0=1/(20C)$.

Finally the order $\Gamma(w)$ for fixed accuracy and confidence is achievable uniformly without knowing the rates. As observed by Aldous–Li, exponential FPP can be exactly simulated from the interaction clocks by starting with $u$ infected and infecting a new vertex at any interaction across the infected boundary; first arrival at $v$ has the exponential FPP distribution by memorylessness. Restart at that stopping time to obtain independent copies. The survival function of one copy is submultiplicative, since restarting from the already grown set can only accelerate the next phase using common future clocks. Integrating $\mathbb P(X_w>s+t)\le\mathbb P(X_w>s)\mathbb P(X_w>t)$ over $s,t\ge0$ gives $\mathbb E X_w^2\le2\Gamma(w)^2$. Chebyshev's inequality for the mean of a fixed number of independent copies now gives the stated accuracy and confidence in expected time $O(\Gamma(w))$.
