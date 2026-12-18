# The exponential workload rate for a Cox multiserver queue

Research manuscript, 18 December 2026.

[Miyoshi and Rolski, *Ross-Type Conjectures on Monotonicity of Queues*, Australian & New Zealand J. Stat. 46 (2004), 121–131, §4.3](https://doi.org/10.1111/j.1467-842X.2004.00318.x), [author's full preprint p.12](https://math.uni.wroc.pl/~rolski/Publications/darylF2f.pdf#page=12), conjectures that the exponential stationary workload-tail rate in a Cox/GI/\(k\)/\(\infty\) queue is monotone under speedup of an increasing-directionally-convex-regular intensity. We prove this, with the nondecreasing direction, without requiring a preexisting exponential-tail asymptotic. In fact the exponential-moment threshold of the FCFS total workload equals that of a pooled server of speed \(k\), for any stationary Cox intensity; the virtual-wait threshold at an arbitrary time is \(k\) times the same threshold.

The bounded-service additive pooled comparison has older roots in [Loulou (1973), equations (9)–(10)](https://doi.org/10.2307/3212380); see [Grosof–Harchol-Balter–Scheller-Wolf (2022), §4.1.1](https://www.cs.cmu.edu/~harchol/Papers/QUESTA22WCFS.pdf#page=13). [Sadowsky–Szpankowski (1995), Parts I–II](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/abs/probability-of-large-queue-lengths-and-waiting-times-in-a-heterogeneous-multiserver-queue-i-tight-limits/E189DF941D099F85AA35FF7CD1167B24) obtain sharper tail limits within classical independent interarrival/service models, and Miyoshi–Rolski Theorem 2 already gives increasing convex workload ordering for one server under regularity. The new scope is the unbounded-service Cox multi-server reduction and the resulting stated conjecture; no claim of new single-server theory or a general tail-prefactor result. Exact-phrase and citation searches did not locate this scope.

## 1. Model and statement

Let \(\lambda(t)\ge0\) be jointly measurable stationary, locally integrable almost surely, with \(0<\mathbb E\lambda(0)<\infty\). Conditional on its whole path, arrivals are Poisson of intensity \(\lambda(t)\,dt\), with i.i.d. service sizes \(B\) independent of the point process and intensity. Use \(k\) identical rate-one servers, a common FCFS queue, and no abandonments or vacations. Write \(V_k=\sup_{u\ge0}(A_u-ku)\), with \(A_u\) the sum of service sizes arriving in \((-u,0]\). Write \(W\) for the total unfinished work in the usual stationary version obtained by starting empty in the remote past, and \(D\) for the virtual waiting time of a job inserted at time zero. We use these variables when the stationary queue is finite (the positive-threshold proof below also proves finiteness from that of a positive exponential moment of \(V_k\)). For a nonnegative random variable \(Y\), let \(\alpha(Y)=\sup\{\theta\ge0:\mathbb E e^{\theta Y}<\infty\}\). Then
\[
                   \alpha(W)=\alpha(V_k),\qquad
                   \alpha(D)=k\,\alpha(V_k). \tag{1}
\]
We may take \(B>0\) almost surely: zero-size jobs have no effect on the workload vector or virtual wait, and can be removed by independent thinning (the intensity is multiplied by \(\Pr(B>0)\)). The case of identically zero work is trivial.

## 2. A conditional bound for old jobs still in service

Fix any deterministic locally finite arrival schedule, a finite empty start, and a unit slab \([a,a+1]\). Define \(U(a)\) to be the supremum, on this slab including one-sided limits, of the total in-service residual work in the queue obtained by deleting all jobs arriving at or after \(a\). For any \(\theta>0\) such that \(\mathbb E[(1+B)e^{\theta B}]<\infty\), there is a finite constant \(C_\theta\), depending only on \(k,\theta,B\), with
\[
                 \mathbb E[e^{\theta U(a)}\mid\text{arrival schedule}]\le C_\theta. \tag{2}
\]
The bound is uniform over the schedule, start and slab.

Here are the details accounting for the adaptive service starts. Reveal a service size only when its job starts; FCFS and a fixed order for simultaneous events make the choice of start time and job independent of that unrevealed mark. The remaining fresh sizes can equivalently be drawn from independent i.i.d. sequences at the \(k\) servers. Conditional on any revealed history (also at a start, before or after its mark as specified), the expected number of **future** starts in any specified unit interval is at most a constant \(C_0=C_0(k,B)\). To see this, first condition up to the left endpoint of the interval if it is still in the future. Per server count its first new start, if any, and observe that successive starts are separated by at least the preceding service lengths. The count is bounded by one plus a renewal count over length one from fresh i.i.d. lengths; counting ties among simultaneous starts in a fixed order or a start at the bin edge can only cost a further \(k\). The renewal mean is finite since
\(\Pr(B_1+\cdots+B_m\le1)\le e(\mathbb E e^{-B})^m\).
This holds for any remaining subinterval if the current history is already within the bin, and is trivial if the bin is already past.

For specified deterministic unit bins \(J_1,\ldots,J_r\) and nonnegative functions \(g_1,\ldots,g_r\), the expected sum over chronologically ordered distinct starts with start \(i\) in \(J_i\), weighted by \(\prod_i g_i(B_i)\), is at most
\[
                      C_0^r\prod_{i=1}^r\mathbb E g_i(B). \tag{3}
\]
Indeed the conditional version follows by induction. For each potential first start, condition immediately after revealing its mark to bound the expected sum over all remaining ordered starts by the induction bound, independent of that realized mark or schedule. Since its bin membership and occurrence as a start are known before the mark, its expected weight can then be replaced by \(\mathbb E g_1(B)\), using the uniform bound on the expected number of eligible starts from the current history. Enumerating successive starts from the finite beginning and using Tonelli justifies these sums, including overlapping bins and multiple starts in one bin. Future externally scheduled arrivals, already conditioned on, do not change freshness of service marks.

A job whose service touches the slab starts in one of the bins \(J_h=(a-h,a+1-h]\), \(h=0,1,\ldots\), and its length is at least \((h-1)_+\). At any moment at most \(k\) such jobs are in service; their residuals are at most their full lengths. Thus \(e^{\theta U(a)}\) is bounded by the sum, for \(0\le r\le k\), of all ordered \(r\)-tuple start weights from these bins, with \(g_h(B)=e^{\theta B}\mathbf 1_{\{B\ge(h-1)_+\}}\). Include the empty tuple for empty service. Apply (3) and sum the bins:
\[
 C_\theta := \sum_{r=0}^{k}
               \left(C_0\sum_{h\ge0}\mathbb E g_h(B)\right)^r<\infty,
\]
where one may choose the right side for \(C_\theta\) because the inner sum is at most \(\mathbb E[(B+3)e^{\theta B}]\). This proves (2).

## 3. Last idle time and the Cox exponential margin

Work first from a finite empty start with the two-sided input. Let \(\tau\le0\) be the end of the last idle period of at least one server before zero; take \(\tau=0\) if an idle interval reaches zero. At \(\tau^-\) no jobs are waiting, and thereafter all \(k\) servers are busy for almost all times up to zero. These are finite-schedule assertions on the finite run, where there are only finitely many arrivals and completions. At zero or any deterministic bin endpoint there is no arrival almost surely. For the slab \([-j-1,-j]\) containing \(\tau\), divide the jobs at \(\tau^-\) by whether they arrived before \(a=-j-1\). The older jobs have the same starts and services as if all later arrivals were deleted, by FCFS, so their residual sum is at most \(U(a)\). Those arriving at or after \(a\) but before \(\tau\) cost at most their full marks, and are disjoint from the arrivals at or after \(\tau\). Conservation of work gives the pathwise bound
\[
                 W^{\rm finite}(0)\le U(-j-1)+A_{j+1}-k j. \tag{4}
\]
In particular the term \(A_{j+1}\) counts the newer jobs' marks once, not again as part of \(U\), and includes the arrival beginning the full-busy period if there is one. If the slab extends before the empty start, its unused marks only enlarge the right side. Exponentiate and sum over all \(j\ge0\). Given the entire arrival schedule, each \(U(-j-1)\) uses only marks of jobs arriving before \(-j-1\), and is independent of \(A_{j+1}\). Applying (2) yields
\[
             \mathbb E e^{\theta W^{\rm finite}(0)}
                  \le C_\theta\sum_{j\ge0}\mathbb E e^{\theta(A_{j+1}-kj)}. \tag{5}
\]

Suppose \(0<\theta<\theta'\) and \(\mathbb E e^{\theta' V_k}<\infty\). Set \(m(\eta)=\mathbb E e^{\eta B}-1\), and \(\Lambda_u=\int_{-u}^0\lambda(t)\,dt\). The inequality \(V_k\ge A_1-k\) and the positive probability of a nonempty Cox interval imply \(m(\theta')<\infty\). Thus \(\mathbb E[(1+B)e^{\theta B}]<\infty\). The Cox identity and strict convexity of \(m\) give, with \(r=m(\theta)/m(\theta')<\theta/\theta'\),
\[
\begin{split}
 \mathbb E e^{\theta(A_u-ku)}
 &=e^{-k\theta u}\mathbb E e^{m(\theta)\Lambda_u}\\
 &\le e^{-k(\theta-r\theta')u}
                    \big(\mathbb E e^{\theta'(A_u-ku)}\big)^r\\
 &\le e^{-k(\theta-r\theta')u}\big(\mathbb E e^{\theta' V_k}\big)^r .
\end{split} \tag{6}
\]
Consequently (5) is finite, uniformly over the finite empty start. The sorted Kiefer–Wolfowitz workload vectors increase coordinatewise as the empty start moves earlier: the update adds a mark to the least coordinate, sorts and then subtracts elapsed time with clipping at zero, all of which preserve the ordered comparison. Thus monotone convergence applies to the canonical stationary workload. Conversely, at most \(k\) work is served per time unit, so \(W\ge A_u-ku\) for every \(u\) (first for the finite queue for windows from its start, then in the remote-past limit). This proves \(\alpha(W)=\alpha(V_k)\), also if the common threshold is zero.

## 4. Virtual waiting and monotonicity in the modulation speed

A useful equivalent formula for the pooled threshold is
\[
 \alpha(V_k)=\sup\{\theta>0:m(\theta)<\infty,\ \Psi(m(\theta))<k\theta\},
 \qquad
 \Psi(h)=\limsup_{u\to\infty}u^{-1}\log\mathbb E e^{h\Lambda_u}. \tag{7}
\]
Take an empty supremum as zero. For any \(\theta\) strictly inside the moment interval, (6) gives the strict inequality in (7). Conversely, the strict inequality gives geometric decay of \(\mathbb E e^{\theta(A_j-kj)}\) for large integers \(j\) and finiteness for smaller \(j\) by monotonicity of \(\Lambda_j\). The same sum as in (5), now just covering the supremum of \(A_u-ku\) by unit windows, gives \(\mathbb E e^{\theta V_k}<\infty\). The function \(\Psi(h)/h\) is nondecreasing on \(h>0\) by convexity of each log-moment and preservation of that slope inequality by the limsup. Also \(\Psi(h)\ge h\mathbb E\lambda(0)\) by Jensen.

For completeness the stationary virtual waiting time is the minimum of the sorted workload vector. If \(B_R=B\wedge R\), monotone Kiefer–Wolfowitz updates give \(D\ge D_R\). The bounded-service vector has spread at most \(R\), since adding at most \(R\) to a least coordinate, sorting and clipping after a drain all preserve this property from empty. Hence \(kD_R+(k-1)R\ge W_R\ge V_{k,R}\), and \(D_R\le W_R/k\), giving \(\alpha(D_R)=k\alpha(V_{k,R})\) by the first result. Let \(\alpha=\alpha(V_k)\). For \(\theta>\alpha\) with \(m(\theta)<\infty\), choose \(\theta_0\in(\alpha,\theta)\). Then \(\Psi(m(\theta_0))\ge k\theta_0\) by (7) and \(m_R(\theta)/\theta>m(\theta_0)/\theta_0\) for large \(R\) by strict convexity and monotone convergence. Thus \(\Psi(m_R(\theta))>k\theta\), so \(\alpha(V_{k,R})\le\theta\) by the strict-necessity part of (7). If \(m(\theta)=\infty\), the same conclusion follows from \(m_R(\theta)\to\infty\) and the above linear lower bound on \(\Psi\). Therefore \(\alpha(V_{k,R})\downarrow\alpha\). Since \(D_R\le D\le W/k\), we get \(\alpha(D)=k\alpha\) as asserted. This is an arbitrary-time virtual wait, not an additional arrival-Palm claim.

Finally \(\le_{\rm idcx}\)-regularity in the source says that increasing the gaps in a finite time sample decreases its law in increasing directionally convex order. Thus, for \(c_2\ge c_1>0\), finite samples of \(\lambda(c_2\,\cdot)\) are below the corresponding samples of \(\lambda(c_1\,\cdot)\). In particular
\(\mathbb E e^{h\Lambda_u(c_2)}\le\mathbb E e^{h\Lambda_u(c_1)}\) for each \(h,u\ge0\) by integrating these sample inequalities. Here is a justification requiring only measurable sample paths. Take \(n\) independent uniform times on \([-u,0]\), independent of the intensity, condition on their values and test by \(g((u/n)\sum_i\lambda(c t_i))\), for increasing convex Lipschitz \(g\); the test is increasing directionally convex. Conditional on a locally integrable path the sample average converges almost surely to the time average, and unconditional uniform integrability of these averages follows by Jensen and a convex superlinear integrability gauge for the common marginal \(\lambda(0)\). Pass to the limit in these Lipschitz expectations and then increase \(g\) to \(e^{h x}\) using its linear-tangent truncations. This proves the asserted Laplace comparison independently of any path Riemann regularity assumption.

Equation (7) now gives nondecreasing \(\alpha(V_k(c))\), hence nondecreasing \(\alpha(W(c))\) and \(\alpha(D(c))\) by (1). The positive exponential-moment threshold of any nonnegative \(Y\) equals its lower logarithmic tail decay rate \(\liminf_{x\to\infty}[-x^{-1}\log\Pr(Y>x)]\), by exponential Markov and the tail integral for moments. It equals \(\gamma(c)\) whenever the exponential rate of the conjecture is defined. Thus the desired monotonicity holds, without asserting existence of an exact exponential asymptotic for arbitrary input. \(\square\)
