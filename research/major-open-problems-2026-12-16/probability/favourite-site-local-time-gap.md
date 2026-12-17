# The \(n^{1/4}\) exponent of the gap between the top two site local times

Companion to [the tie-frequency theorem](erdos-revesz-favourite-site-ties.md), 17 December 2026. Proof independently checked; literature priority remains provisional. This is the gap between frequencies of two distinct sites, not the gap between the two highest positions of the path.

Let \(G_n\) be the largest minus second-largest value of \((L_n(x))_{x\in\mathbb Z}\), counted with multiplicity across distinct sites. In particular \(G_n=0\) exactly when the maximum is tied. For every centred, nondegenerate finite-variance integer-increment walk,
\[
 \Pr(G_n\le a)\ll (a+1)n^{-1/4}\sqrt{\log(n+2)}+n^{-3/4}
                       \qquad(a\ge0).                                 \tag{G1}
\]
For simple symmetric walk \(G_n=O(n^{1/4}\log n)\) eventually almost surely. Therefore for simple symmetric walk
\[
                     \frac{\log(1+G_n)}{\log n}\longrightarrow\frac14
                           \quad\text{in probability}.
\]
It also converges in natural density almost surely, meaning that the relative number of times at which it is more than any fixed \(\delta>0\) from \(1/4\) tends to zero. This does not claim a limiting distribution after division by \(n^{1/4}\) or convergence along all times.

## Small-gap estimate

Use the main note's exposure under either parity \(p\); the exposed radius \(R_p\) bounds all orientations, \(\mathbb E\sqrt{R_p+1}=O(n^{1/4})\), and every high favourite belongs to one of the two candidate sets except on an event of probability \(O(n^{-3/4})\). A candidate \(x\) uses the deterministically chosen batch of size \(m\ge c n/(R_p+1)\); on \(R_p\le n^{7/8}\) this goes to infinity faster than \(\log n\). Condition on all the other coins, at this candidate only. As in the main note, only \(L_n(x)=u+B\) and \(L_n(y)=v-B\) vary, with \(B\sim\operatorname{Bin}(m,1/2)\). The signed lead of \(x\) over all other sites is
\[
 D(B)=\min(B+u-C,\ 2B+u-v),\qquad C=\max_{z\notin\{x,y\}}L_n(z).
\]
Its increment in any one integer step of \(B\) is at least one, so the band \(0\le D(B)\le a\) occupies at most \(\lfloor a\rfloor+1\) successive possible values of \(B\).

Write \(\ell=\log(n+2)\). If \(a+1\) is at least a suitably small constant times \(\sqrt{n/((R_p+1)\ell)}\), the conditional bound \(1\ll (a+1)\sqrt{(R_p+1)\ell/n}\) is already enough for the union. Otherwise \(a+1\ll\sqrt{m/\ell}\) uniformly over all candidate batches. If the band contains a possible value \(b\) within \(\sqrt{10m\ell}\) of \(m/2\), let \(b_0\) be the largest integer value in the entire band. It satisfies \(0\le b_0-b\le a\) and is still in the central region of width \(2\sqrt{10m\ell}\). For \(1\le j\le\lfloor\sqrt{m/\ell}\rfloor\), the ratio formula for successive binomial masses gives
\[
 \Pr(B=b_0+j)\ge c\,\Pr(B=b).
\]
Indeed there are \(O(\sqrt{m/\ell})\) factors, each at least \(1-C_1\sqrt{\ell/m}\), and the indices stay away from both ends of \([0,m]\). Each of these tail values makes \(D(B)>a\). Thus the central band probability is at most \(C_2(a+1)\sqrt{\ell/m}\Pr(D(B)>a)\). Its noncentral part is \(O((n+2)^{-20})\) by Hoeffding, including when there was no central value.

Now integrate over the other coins separately for each \(x\), then sum conditional on the common exposure. Events that \(x\) is ahead of all other sites by strictly more than \(a\) are disjoint across \(x\). Dropping good-stack clauses in the conditional comparison as in the main note, summing over at most \((n+1)|D_0|\) candidates, averaging the exposed radius, and adding the \(O(n^{-3/4})\) exception proves (G1).

## Upper bound for simple symmetric walk

For \(x\in\mathbb Z\), set \(g_x(y)=|y-x|-|y-(x+1)|\) and let \(L_n^-(x)=\sum_{j=0}^{n-1}1_{\{S_j=x\}}\). Directly from the two possible steps,
\[
 N^x_n=g_x(S_n)-g_x(S_0)-\{L_n^-(x)-L_n^-(x+1)\}
      =\sum_{j<n}1_{\{S_j\in\{x,x+1\}\}}(S_{j+1}-S_j).
\]
The right side is a martingale with conditional symmetric sign at each active step. Its variance clock is \(V^x_n=L_n^-(x)+L_n^-(x+1)\le2M_n\). For any real \(\lambda\), the elementary bound \(\cosh\lambda\le e^{\lambda^2/2}\) shows \(\exp(\lambda N^x_n-\lambda^2 V^x_n/2)\) is a supermartingale starting at one. Thus \(\Pr(|N^x_n|>t,V^x_n\le v)\le2e^{-t^2/(2v)}\). As in §3 of the main note, the geometric block tail for one discovered site's visits, followed by a union over at most \(n+1\) discovered sites, gives \(\Pr(M_n>C\sqrt n\log n)\le O(n^{-3})\) for sufficiently large fixed \(C\). Choose \(v=2C\sqrt n\log n\) and \(t=C' n^{1/4}\log n\), union over the \(O(n)\) possible nonzero-gradient edges, and use Borel–Cantelli. Since \(|g_x(S_n)-g_x(S_0)|\le2\) and the difference for the inclusive local times differs by at most one, the largest adjacent gradient is \(O(n^{1/4}\log n)\) eventually almost surely. The runner-up is at least as large as the local time at a neighbor of any favourite, so this bounds \(G_n\).

Now (G1) gives \(\Pr(G_n\le n^{1/4-\delta})=O(n^{-\delta}\sqrt{\log n})\) for \(0<\delta<1/4\). It implies both the lower side in probability and, by Markov and Borel–Cantelli along dyadic horizons, density zero almost surely of such low-gap times. For example their count up to \(n\) is \(O(n^{1-\delta/2})\) almost surely. The a.s. upper bound on the gap supplies the other side. Targeted searches for order-statistics results for *site local times* did not identify this gap estimate; standard topmost-gap results for random walks concern their largest positions instead.
