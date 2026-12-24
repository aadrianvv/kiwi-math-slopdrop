# A near-linear variance bound in Aldous's mean-field shortest-path model

Research draft, 18 December 2026. A companion to the exponential-grid and Euclidean variance theorem, addressing the third model in [Aldous, *The Nearest Unvisited Vertex Walk on Random Graphs*, §4.2 and §5.4](https://escholarship.org/content/qt90j8z5bk/qt90j8z5bk.pdf#page=16). The proposed order-\(n\) variance lower bound in the mean-field shortest-path metric is not proved here. Instead we give \(n/\log n\) and a corresponding anti-concentration bound by comparing the information in two scale experiments. The complete graph has independent exponential *edge lengths*, and the walk uses their shortest-path metric. This is the model of [Bringmann–Engels–Manthey–Raghavendra Rao (2014 preprint; MFCS 2013 extended abstract), §4.2](https://www.cse.iitm.ac.in/~bvrr/conf/BEMR13.pdf#page=9), whose bounds are for the expected order and approximation of the nearest-neighbor tour, not its variance. The independent direct intercity-cost law of [Bandyopadhyay–Sajadi (2014)](https://www.isid.ac.in/~antar/Publications/PDF/11-BaSa14.pdf) is different.

## 1. Result and a large-probability length lower bound

Take \(K_n\) with independent exponential lengths of mean \(n\), and let \(X_n\) be the length of its nearest-unvisited walk from a fixed vertex or an independent uniform one, stopping after every vertex has been visited. The same assertions hold when \(X_n\) is the conditional expectation of the length over the uniform start given the graph. With absolute constants \(c,C>0\), for all sufficiently large \(n\),
\[
  \operatorname{Var}(X_n)\ \ge\ c\,\frac{n}{\log n}.
  \tag{1}
\]
Writing \(r_n=\sqrt{n/\log n}\), for all \(h>0\),
\[
 \sup_x\Pr\{X_n\in[x,x+h]\}
 \ \le\ \min\left\{1,\ \frac Cn+C\sqrt{h/r_n}\right\}.
 \tag{2}
\]
In particular no interval of width \(o(r_n)\) carries a positive limiting probability.

For a vertex \(v\), write \(I_v=1\) if all its incident lengths are at least 1. Its expectation is \(e^{-(n-1)/n}\). For distinct \(v,w\), the two events share exactly one edge, so \(\mathbb E I_v I_w=e^{-(2n-3)/n}\) and their covariance is \(O(1/n)\). Thus \(\sum I_v\ge n/(2e)\) except with probability \(O(1/n)\). Any such vertex except the last-visited one has a departure step of length at least 1, even if that step uses an already visited intermediate vertex. Consequently
\[
      \Pr\{X_n<c_0 n\}=O(1/n),\qquad \mu_n:=\mathbb E X_n\ge c_1 n .
      \tag{3}
\]
These bounds hold simultaneously over all starting vertices and hence for the starting average. The length has finite moments since it is bounded by \((n-1)\) times the sum of edge lengths. Both choices of \(X_n\) are homogeneous of degree one; scaling every edge by \(e^u\) scales its law by \(e^u\), with no change in the choices of vertices.

## 2. The censored scale experiments determine the true length with high probability

For exponential mean-\(n\) lengths, a Dijkstra exploration from a fixed vertex has independent time increments with rates \(k(n-k)/n\), \(k=1,\ldots,n-1\). Indeed once \(k\) vertices have been reached, residual times on the cut are independent exponentials by memorylessness. Newly activated edges leaving a just-reached vertex into the unreached set were not previously on the cut and are independent and fresh. The minimum cut clock gives the next increment; it leaves the survivor residual clocks independent at the same rates. Thus the flooding time \(F\) from a fixed vertex satisfies
\[
 \log \mathbb E e^{F/4}
 =-\sum_{k=1}^{n-1}\log\left(1-\frac{n}{4k(n-k)}\right)
 \le \frac12\sum_{k=1}^{n-1}\frac{n}{k(n-k)}
 =H_{n-1}.
\]
The inequality uses \(k(n-k)/n\ge1/2\). Union over the \(n\) roots gives \(\Pr\{\mathrm{diam}>t\}\le e n^2 e^{-t/4}\).

Fix \(T=80\log n\). In the experiment at scale \(u\in[0,1]\), with edges of mean \(ne^u\), reveal each edge exactly if its length is \(\le T\), and otherwise reveal only a cemetery symbol. Replace all censored edges by \(+\infty\) and compute all distances in this finite graph. If every true distance is at most \(T\), every geodesic can be recovered from the uncensored edges: a path of length \(\le T\) cannot contain any longer edge. Thus on that event the revealed graph determines the exact walk length from every start, and its starting average. For \(u\in[0,1]\) the failure probability is \(O(n^{-4})\) by the preceding diameter estimate at \(T/e^u\). Take any fixed output if the revealed graph does not determine a finite metric of diameter at most \(T\). No moment estimates on the decoder are used.

For one edge let \(P_0^T,P_u^T\) be the censored laws at scales 0 and \(u\). Write \(Y\) for the true baseline edge and \(p_T=1-e^{-T/n}\). On an uncensored observation \(Y=y\le T\) the log likelihood ratio of scale 0 to scale \(u\) is \(u+(e^{-u}-1)y/n\); on the cemetery symbol it is \((e^{-u}-1)T/n\). Since \(\mathbb E_0 \min(Y,T)/n=p_T\), the exact relative entropy is
\[
 \mathrm{KL}(P_0^T\,\|\,P_u^T)=p_T(u+e^{-u}-1)\ \le\ (T/n)\,u^2/2
 \quad(0\le u\le1).
\]
Tensorization over \(\binom n2\) independent edges, Pinsker's inequality, and the decoder imply the following total variation bound for the *true* statistic:
\[
 d_{\rm TV}\big(\mathcal L(X_n),\mathcal L(e^u X_n)\big)
      \ \le\ C u\sqrt{nT}+O(n^{-4}).
 \tag{4}
\]
For a randomized root the same independent uniform root index is part of both experiments. Homogeneity in (4) is applied to the true statistic, not to the censored decoder.

## 3. Variance and interval probabilities

Take \(u=\eta/\sqrt{nT}\) with a sufficiently small absolute \(\eta>0\), so (4) is at most \(1/2\) for large \(n\). The true scale laws have means \(\mu_n,e^u\mu_n\) and variances \(\sigma_n^2,e^{2u}\sigma_n^2\), where \(\sigma_n^2=\operatorname{Var}(X_n)\). The event of lying below the midpoint of the two means separates them with total error at most
\[
     \frac{(1+e^{2u})\sigma_n^2}{[(e^u-1)\mu_n/2]^2}
\]
by Chebyshev. Since a test cannot separate probability laws by more than their total variation, that error is at least \(1/2\). Use (3) and \(e^u-1\ge u\) to obtain \(\sigma_n^2\ge c n/T\), proving (1).

For (2) it suffices to consider \(0<h\le \sqrt{n/T}\); outside that range enlarge \(C\). By (3), intervals entirely below \(c_0 n\) contribute \(O(1/n)\). Any remaining interval \(I=[x,x+h]\) has \(x\ge c_0 n/2>0\) for large \(n\). Its logarithmic width is at most \(h/x\). For \(b\in(0,1]\), use shifts \(u_j=2jh/x\) with \(0\le u_j\le b\). The intervals \(e^{-u_j}I\) are disjoint, and each has baseline probability at least
\(\Pr(X_n\in I)-C b\sqrt{nT}-O(n^{-4})\), by (4). There are at least \(1\) such shifts and the inverse of their count is at most \(2h/(xb)\). Summing over them gives
\[
 \Pr(X_n\in I)
   \le C\frac h{n b}+C b\sqrt{nT}+O(n^{-4}).
\]
Choose \(b=(h/\sqrt{n/T})^{1/2}/\sqrt{nT}\), which is admissible. This proves (2). No statement on the \(\sqrt n\) scale, the leading variance constant, or existence of a normalized limit is made.