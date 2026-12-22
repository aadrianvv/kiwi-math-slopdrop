# The longest incomparable span in a random graph order

In the classical [Barak–Erdős model (1984)](https://www.renyi.hu/~p_erdos/1984-14.pdf), orient each independently present edge \(i<j\) in the increasing direction and take reachability as the partial order. Put \(q=1-p\). For any pair write \(i\parallel j\) when they are incomparable. We give an exact two-point tail identity and a Poisson extreme law for the longest label span \(j-i\) of an incomparable pair. This is separate from width and dimension, and is a companion to the [1995 sparse-width limit](../s0929-bollobas-brightwell-random-graph-order-width-limit/PROOF.md) rather than a second answer to that question. The classic width proof already uses some longer-gap restrictions; [Bollobás–Brightwell (1997)](https://doi.org/10.1137/S0895480194281215) treats posts and Gaussian laws for aggregate statistics. Searches under random graph orders, Barak–Erdős reachability, and incomparability spans did not locate the extreme law below.

**Theorem 1 (fixed and subpolynomial density).** Suppose \(0<p=p_n\le p_0<1\) and \(\log(1/p)=o(\log n)\). Let \(\beta=-\log q\) and
\[
 b_n=\frac{\log n+\log\log n-\log(p\beta)}{\beta}.
\]
For integers \(m=m_n\) with \(\beta(m-b_n)=O(1)\), let \(Z_m\) count incomparable pairs in \([n]\) of span at least \(m\). Then
\[
 d_{\mathrm{TV}}\left(\mathcal L(Z_m),\operatorname{Poi}\!\left(\frac{nmq^m}{p}\right)\right)\longrightarrow0.       \tag{1}
\]
In particular for \(L_n=\max\{j-i:i\parallel j\}\) (zero if there is none),
\[
 \mathbb P(L_n<m)=\exp\!\left(-\frac{nmq^m}{p}\right)+o(1).
\]
For fixed \(p\) this is a lattice extreme-value law, not convergence to a continuous Gumbel without a lattice convention: on a subsequence with \(m-b_n\to x\) the displayed probability tends to \(\exp(-q^x)\). When \(p_n\downarrow0\) in the stated regime, \(\beta(L_n-b_n)\) tends to the standard Gumbel.

**Theorem 2 (all sparse densities with \(np/\log n\to\infty\)).** Suppose \(p=p_n\to0\) and \(np/\log n\to\infty\). Put \(A=\log(1/p)\), \(B=\log(np)\), and let \(m\) be an integer with \(\beta m-\log n+\log(p\beta)-\log B=O(1)\). Then
\[
 d_{\mathrm{TV}}\left(\mathcal L(Z_m),
      \operatorname{Poi}\!\left(\frac{nq^m B}{p\beta}\right)\right)\longrightarrow0.       \tag{1a}
\]
Thus \(\beta L_n-\log n+\log(p\beta)-\log B\) tends to the standard Gumbel. The full first moment, nevertheless, is asymptotic to \(nq^m(\log n+A)/(p\beta)\). In particular for \(p=n^{-\tau+o(1)}\), \(0<\tau<1\), it exceeds the effective Poisson mean by the asymptotic factor \((1+\tau)/(1-\tau)\): exceptionally long endpoint gaps can affect first moments without affecting the limiting law. The means in (1) and (1a) agree asymptotically on their shared \(p\to0\) range.

## 1. Exact two-endpoint slack decomposition

For a fixed pair \(i<j\) at distance \(h\), let \(a\) be the distance to the first outgoing neighbor of \(i\) strictly inside the interval and \(b\) the distance from \(j\) back to its last incoming neighbor inside, when both exist. Set \(s=h-a-b\). To be incomparable, the direct edge \(i\to j\) must be absent. Specifying \(a,b\) and this absence has probability \(p^2q^{a+b-1}\), since their two edge scans are otherwise disjoint. After that conditioning, any possible remaining path must have first and last internal vertices in the overlap of the two scans' allowed regions, an interval from \(i+a\) to \(j-b\). If \(s<0\) no such path exists; if \(s=0\) the two forced incident edges already give a path.

For \(s\ge1\), begin with the two reached vertices \(i,i+a\), and scan the \(s-1\) vertices before \(j-b\) in the overlap interval. The number \(R\) of reached vertices starts at \(2\) and increases by one at each trial with probability \(1-q^R\): those are all the independent incoming edges from reached earlier vertices. Given the count \(R_{s-1}\) at the end of those trials, incomparability requires that none of them reach \(j-b\), because \(j-b\to j\) is forced, and that no currently reached vertex other than \(i\) have a direct edge to \(j\). The two tests use previously unrevealed independent edges and have joint probability \(q^{2R_{s-1}-1}\). Thus if
\[
 f_s=1\ (s<0),\qquad f_0=0,\qquad f_s=\mathbb E[q^{2R_{s-1}-1}]\ (s\ge1),\qquad
 \pi_p(s)=p^2q^{-s-1}f_s,                                     \tag{2}
\]
then the exact joint probability of incomparability and any such \(a,b\) is \(q^h\pi_p(h-a-b)\).

The weights \(\pi_p\) form a probability law. Its negative part has mass \(p\) and, conditional there, \(-s\) is geometric of parameter \(p\) on the positive integers. On its positive part, include as a mark the value \(r=R_{s-1}\ge2\). The waiting times to pass levels \(k=2,\ldots,r-1\) in the birth chain are independent positive geometrics of parameters \(1-q^k\). If \(T_r\) is the time to reach \(r\), then summing the discounted occupancy in level \(r\) gives
\[
 \sum_{n\ge0}q^{-n}\mathbb P(R_n=r)
 =\frac{\mathbb E q^{-T_r}}{1-q^{r-1}}
 =\frac{q^{-(r-2)}}p.
\]
Indeed the geometric transforms telescope:
\(\mathbb E q^{-T_r}=q^{-(r-2)}\prod_{k=2}^{r-1}(1-q^k)/(1-q^{k-1})
 =q^{-(r-2)}(1-q^{r-1})/p\).
The positive mass at level \(r\) in (2) is therefore \(p q^{r-1}\), summing to \(q\). Under this occupancy tilt, the waiting time for each passed level \(k\) becomes geometric with parameter \(1-q^{k-1}\), and time in the occupied level has geometric failure-count law with parameter \(1-q^{r-1}\). Hence conditional on this level the positive \(s\) has the distribution of a sum of independent positive geometrics of parameters \(1-q^k,\ k=1,\ldots,r-1\).

Write \(S_p\) for the resulting slack variable. Its mean absolute value is
\[
 \mathbb E|S_p|=1+\sum_{k\ge1}\frac{q^k}{1-q^k}
 =O\!\left(\frac{1+\log(1/p)}p\right).                         \tag{3}
\]
Here the negative part contributes one and the probability of positive levels \(r\ge k+1\) is \(q^k\). For the bound split the series at \(1/p\), use \(1-q^k\ge cpk\) below and exponential decay above. Finally, if either scan has no inside neighbor and the direct edge is absent, the pair is certainly incomparable; this union has probability \(2q^h-q^{2h-1}\), by the common absent edge \(i\to j\). In the remaining cases the number of ordered positive scan gaps at slack \(s\), both \(<h\), is \((h-1-|s|)_+\). Consequently
\[
 \boxed{\quad q^{-h}\mathbb P(i\parallel i+h)
 =2-q^{h-1}+\mathbb E(h-1-|S_p|)_+.\quad}                    \tag{4}
\]
For fixed \(p\), the slack has an exponential moment (the level is geometric and each waiting time is stochastically bounded by a geometric of parameter \(p\)). Thus (4) also gives the second-order fixed-\(p\) pair tail \(q^h(h-\sum_{k\ge1}q^k/(1-q^k)+O(e^{-c_p h}))\).

## 2. Poisson exceedances

Under the theorem's hypotheses, \(\beta m\sim\log n\), \(m=n^{o(1)}\), \(mp\asymp\log n\), and \(\lambda_n:=nmq^m/p\) is bounded above and bounded away from zero. By (3), \(\mathbb E|S_p|=o(m)\). The mean total count, from (4) uniformly for \(h\ge m\), is
\[
 \sum_{h=m}^{n-1}(n-h)q^h(h+O(1+\mathbb E|S_p|))=(1+o(1))\lambda_n:
\]
the geometric span sum is \(q^m(m/p+q/p^2)\), and \(m/n\to0\) makes the \((n-h)\) correction negligible. All estimates refer only to edges within the pair's interval, since an increasing path between its endpoints cannot go outside.

Fix any small \(\delta>0\). Retain only spans \(h\in[m,m+J]\), both scans defined, \(a,b\ge\delta h\), and \(|s|\le K\), where \(J=\lceil(\log\log n)/\beta\rceil\) and \(K=\lceil\sqrt{m(1+\mathbb E|S_p|)}\rceil\) are \(o(m)\). The mean count discarded beyond \(m+J\) is \(o(1)\) (geometric tail); that of undefined scans is at most \(2nq^m/p=o(1)\). By (2), for each \(s\) there are at most \(2\delta h+2\) valid \(a\)'s with \(a<\delta h\) or \(b<\delta h\), so their discarded mean is \(O(\delta)\). The large-slack mean is \(O(\mathbb P(|S_p|>K))=o(1)\) by (3). Constants here stay bounded when \(\delta\downarrow0\).

For each fixed endpoint pair use **one** Bernoulli indicator for retention (its exact \(a,b,s\), if any, are unique; no double counting of a pair). Such indicators are independent outside the dependency neighborhoods of intersecting vertex intervals. There are \(O(nm)\) indices and \(O(m^2)\) neighbors per index, using \(J=o(m)\). Each marginal is at most \(O(mq^m)=n^{-1+o(1)}\) by (4).
* For two different pairs with distinct first endpoints and distinct last endpoints, the required absent outgoing rows and incoming columns of their two continued scans have total cardinality at least \(2m-2K-6\). Each within-pair row/column intersection is absent from the scans, and there are at most two across-pair row/column overlaps (one edge per row/column intersection). This includes the case where a first endpoint is another pair's last endpoint: it does not identify two outgoing rows or two incoming columns. Summing over at most \(O(m^4)\) possibilities for the two sets of scan lengths, the joint probability is \(O(m^4 q^{2m-2K-6})=n^{-2+o(1)}\).
* If the first endpoint is shared, the first gap \(a\) must be the same in both scans, since it is the actual first outgoing neighbor in each, and is strictly inside each retained interval. If the last endpoint is shared the same holds for \(b\). The scan absent sets from one pair have at least \(m-K-2\) edges and the extra end supplies at least \(\delta m-O(1)\) further missing edges; it has a new column or row, and intersections with the other-direction scans cost at most a constant. Hence the joint probability is at most \(O(m^4 q^{(1+\delta)m-K-O(1)})=n^{-1-\delta+o(1)}\). Both endpoints cannot be shared for two different pair indices.

These bounds give \(b_1,b_2=o(1)\) in the dependency-neighborhood [Arratia–Goldstein–Gordon Poisson theorem](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf), with \(b_3=0\). Thus the retained count has vanishing total-variation distance to Poisson with its mean. Markov's inequality controls removal of the discarded counts by \(O(\delta)+o(1)\); two Poisson laws with means differing by this amount are within the same bound in total variation by adding an independent Poisson variable. Send \(n\to\infty\) and then \(\delta\downarrow0\) to prove (1).

## 3. Fixed-\(p\) extreme marks

For fixed \(p\) and a subsequence \(\lambda_n\to\lambda\in(0,\infty)\), mark an extreme pair by
\[
 \left(\frac{i}{n},\ h-m,\ \frac{a}{h},\ s\right).
\]
Pairs without both scans may be ignored (vanishing expected number). The marked process converges to a finite Poisson point process with intensity
\[
 \lambda\,du\ \otimes\ \left(pq^k\right)_{k\ge0}\
        \otimes\ dv\ \otimes\ \pi_p ,
\]
where \(u,v\) range over \([0,1]\). For fixed finite span-excess and slack sets and a mark rectangle in \(u,v\), (2) counts the expected mass: for span \(m+k\) there are asymptotically \(n|I_u|\) starts and \(m|I_v|\) possible first gaps at each fixed \(s\), each with probability \(q^{m+k}\pi_p(s)\). The marked point-process form of the same dependency-neighborhood theorem applies to any fixed finite collection of disjoint bins, using a distinct type of indicator for each bin. Indicators at the same endpoint pair in different bins have zero joint occurrence; all other estimates are unchanged. The bounds for discarded excesses, slacks and boundary \(v\)'s then give the claimed limit. Thus the split between the two long endpoint droughts is asymptotically uniform, while its microscopic slack has the explicit law (2).


## 4. In the sparse regime the available split interval has length \(\log(np)/\beta\)

Let \(p\to0,\ np/\log n\to\infty\), and use the notation \(A,B,m\) of Theorem 2. Thus \(\beta\sim p,\ B\to\infty,\ m=O(\log n/p)=o(n)\), and \(\Lambda=nq^m B/(p\beta)\) is bounded and bounded away from zero.

First the slack in (2) satisfies the uniform bound
\[
                    \mathbb E|\beta S_p-A|=O(1).             \tag{5}
\]
On the positive part, conditional on being positive, the number \(k=r-1\) of geometric summands is geometric of parameter \(p\), and \(\mathbb E|\log(pk)|=O(1)\): the positive part is bounded by the mean of \(pk\), and \(\mathbb P(pk<e^{-y})\le e^{-y}\) for \(y\ge0\). The conditional mean of \(\beta S_p\) lies between the harmonic sum \(H_k\) and \(H_k+\beta k\), by \(1/u\le1/(1-e^{-u})\le1+1/u\). Its conditional variance is uniformly bounded because for \(u=\beta j\) one has \(e^{-u}/(1-e^{-u})^2=1/(4\sinh^2(u/2))\le u^{-2}\). These observations prove (5) on the positive part. On the negative part, of probability \(p\), the absolute conditional contribution is at most \(A+\beta/p\).

Choose \(\omega=\sqrt{\log B}\) and \(u_*=\lfloor(\log n+\omega)/\beta\rfloor<m\) eventually. With probability \(1-o(1)\), every vertex with at least \(u_*\) labels ahead has an outgoing neighbor in its next \(u_*\) labels, and likewise backward for incoming neighbors: the failure probability is at most \(2n q^{u_*}=o(1)\). Thus every extreme pair has both scans defined and both gaps at most \(u_*\), outside a vanishing-probability event. For cap-eligible pairs at span \(h\ge m\) and slack \(s\), the number of possible gap pairs is at most \((2u_*-h+s+1)_+\). Multiplying by \(\beta\) and using \(\beta m=\log n+2A+\log B+O(1)\), this is bounded by
\[
                         B+2\omega+|\beta s-A|+O(1).         \tag{6}
\]
It follows from (2), (5), and the geometric sum over \(h\ge m\) that the expected cap-eligible count discarded by \(|\beta s-A|>C\) is \(O(1/C)+o(1)\), and that discarded by \(h>m+J/\beta\) is \(O(e^{-J})+o(1)\).

Fix \(0<\delta<1/4\) and \(C,J>0\). In the remaining bands additionally require
\[
             A+\delta B\ \le\ \beta a,\beta b\
                  \le\ \log n-\delta B.                     \tag{7}
\]
For \(h\in[m,m+J/\beta]\) and \(|\beta s-A|\le C\), the sum \(\beta(a+b)=A+\log n+\log B+O(C+J+1)\) differs from the sum of the two bounds in (7) by \(o(B)\). Hence the number of valid integer \(a\)'s is \((1-2\delta+o(1))B/\beta\), uniformly in these bands. The interval (7) is inside the cap, and (6) shows that the discarded cap-eligible mean from this last trim is \(O(\delta)+o(1)\). By (2) the retained mean differs from \(\Lambda\) by at most \(O(1/C+e^{-J}+\delta)+o(1)\): sum the geometric span weights up to the cap, the slack weights in the bounded band, and the just computed split length. Later take \(C,J\to\infty\) and \(\delta\downarrow0\).

**Poisson dependence check with scarce successes.** Use one retained indicator per endpoint pair. There are \(O(n/p)\) indices and \(O(m/p)\) neighbors per index, using independence outside intersecting intervals. For any one index the sum of probabilities of the required scan constraints over its possible gaps, ignoring the bridge failure test, is \(O(Bq^m/p)=O(p/n)\). Indeed there are \(O(B/p^2)\) gap pairs in the bands (7) and \(|\beta s-A|\le C\); each requires two successful edges and at least \(h-s-2\) missing edges, so costs \(O(p^2 q^m/p)\).

If both first endpoints and both last endpoints are distinct, the two absent scan sets share at most two edges, one per cross row-column intersection. The total joint missing-edge factor is at most \(O(q^{2m}/p^2)\). If all four required successful edges are distinct, multiply by \(p^4\) and sum over at most \(O(B^2/p^4)\) possibilities, giving \(O(B^2q^{2m}/p^2)=O((p/n)^2)\). If one outgoing success coincides with the other pair's incoming success, that coincidence pins both corresponding gap lengths to the distance between those two named endpoints. There are only \(O(p^{-2})\) choices for the two remaining gaps by the slack bands, and three required successful edges, giving \(O(q^{2m}/p)\), no larger than the preceding bound. If both such coincidences hold all gaps are pinned; the bound is \(O(q^{2m})\). None of these counts uses incompatible configurations having an edge required both present and absent. Two outgoing successes cannot coincide when the first endpoints differ, nor two incoming successes when the last endpoints differ, so these exhaust the cases.

If only the first endpoint is shared, both actual outgoing scans agree and their common successful edge cannot serve as either incoming success (its head lies strictly before both last endpoints). With the first pair's two scan gaps fixed, the second incoming scan has \(O(1/p)\) choices by its slack constraint. Each requires one extra success and at least \(b'-O(1)\) extra absent edges, where \(b'\) is its last gap. Indeed its incoming column is new, and any intersection with an already used outgoing row costs at most one edge. By (7), \(q^{b'}\le p e^{-\delta B}\). The extra summed factor is therefore \(O(p e^{-\delta B})\). Joint probability is \(O((p/n)\,p e^{-\delta B})\) by the one-pair scan bound. Sharing only the last endpoint is the reversal of this argument. Both endpoints being shared is the same index, not a second event.

The \(b_1\) bound and the distinct-endpoint contribution to \(b_2\) are now \(O(m/n)=o(1)\). There are \(O(n/p^2)\) ordered shared-endpoint neighbor pairs, so their contribution to \(b_2\) is \(O(e^{-\delta B})=o(1)\). This proves the total-variation Poisson approximation for retained counts. Use cap failure \(o(1)\), the discarded-count first moments and then \(C,J\to\infty,\ \delta\downarrow0\) to prove (1a).

Finally \(\mathbb E|\beta|S_p|-A|=O(1)\) follows from (5). By (4), uniformly for \(h\ge m\) the pair probability is \(q^h[h-A/\beta+O(1/\beta)]\), since \(h-A/\beta>0\) there. Sum the geometric tail, with \(m/n\to0\) and \(np/\log n\to\infty\), to obtain the first-moment assertion. The change from \(\log n+A\) to \(B=\log n-A\) in the Poisson mean is precisely the effect of the high-probability endpoint caps.