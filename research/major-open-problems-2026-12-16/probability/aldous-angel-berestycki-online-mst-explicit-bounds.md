# Explicit lower and upper bounds for online MST

Companion, 18 December 2026. In both the one-offer uniform random-order and the Poisson models of [Aldous–Angel–Berestycki (2008)](https://www.stat.berkeley.edu/~aldous/Research/OP/Beres2008.pdf#page=2), let \(F_*\) be the optimal limiting expected purchase cost established in the [limit theorem](aldous-angel-berestycki-online-mst-optimal-limit.md). Then
\[
 \boxed{\quad
 2\operatorname{arsinh}(1)^2\ \le F_*
 \ \le\ \left(\mathsf G+\frac{\pi}{4}\log 2\right)^2 ,
 \quad}
 \tag{1}
\]
where \(\mathsf G=\sum_{j\ge0}(-1)^j/(2j+1)^2\) is Catalan's constant. The bounds are approximately \(1.5536388\) and \(2.1326575\). The upper bound is the exact limiting optimum in the Poisson subclass that buys every cross-component offer below a single deterministic time-dependent threshold. It is not asserted to equal \(F_*\).

The original draft Theorem 2 gives \(1.368\ldots\); [Frieze–Pegden, Theorem 1.6 and §7.1](https://www.math.cmu.edu/~af1p/Texfiles/Purchasing.pdf#page=4) state the \(\sim1.38\) lower and obtain a random-order upper \(<2.31\). A closer upper antecedent is [Manuel Fernandez's 2016 CMU SURF abstract, *Online Purchasing of Trees with Uncertainty*](https://www.cmu.edu/math/undergrad/surf2016.html): staged edge partition, thresholds and cleanup give \(2.1385\). The new upper is only slightly smaller; its explanation as the exact time-only threshold optimum is separate. These sources do not compute the globally optimal constant.

## 1. Lower bound from the isolated-vertex trajectory

The lower comparison (7) of the companion limit proof gives \(F_*\ge V(1,L,\kappa)/(1+\kappa/L)\) for all \(L,\kappa>0\), independently of the choice of the upper-comparison repair parameters. For \(M=1\), write \(x\) for the singleton fraction and \(a,b\) for the singleton–singleton and singleton–large thresholds. The drift and rate of cost are
\[
 -x'=x^2a+x(1-x)b,\qquad
 {\cal L}=\frac{x^2}{4}a^2+\frac{x(1-x)}2b^2.
\]
Cauchy–Schwarz gives \({\cal L}\ge(x')^2/[2x(1+x)]\), including when \(x=1\) and \(b\) has zero rate. Bounded controls give \(x>0\) on \([0,1]\). Integrating once more by Cauchy–Schwarz, making the substitution \(y=\sqrt{x}\), shows every feasible trajectory costs at least
\[
 2\big[\operatorname{arsinh}(1)-\operatorname{arsinh}\sqrt{x(1)}\big]^2
       +\kappa x(1).
\]
The minimum of this expression over \(x(1)\in[0,1]\) is independent of \(L\). Let \(L\) tend to infinity and then \(\kappa\) tend to infinity. The minimizing terminal fractions tend to zero, since the objective is bounded above by its value at zero and bounded below by \(\kappa x(1)\). Continuity gives the lower bound in (1).

## 2. Optimal Poisson time-only threshold

For a deterministic threshold \(\theta(t)\ge0\) in the unscaled weights, put \(\lambda(t)=n\int_0^t\theta(s)\,ds\). The greedy purchased forest has the same components as the raw graph of all under-threshold arrivals, by induction through its offers. The latter is \(G(n,1-e^{-\lambda(t)/n})\). Let \(q_n^{\rm P}(\lambda)\) be the probability vertices 1 and 2 are in different components. The Poisson compensator, evaluated just before an arrival, gives mean cost
\[
 \frac{n-1}{4n}\int_0^1 q_n^{\rm P}(\lambda(t))\lambda'(t)^2\,dt .
 \tag{2}
\]
Indeed each of the \(\binom n2\) edges is offered with weight intensity \(dw\,dt\), and \(\int_0^\theta w\,dw=\theta^2/2\). An almost surely spanning time-only policy requires infinite terminal cumulative threshold, since otherwise vertex 1 can remain isolated with positive probability. If the cumulative threshold diverges before time 1, use (2) until that time. Cauchy–Schwarz and integration along the increasing cumulative clock show that the infimum of (2) is
\[
 \frac{n-1}{4n}\left(\int_0^\infty \sqrt{q_n^{\rm P}(\lambda)}\,d\lambda\right)^2 .
 \tag{3}
\]
It is attained by choosing the cumulative time as the normalized integral of \(\sqrt{q_n^{\rm P}}\) up to \(\lambda\). This cumulative clock is finite for every \(t<1\) and tends to infinity at 1. The raw graph becomes connected before that time almost surely, so this is an admissible policy.

Here are the uniform tail and pointwise limit needed in (3) and below. With edge probability \(p=1-e^{-\lambda/n}\) or \(p=\lambda/n\), possibly with the edge \(12\) forcibly removed in the second case, for a fixed vertex and \(1\le k\le n/2\) the probability its component has size \(k\) is at most
\[
 \binom{n-1}{k-1}k^{k-2}(\lambda/n)^{k-1}
          e^{-\lambda k(1-k/n)+\lambda/n}
 \ \le\ e^k \lambda^{k-1}e^{-\lambda k(1-k/n)+\lambda/n}.
 \tag{4}
\]
For \(k=1\) take the tree factor as 1. For \(k\ge2\), union-bound the spanning trees on the component and require no exterior edge; the removed edge loses at most one external absence factor. For the Poisson graph itself no removal factor is necessary. Thus uniformly for \(\lambda\) larger than an absolute constant (and throughout \(\lambda\le n\) in the second model) the probability of a component of size \(\le n/2\) at a fixed vertex is \(O(e^{-\lambda/2})\), by summing a geometric series with ratio \(e\lambda e^{-\lambda/2}\). For \(q_n^{\rm P}\) or the analogous missing-edge \(q_n^{\rm C}\), disconnectedness puts at least one of the two endpoints in such a component. This bounds the square-root tails by \(O(e^{-\lambda/4})\).

The [Erdős–Rényi giant-component theorem, especially Theorems 7–8](https://www.renyi.hu/~p_erdos/1960-10.pdf#page=36) yields at each fixed \(\lambda\) the common limit \(q(\lambda)=1-\rho(\lambda)^2\), where \(\rho=0\) for \(\lambda\le1\) and \(1-\rho=e^{-\lambda\rho}\) for \(\lambda>1\) with \(\rho>0\). The ordinary two-point probability of connection is the probability that two uniformly chosen distinct vertices lie in the same component; the negligible maximum size of nongiant components gives the expression. Passing from fixed edge count to either binomial graph uses concentration of edge count and monotone sandwich; at \(\lambda=1\) sandwich by fixed parameters \(1\pm\delta\) and send \(\delta\downarrow0\). The deletion of \(12\) changes the probability by at most \(p\). By dominated convergence the limiting integral in (3) is
\[
 I=\int_0^\infty \sqrt{1-\rho(\lambda)^2}\,d\lambda
   =-\int_0^1\frac{\log v}{\sqrt{v(2-v)}}\,dv
   =-\int_0^{\pi/2}\log(1-\cos h)\,dh
   =\frac{\pi}{2}\log2+2\mathsf G.
\]
For the second equality integrate by parts on \(\lambda>1\) with \(v=1-\rho\) and \(\lambda=-\log v/(1-v)\); the endpoint \(\lambda=1\) cancels the initial unit contribution. For the last equality use \(1-\cos h=2\sin^2(h/2)\) and \(\int_0^{\pi/4}\log(2\sin u)\,du=-\mathsf G/2\), from the cosine Fourier series of \(\log(2\sin u)\) with Abel factors. The passage to the latter integral is valid by a logarithmic bound at zero and termwise integration followed by absolute convergence of the integrated series. Thus (3) tends to \(I^2/4\). To certify strict numerical improvement over \(2.1385\), use the alternating upper partial sum for \(\mathsf G\) through \(j=12\), \(\pi<22/7\), and \(\log2<0.694\); the resulting rational upper bound is \(<2.1375\).

## 3. Explicit random-order threshold with safe cleanup

The limit theorem already transfers the bound in (1) to the random-order model. There is also a direct attaining threshold-and-cleanup policy. Use the independent uniform reveal times of that proof, with equivalent causal implementation in a uniform random order. Set
\[
 L_n=\tfrac32\log n,\qquad T=1-\tfrac{20\log n}{n},\qquad
 D=1-\tfrac{10\log n}{n}.
\]
Through \(T\), let \(q_n^{\rm C}(\lambda)\) be the probability the endpoints of the removed edge \(12\) are disconnected in \(G(n,\lambda/n)\setminus\{12\}\). Choose \(t\) as the normalized cumulative integral of \(\sqrt{q_n^{\rm C}}\) on \([0,L_n]\), stretched to \([0,T]\), and accept crossing offers with \(w\le\theta(t)=\lambda'(t)/n\). This is well defined and uses true thresholds \(<1\) for large \(n\), since
\[
 q_n^{\rm C}(\lambda)\ge(1-\lambda/n)^{n-2},
 \qquad \sup_{[0,T]}\theta=O(n^{-1/4+o(1)}).
\]
The estimate follows from isolation of an endpoint and the boundedness of the total square-root integral by (4). The raw graph before an offered edge is the missing-edge graph with \(p=\lambda(t)/n\); conditional on that edge's arrival, the other clocks and weights remain independent. Hence the unguarded policy's expected price through \(T\) is exactly
\[
 \frac{n-1}{4nT}\left(\int_0^{L_n}\sqrt{q_n^{\rm C}(\lambda)}\,d\lambda\right)^2
              \longrightarrow I^2/4.
\]

After \(T\) buy every crossing offer. In addition, at all times use the compulsory-bridge rule: if rejection of the current edge disconnects the graph of accepted edges plus later edges, buy it. This rule is observable from the set of already seen edges, preserves the possibility of completion, and never creates a cycle. It makes the forest a genuine spanning tree, including the rare exceptional event. If the graph of clocks after \(D\) is connected, the guard is inactive through \(D\). Its failure probability is \(O(n e^{-10\log n/2})=o(n^{-1})\) by (4) and a union bound over roots. The unguarded raw graph by \(D\) is \(G(n,(L_n+10\log n)/n)\) since an edge qualifies either by its early threshold or by arriving in \((T,D]\). Its nonconnection probability is \(o(n^{-1})\) by the same bound. On either failure the whole paid cost is at most \(n-1\).

On the remaining event, the total extra payment after \(T\) is at most the number of raw components at \(T\) minus one, since all weights are \(\le1\). The latter is bounded by the number of vertices in components of size \(\le n/2\). In (4) at \(\lambda=L_n\), the contribution \(k\le n/4\) is \(O(e^{-3L_n/4})\); for \(k>n/4\) the coarser geometric bound with ratio \(eL_n e^{-L_n/2}\) gives \(O(e^{-L_n n/16})\). Thus the expected number of these vertices is \(O(n^{-1/8})+o(1)\), and the extra expected cost vanishes. This proves the same explicit upper in the random-order model without a conditional-drift argument or any event on which the spanning requirement is waived.
