# Exact mean-field \(k\)-factors below pseudo-dimension one

Companion to the [uncapped Aldous–Bandyopadhyay recursions](aldous-bandyopadhyay-matching-tsp-endogeny.md). Proposed proof, independently checked; not externally refereed. This theorem is about exact finite **factors**, not Hamiltonian tours, and convergence in probability, not expectation for an arbitrary heavy raw edge law.

**Theorem.** Let \(q>0\) and \(k\ge2\) be fixed, and let the edges of \(K_n\) have iid nonnegative real costs with common distribution function \(F\) satisfying \(F(x)\sim x^q/q\) as \(x\downarrow0\). Along \(n>k\) for which \(kn\) is even, let \(B_{n,k}\) be the minimum total raw cost of a simple spanning \(k\)-regular subgraph. If \(X\) is the unique real solution of the \(k\)-th smallest-score recursion driven by intensity \(t^{q-1}\,dt\), and \(X'\) is an independent copy, then
\[
 n^{1/q-1}B_{n,k}\ \longrightarrow\
 \beta_{q,k}:=\frac{\mathbb E(X+X')_+^{q+1}}{2(q+1)}
 \quad\text{in probability}.
\tag{1}
\]
The constant is finite and positive. For \(k=1\) the corresponding theorem is known; for an arbitrary leading coefficient \(F(x)\sim c x^q\) the right side rescales by \((cq)^{-1/q}\).

**Exact prior.** [Wästlund, *Replica Symmetry and Combinatorial Optimization*, §2.10 and §3, especially Theorem 3.1 and §3.7](https://arxiv.org/pdf/0908.1920#page=24), treats matching and the TSP/2-factor for \(q\ge1\), and uses an independent colored nearest-neighbor expansion argument for matching. His §3.7 sketches a separate two-color adjustment for 2-factors. [Larsson, Theorem 1](https://arxiv.org/abs/1403.3635) covers matching for \(0<q<1\). [D'Achille–Goldman–Grotto–Mattesini–Trevisan, December 2026, Proposition 2.6 and §4.5](https://hexagonmath.org/pdf/2612.01782v1) give all fixed-dilution values, and the exact independent-edge \(k\)-factor limit for their cost power \(r=1/q<1\). Their vertex-reserve completion in §4.5 uses a bound of order \(\varepsilon^{1-r}\), not small at \(q<1\). For \(0<q<1,k\ge2\), no earlier exact finite-limit theorem was found in these sources or a targeted citation search. The finite contribution here is a general robust arc-sprinkling completion, not a new derivation of the already known fixed-cutoff limit. No claim is made about the cost gap between an exact 2-factor and a Hamiltonian tour.

## 1. Capped limit and its uncapped constant

Use normalized weights \(w_{ij}=n^{1/q}L_{ij}\), where \(L_{ij}\) are the raw costs. Also allow a thinning-rate parameter \(b>0\): replace \(F\) by a law whose near-zero intensity is \(bF\). Write \(C_n(\theta)\) for the minimum over \(\deg_H\le k\) of
\[
 \sum_{ij\in H} w_{ij}+\theta\sum_v(k-\deg_H(v)).
\tag{2}
\]
Weights above \(2\theta\) can be omitted, as deleting one edge costs \(2\theta\) in penalties and saves its weight. The local weak limit of this fixed-threshold independent-edge graph is the cutoff Poisson tree with rate \(b t^{q-1}\). Indeed the edge-presence probability is asymptotic to \(b(2\theta)^q/(qn)\), conditional present labels converge to the power-law restriction, and fixed-radius exploration has tight size and vanishing collision probability. This also verifies the hypotheses needed below when \(F\) has atoms away from zero, or even atoms near zero whose scaled cumulative measure tends to the continuous intensity.

Apply the independent-edge statement of D'Achille et al. Proposition 2.6 with capacity \(k\), exact constraint, parameter \(\lambda=2\theta\). The proof there uses fixed-radius bounded vertex tests (finite-depth messages, mutual edge selection and their cancellation certificate); therefore it applies under this same fixed-cutoff neighborhood convergence. If desired, transform their rate \(q t^{q-1}\) to \(b t^{q-1}\) by multiplying weights and the cutoff by \((q/b)^{1/q}\). Thus \(\mathbb E C_n(\theta)/n\) tends to
\[
 c_b(\theta)=\frac b2\int_0^\infty t^q
          \Pr(X_\theta+X_\theta'>t)\,dt
       +\theta\,\mathbb E(k-P_\theta)_+ .
\tag{3}
\]
Here \(X_\theta,X_\theta'\) are independent capped stationary valuations at rate \(b\), and \(P_\theta\) has Poisson mean \(A_\theta=b\,\mathbb E(\theta+X_\theta)_+^q/q\), the count of reduced scores below the cap. The edge term uses independent recipient-deleted half-trees and the selection test \(t<X_\theta+X_\theta'\); the factor \(1/2\) converts incident cost to cost per vertex. Proposition 2.6 supplies (3) for the expectation. It also holds in probability: exposing independent blocks of weights \(\{w_{ij}:j>i\}\), altering a block can alter the optimum in (2) by at most \(2k\theta\), since deleting all currently selected edges in the block deletes at most \(k\) edges and removes their nonnegative costs. The bounded-difference variance is \(O_{k,\theta}(n)\).

The all-\(q\) uncapped recursion theorem (the separate Aldous–Bandyopadhyay companion) gives \(X_\theta\Rightarrow X_b\) and two-sided uniform stretched-exponential tails. Its median bound implies \(A_\theta\ge c\theta^q\) for large \(\theta\), hence the last term of (3) tends to zero. The first converges by the \((q+1)\)-moment bound and the identity \(\int_0^z t^q dt=z^{q+1}/(q+1)\) for \(z>0\). Scaling edge weights and messages shows \(X_b\stackrel d=b^{-1/q}X\), so
\[
 c_b(\theta)\longrightarrow b^{-1/q}\beta_{q,k}.
\tag{4}
\]
In particular the finite cutoff values are uniformly bounded as \(\theta\) grows. The full exact optimum per vertex is bounded below by the corresponding \(b=1\) diluted optimum for every \(\theta\), giving the desired probabilistic lower limit.

## 2. Deterministic orientation and cheap directed reserve

We first show a uniform completion lemma. Let \(H\) be any simple graph on \(n\) vertices of degrees at most \(k\); give the unordered pairs independent fresh clocks \(E_{uv}\) of exponential rate \(\epsilon>0\). With probability tending to one there is a **single** reserve set \(D\) of directed edges which enables completion of every such \(H\) to a simple \(k\)-factor when \(kn\) is even, by deleting original edges and using at most
\[
 C_k m(1+\log(kn/m)),\qquad m=kn/2-|H|,
\tag{5}
\]
reserve edges (zero if \(m=0\)). It depends only on clock order lists, not on \(H\). For any fixed \(p>0\), \(\sum_{uv\in D}(nE_{uv})^p=O_{\mathbb P,\epsilon,p,k}(n)\).

**Choose admissible directions.** Fix a deterministic tournament, available for all large \(n\), with minimum indegree and outdegree at least \(n/3\) and at least \(|S||T|/4\) arcs from \(S\) to \(T\) whenever \(|S|,|T|\ge\alpha n\), where \(\alpha>0\) is chosen below. To see existence, orient pairs independently by fair coins. The rectangular arc count is a sum of independent bounded unordered-pair contributions (a pair both of whose directions are in the rectangle contributes deterministically one). Its mean is \((|S||T|-|S\cap T|)/2\), and Hoeffding plus a union bound over at most \(4^n\) rectangles gives the claim for fixed \(\alpha\). The degree bound is immediate by binomial concentration. All edges in \(D\) will respect this orientation, so opposite reserve arcs of the same undirected edge are impossible.

In every row (tail) and in every column (head), propose its \(K\) shortest permitted arcs for a fixed sufficiently large \(K=K(k,\alpha)\). Let \(D\) be their union. Distinct row proposal sets are independent; likewise for distinct columns, separately, because each unordered clock belongs to only one tail and one head. A row or column proposal set is a uniform \(K\)-subset of its tournament neighbors. The two entire proposal systems need not be independent.

**Robust expansion.** Put \(B=k+\lceil k/2\rceil\) and \(a=2\lceil k/2\rceil\), and choose a fixed \(0<\alpha<1/(12a)\). With probability tending to one, for every deletion set of maximum in- and out-degree at most \(B\), the remaining \(D\) has both properties: (i) each nonempty set \(S\) of at most \(\alpha n\) rows has at least \(a|S|\) column neighbors, and conversely for sets of columns; (ii) every rectangle \(S,T\) of sets of at least \(\alpha n\) rows and columns has an arc. For (i), a failure at size \(s\) would put at least \(K-B\) row proposals per row of \(S\) in a single set of \(as\) columns. For fixed \(S,T\) its probability is at most
\[
  \left[\binom KB(3as/n)^{K-B}\right]^s .
\]
This uses sampling without replacement and the degree bound \(n/3\). Multiplying by \(\binom ns\binom n{as}\) bounds the contribution at size \(s\) by \([C_{a,K}(s/n)^{K-B-a-1}]^s\); more explicitly the bracket is at most \((e^{a+1}/a^a)\binom KB(3a)^{K-B}(s/n)^{K-B-a-1}\). Its value at \(s/n=\alpha\) can be made \(<1/2\) by large \(K\) since \(3a\alpha<1/4\). Splitting \(s\le\sqrt n\) and \(s>\sqrt n\) then makes the sum \(o(1)\). The column bound is identical. For (ii), at least \(|S|/8\) rows in \(S\) have at least \(|T|/8\) permitted neighbors in \(T\), by the tournament rectangle condition. For none of these to have more than \(B\) proposals inside \(T\) costs at most \([\binom KB(1-\alpha/8)^{K-B}]^{\alpha n/8}\), using row independence. Increase \(K\) to absorb \(4^n\). This proves robustness simultaneously for all deletions.

**Orient the base and augment.** Orient \(H\) so that the two directed degrees at each vertex differ by at most one (pair all odd vertices with dummy edges, orient Euler circuits, then delete the dummies). If \(k\) is even, require both total in- and out-degree \(k/2\). If \(k\) is odd, \(n\) is even; choose half the vertices to have one more outgoing slot than incoming and half to have the reverse. Such a choice can respect the saturated base vertices: they have odd degree and each imbalance sign occurs among at most \(n/2\) odd-degree vertices, since the balanced orientation has as many \(+1\) as \(-1\) imbalances in all. At each unsaturated vertex the in- and out-degrees are at most \((k-1)/2\), so either choice works. Each prescribed row/column capacity is therefore at least 1 and at most \(d=\lceil k/2\rceil\), and the two totals both equal \(kn/2\).

Work on tail and head copies of the same vertex set. View the oriented base as a simple partial bipartite capacity matching. Permanently remove from the green reserve all arcs on original unordered pairs of \(H\), costing at most \(k\) deletions per row/column. At any intermediate matching, also remove from the forward reserve all currently used arcs, costing at most \(d\) more deletions. A residual directed path uses unused reserve arcs forward (rows to columns) and current matching arcs backward (columns to rows). At deficit \(j\), the source rows and target columns of positive deficit each have size at least \(j/d\).

Explore from all deficient rows, alternating forward reserve steps and backward matching steps. If there is no augmenting path yet, every reached column is saturated, with at least one backward matching edge. The number of distinct rows reached by these matching edges is at least the number of these columns divided by \(d\). Therefore robust expansion (i) doubles the reached row set at each two-step round until its size is at least \(\alpha n\). The reverse search from deficient columns works identically; robust rectangle (ii) joins the two searches. Thus a directed residual walk exists of length \(O_k(1+\log(kn/j))\), and deleting loops gives a simple augmenting path no longer. Alternating add/delete preserves all capacities, increases cardinality by one and uses at most this many new reserve arcs. Summing over \(j\le m\) gives (5); repeated proposed arcs can only lower the final number of reserve edges. The final directed graph projects to a simple undirected \(k\)-factor: all original base arcs were oriented once, opposite reserve orientations cannot coexist, and all potential base/reserve duplicates were removed at the outset.

**Weights.** Within one row or column, each proposed clock value is at most the \(K\)-th order statistic of at least \(n/3\) iid rate-\(\epsilon\) exponentials. That statistic is a sum of \(K\) independent exponentials of rates at least \(\epsilon(n/3-K)\), so its \(n\)-multiple has all fixed moments bounded uniformly for large \(n\). Sum over at most \(2nK\) proposals (counting repeats only increases the bound). This proves the claimed \(O_{\mathbb P}(n)\) sum without conditioning on the two correlated order systems. Moreover with probability tending to one every proposed clock is at most any fixed positive constant, by the same exponential estimate.

## 3. Sprinkle and remove the penalty

Represent the raw cost as \(F^{-1}(1-e^{-E})\) with \(E\) a unit-rate exponential, using the monotone generalized inverse. For each unordered pair take independent red clock of rate \(1-\epsilon\) and green clock of rate \(\epsilon\), all independent across pairs, and use their minimum to represent the original cost. Each monochromatic cost array separately has the near-zero intensity multiplier equal to its clock rate. The original cost of any chosen edge is at most its chosen-color cost.

Fix \(\epsilon\in(0,1)\) and \(\theta\); take \(H\) to be a red optimizer of (2), with raw red edges rescaled by \(n^{1/q}\). Its normalized edge cost is at most \(C_n^{\rm red}(\theta)\), and \(2\theta m\le C_n^{\rm red}(\theta)\). Equations (3)–(4) give a uniform deterministic bound on the large-\(\theta\) limits of \(C_n^{\rm red}(\theta)/n\), and for each such fixed \(\theta\) the convergence is in probability. Thus \(m/n\) is bounded in probability by a constant times \(1/\theta\), in the order \(n\to\infty\) then \(\theta\to\infty\).

For small \(E\), the fixed assumption on \(F\) gives \(n^{1/q}F^{-1}(1-e^{-E})\le C(nE)^{1/q}\). Every proposed green edge is in this range with probability tending to one by §2. The sum of squares of the proposed normalized green costs is \(O_{\mathbb P,\epsilon,k,q}(n)\), taking \(p=2/q\) in §2. Therefore the added cost divided by \(n\) is bounded by
\[
 O_{\mathbb P,\epsilon,k,q}(1)
   \sqrt{\frac mn\left(1+\log\frac{kn}{m}\right)}.
\tag{6}
\]
This follows from Cauchy–Schwarz with (5), irrespective of which arcs the augmenting procedure chooses. Deleted original/green edges do not raise the cost. In particular no conditioning on a rare order or completion event is needed for the moment estimate and no upper-tail moment on \(F\) is assumed.

First \(n\to\infty\) at fixed \(\epsilon,\theta\), then \(\theta\to\infty\), give upper limit in probability at most \((1-\epsilon)^{-1/q}\beta_{q,k}\) by (4) and (6). Let \(\epsilon\downarrow0\) to match the lower bound from §1. Since the stationary law has a positive right tail and all moments, \(\beta_{q,k}\in(0,\infty)\). This proves (1).
