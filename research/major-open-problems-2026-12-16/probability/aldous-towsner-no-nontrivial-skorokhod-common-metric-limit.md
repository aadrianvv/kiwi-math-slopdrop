# A reversible Aldous–Towsner sequence with no nontrivial common-metric \(J_1\) limit

**Theorem.** There is an explicit sequence of symmetric, uniformly stationary finite weighted networks, normalized by \(\operatorname{tr}P^{(m)}_1=2\) and with traces bounded at each positive time, with the following properties. Its sampled heat-density arrays converge to those of a nontrivial three-state reversible chain. There are common-metric embeddings giving stationary finite-dimensional trajectory convergence to that chain. But for **every** Polish metric space \(S\) and every sequence of time-independent state maps into \(S\), if the embedded stationary laws converge weakly to a non-Dirac probability, the embedded stationary paths are not tight in Skorokhod \(J_1\) on any fixed positive time interval. Thus even allowing arbitrary new embeddings cannot generically promote stationary finite-dimensional convergence to a nontrivial \(J_1\) path limit.

This is a scope companion to the metric realization in [Aldous's 2018 slides, p. 5](https://www.stat.berkeley.edu/~aldous/Research/OP/talk_towsner_2018.pdf#page=5) and [Towsner, EJP 2015](https://arxiv.org/abs/1404.3815). It is not a refutation of Aldous's Polish Feller or vertex-metric question. Rapid excursions causing \(J_1\) failure in a given natural topology are classical; [Landim, SPA 2015, §§1–2](https://arxiv.org/pdf/1310.3646#page=2) builds weaker notions of convergence and discusses passage to the trace process. The point here is an obstruction against *all* common-metric state maps preserving a nontrivial stationary limit, within the normalized reversible finite-network class. Maps depending on past history or time changes removing the intermediate visits are not ruled out.

## 1. The finite networks and their limit

Take three blocks \(B_1,B_2,B_3\) of \(m\) vertices each, and a single hub \(v_m\). Join the hub to every block vertex at symmetric rate one; inside each block refresh uniformly at rate \(m^2\), i.e. every distinct pair of its vertices has edge rate \(m\). There are no other edges. Uniform law is stationary. On the block-constant subspace the eigenvalues of the negative generator are \(0,1,1,3m+1\): the two block contrasts have eigenvalue one, and contrasting the hub with the common block value gives \(3m+1\). On the zero-sum subspace of each block, the eigenvalue is \(m^2+1\). Therefore the trace at unscaled time \(s\) is
\[
 1+2e^{-s}+e^{-(3m+1)s}+3(m-1)e^{-(m^2+1)s}.
\]
It follows from strict monotonicity and positive-time limits that the unique time \(\tau_m\) of trace two tends to \(\log 2\). Use \(s=\tau_m t\) as the time in the normalized chain. For each fixed \(t>0\) the trace is uniformly bounded.

Write \(\mathcal P_s(i,j)\) for the macro transition probabilities between blocks, treating the hub as a fourth state. Inside blocks, starting at \(x\in B_i\), the probability to be at \(y\in B_j\) is exactly
\[
 P_s(x,y)=\frac{\mathcal P_s(i,j)}m
 +{\bf1}_{i=j}e^{-(m^2+1)s}\bigl({\bf1}_{x=y}-1/m\bigr).
\]
The two block contrast modes contribute
\(({\bf1}_{i=j}-1/3)e^{-s}\) to \(\mathcal P_s(i,j)\), and its common component is the block-to-block total mass divided by three, namely
\(m/(3m+1)+e^{-(3m+1)s}/[3(3m+1)]\). Thus at unscaled time \(s=\tau_m t\) the density \((3m+1)P_s(x,y)\) between block labels tends to
\[
 1+2^{-t}(3{\bf1}_{i=j}-1).
\]
The convergence is uniform over these labels, including equal labels, and any fixed number of stationary iid samples all avoid \(v_m\) with probability tending to one. The limiting density array is exactly the advertised three-state chain with uniform stationary law. One can embed each block in a shrinking distinct neighborhood of its own fixed anchor, and the hub at any fixed different point, in a common compact metric space. For stationary finite-dimensional distributions the hub is absent at any fixed list of times with probability tending to one, and the macro transition probabilities at positive time gaps converge as above. This proves the claimed finite-dimensional convergence.

## 2. Arbitrary embeddings still have macroscopic fast oscillations

For a path \(z\) in \(D([0,T],S)\), put
\[
 \omega''(z,\delta)=
 \sup_{\substack{0\le t_1\le t\le t_2\le T\\t_2-t_1<\delta}}
       \min\{d(z(t_1),z(t)),\,d(z(t),z(t_2))\}.
\]
For \(J_1\)-tight laws this oscillation must tend to zero in probability as \(\delta\downarrow0\), uniformly in the sequence. Indeed every fixed càdlàg path has this property by its left limits and right continuity. Likewise if \(z_n\to z\) in \(J_1\) and \(\delta_n\downarrow0\), pull a witnessing triple back by the near-identity time changes: its width is \(\delta_n+o(1)\), and the distances differ from those of \(z\) by \(o(1)\). Compactness therefore gives uniform vanishing on each compact path set, and tightness gives the assertion. The supremum can equivalently be tested on a dense countable set of times with the terminal endpoint added, by right continuity.

Suppose the pushed-forward stationary laws tend to \(\mu\), non-Dirac. The three pushed-forward uniform block laws are tight since each is bounded by \((3m+1)/m\) times the stationary law. Along a subsequence they converge weakly to laws \(\nu_1,\nu_2,\nu_3\); necessarily \(\mu=(\nu_1+\nu_2+\nu_3)/3\). We show violation of the oscillation criterion along this subsequence, or a further one. All elapsed times below are in the normalized chain.

* If some \(\nu_i\) is non-Dirac, choose two separated open balls with strictly positive \(\nu_i\)-mass. At an interior fixed time \(t_0\in(0,T)\), stationarity gives a probability bounded away from zero of being in \(B_i\) at a label in the first ball. Inside this block the rate \(m^2\tau_m\) refreshes draw independent uniform labels, and the rate \(\tau_m\) departure to the hub is independent of these refreshes. The first two refreshes occur within \(\delta\) and before departure with probability tending to one for any fixed \(0<\delta<T-t_0\). With a probability bounded away from zero, their labels lie in the second and then the first ball, by the portmanteau lower bounds. The path at \(t_0\) and those two refresh times then exhibits an oscillation bounded below by the distance between the balls.

* Otherwise all \(\nu_i\) are Dirac, and at least two of their atoms are distinct since \(\mu\) is non-Dirac. The image of \(v_m\) cannot be close to both distinct atoms; passing to a further subsequence, it stays a fixed positive distance from the atom for one fixed block \(B_i\). Start at deterministic time \(t_0=T/4\) in \(B_i\), an event of asymptotic probability \(1/3\), and require departure to \(v_m\) during the next \(T/4\), of probability bounded away from zero. The last label before departure is uniform in \(B_i\), independently of the departure time, since its rate is constant over the block and the independent refreshes preserve uniform law. The hub holds for an exponential time of rate \(3m\tau_m\); it next returns to \(B_i\) with probability \(1/3\), choosing a new independent uniform label there. With probability tending to one both block labels are near their limiting atom, and the holding time is less than \(\delta/2\) for each fixed \(\delta>0\). Just before departure, at the hub, and at the return, choose a triple of times of width \(<\delta\) (the actual last label persists on a nonzero interval before departure). The middle point is separated from both others by a fixed positive distance, with probability bounded away from zero uniformly in the limiting \(\delta\) test.

This proves the assertion. In particular any \(J_1\) subsequential process limit in a common Polish space must have Dirac stationary marginal: if path laws converge, evaluation at zero gives weak convergence of the stationary marginals, and non-Dirac is excluded. Its finite-time marginals at continuity times of the process are then the same Dirac, by stationarity of every approximant and the mapping theorem, and the endpoint evaluation at \(T\) is itself \(J_1\)-continuous, so right continuity and the endpoint marginal make the limit path constant almost surely.

The pathology concerns the unreduced path. Deleting the time spent at \(v_m\) and recording the block of the trace removes it exactly: the trace macro waits at rate \(\tau_m\) for a hub excursion attempt, then chooses a block uniformly, so its off-diagonal rates are \(\tau_m/3\). Such a path-level trace construction, unlike a time-independent state embedding, is consistent with the classical cure.
