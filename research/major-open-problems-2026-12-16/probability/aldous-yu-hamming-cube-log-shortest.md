# The shortest Euler-tour excursion on the Hamming cube: exact logarithmic law

Give each edge of the \(D\)-cube \(\{0,1\}^D\) its two opposite directed arcs. Choose a uniform Euler tour modulo cyclic rotation, and let \(L_D\) be the shortest of the \(D\) excursions from the origin. An excursion includes its initial departure and final return arcs. Let \(B_D\) be the number of length-two excursions.

**Theorem.**
\[
 B_D\ \Rightarrow\ \operatorname{Poi}(1),\qquad
 \frac{\log_2 L_D}{D}\ \Rightarrow\ (1-e^{-1})\delta_0+e^{-1}\delta_1 .
\]
More explicitly, for every \(\epsilon>0\), with probability tending to one there is no excursion of length in \([3,2^{(1-\epsilon)D}]\). Consequently, conditional on no length-two excursion, the shortest is \(2^{D-o_{\mathbb P}(D)}\) on the logarithmic scale.

This determines the logarithmic scale and its two component weights in the Hamming-cube example (b) of [Aldous–Yu, Random Eulerian Circuits, p. 4](https://www.stat.berkeley.edu/~aldous/Papers/aldous_eulerian.pdf#page=4), originally proposed in 1996 and posted in 2003. It does not determine a multiplicative scale within the exponential component, and does not assert the discrete-torus no-mesoscopic conjecture. [Ferudun's 2026 complete-graph result](https://eulersolve.org/papers/amr-096-0015/) concerns the separate example (a) and explicitly excludes the cube.

## 1. Length-two excursions

Write \(o\) for the root. For any set \(S\) of its incident undirected edges, prescribe that each departure across an \(S\)-edge is followed immediately by its reversed arc. These constraints are equivalent to contracting each required two-arc path into one labelled root loop; contraction and expansion give inverse bijections of cyclic tours. The graph loses the undirected \(S\)-edges and otherwise is unchanged (besides the root loops); its distinct neighbors at those edges each have their outdegree decreased by one. The BEST count of cyclic tours as tree count times \(\prod_v(d_v-1)!\), with one fixed arc placed first, therefore gives
\[
 \mathbb P(\text{all edges in }S\text{ return immediately})
 = (D-1)^{-|S|}\,\mathbb P(\mathcal T\cap S=\varnothing)
 \qquad(D\ge2),
\]
where \(\mathcal T\) is a uniform spanning tree of the undirected original cube. The equality also covers disconnected deletions, when both sides are zero. This is an exact independent-\(1/(D-1)\) thinning of the set of root edges not in \(\mathcal T\), since the joint inclusion probabilities determine the law. By vertex transitivity the expected tree degree at the root is \(2(1-2^{-D})\). Thus for \(k\) fixed and \(S\) a uniform \(k\)-subset of its \(D\) edges, \(\mathbb P(\mathcal T\cap S\ne\varnothing)\le2k/D\). The factorial moments of \(B_D\) therefore tend to one for every order \(k\), proving the Poisson limit.

## 2. A stopped radial comparison

Fix \(0<\epsilon<1\), fix one outgoing root arc and rotate the tour to put it first. Use the BEST sampling construction: first expose the uniform spanning tree oriented toward \(o\); at every nonroot vertex make the tree arc last in its exit list and uniformly permute the other \(D-1\) exits, independently over vertices. Complete the root list uniformly subject to its fixed first arc. Walking through the lists produces the uniform cyclic tour with this rotation. Conditional on the tree and the explored prefix, a nonroot vertex's next exit is uniform over its unused non-tree arcs until its scheduled tree exit.

Set
\[
 T=\lfloor 2^{(1-\epsilon)D}\rfloor,\quad
 U=\lfloor\epsilon D/4\rfloor,\quad L=D-1-U,\quad R=\lfloor L/2\rfloor
\]
for \(D\) large. Stop the walk at the earliest of time \(T\), the first return to \(o\), or the first time after making a departure which makes some nonroot vertex's departure count \(U\). Write \(\zeta\) for the stopping time and \(\sigma\) for the departure-count stopping event's time, set to infinity if it does not occur before the other stops. Every step after the fixed root step and before the stop is drawn from at least \(L\) unused non-tree arcs.

For any target vertex \(x\), the current Hamming distance \(k\) to \(x\) has at most \(k\) decreasing neighbors. Each step under the above conditional rule decreases the distance with probability at most \(k/L\). On \(0,\ldots,R\) define the decreasing function
\[
 h(k)=\frac{\displaystyle\sum_{j=k}^{R-1}\binom{L-1}{j}^{-1}}
             {\displaystyle\sum_{j=0}^{R-1}\binom{L-1}{j}^{-1}}
 \quad(0\le k\le R).
\]
It has boundary values \(h(0)=1,\ h(R)=0\), and is harmonic for the nearest-neighbor chain with down probability \(k/L\) and up probability \(1-k/L\) there: the successive slope ratio is \(k/(L-k)\). It is a supermartingale along the actual stopped distance, between levels \(0\) and \(R\), since downward probabilities can only decrease and \(h\) is decreasing. This holds conditional on any observed history and for a target measurable in that history, as long as that target is held fixed thereafter. Optional stopping shows that, starting at distance \(k\in\{1,\ldots,R-1\}\), the probability to hit \(x\) by time \(\zeta\) before first reaching distance \(R\) is at most \(h(k)\).

The elementary estimates are
\[
 h(1)=O(D^{-1}),\qquad h(2)=O(D^{-2}),\qquad
 h(R-1)=O(D\,2^{-L}).
 \tag{1}
\]
For the first two, the binomial reciprocals have successive ratio at most \(1/3\) up to \(j\le L/4\), and from there to \(R-1\) their sum is exponentially small by monotonicity. For the last, \(\binom{L-1}{R-1}\) is a central coefficient or adjacent to a central coefficient, within a factor two of the maximum, which is at least \(2^{L-1}/L\).

After reaching distance \(R\), any subsequent hit of \(x\) has an attempt starting at distance \(R-1\) upon reentry from \(R\). Enumerate these reentry times as stopping times and apply the conditional \(h(R-1)\) bound to each attempt until the next exit, the hit or the stop. There are at most \(T\) attempts. Thus a history at distance \(k=1\) or \(2\) gives the following uniform upper bound on hitting \(x\) by \(\zeta\):
\[
 h(k)+T h(R-1),\qquad T h(R-1)=O(D\,2^{-3\epsilon D/4}).
 \tag{2}
\]
No independence among attempts is used. A possible hit at the same time as the stop is counted in this upper bound.

## 3. Excluding the visit cutoff and assembling the law

If the walk is at a nonroot vertex \(x\) at an observed time before \(\zeta\), its next step (if taken) goes to distance one from \(x\). Hence the conditional probability of another visit to \(x\) by the stop is at most
\[
 q_D=h(1)+T h(R-1)=O(1/D),
\]
by (2), also when that next step is terminal (it cannot itself revisit \(x\)). Iterating at successive visit stopping times gives at most \(q_D^{U-1}\) for \(U-1\) further visits strictly before the stop. If a nonroot vertex makes \(U\) departures before the horizon or the return, it had \(U\) visit times strictly before the step that triggered the departure-count stop. Union-bounding its possible first visit times, with the target chosen as the vertex at that time, proves
\[
 \mathbb P(\sigma\text{ occurs})\le (T+1)q_D^{U-1}
      =o(D^{-1}).
\]
The last limit holds because \(U\) is a fixed positive fraction of \(D\) and \(q_D=O(D^{-1})\). The root cannot trigger this cutoff because the experiment stops at its first return.

If the walk does not return in two steps, its distance from \(o\) at time two is exactly two. It cannot yet have hit the visit cutoff for large \(D\). Applying (2) from there to \(x=o\) and allowing for the failed cutoff event gives
\[
 \mathbb P(3\le\text{first excursion length}\le T)
 \le h(2)+T h(R-1)+(T+1)q_D^{U-1}=O(D^{-2}).
\]
This was proved for any fixed outgoing root arc put first by rotation, with a bound uniform in the designated arc. A union over the \(D\) choices yields probability \(O(D^{-1})\) for any root excursion in the intermediate range.

Finally the \(D\) excursions have total length \(D\,2^D\), so \(L_D\le2^D\) deterministically. On \(B_D>0\) the shortest is exactly two; on \(B_D=0\) it exceeds \(2^{(1-\epsilon)D}\) with conditional probability tending to one, since \(\mathbb P(B_D=0)\to e^{-1}>0\). This proves the logarithmic limit.
