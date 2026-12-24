# The logarithmic shortest-excursion law for uniform Euler circuits of the cube

Research note, 18 December 2026. All directed arcs below are labeled; a uniform Euler circuit means a uniformly chosen cyclic sequence of all arcs, with no reversal identification. A fixed outgoing arc can be used to write each circuit as a uniquely rooted word, without changing its law.

**Theorem.** Replace each edge of the \(d\)-cube by its two directed arcs and choose a uniform Euler circuit. At a specified vertex \(o\), let \(N_2\) count its excursions of length two and \(L_{\min}\) be the shortest of all \(d\) excursions. As \(d\to\infty\),
\[
 N_2\ \Rightarrow\ \operatorname{Poisson}(1),
 \qquad
 \Pr\{\text{some excursion has length }3,\ldots,T_d\}=O(1/d),
 \quad T_d=\left\lfloor 2^{d-2\lceil 2d/\log d\rceil}\right\rfloor .
\]
In particular,
\[
 \frac{\log_2 L_{\min}}{d}\ \Rightarrow\ (1-e^{-1})\delta_0+e^{-1}\delta_1 .
\]
The first atom means an actual two-step excursion, not merely subexponential length. Conditional on no such excursion, the minimum lies between \(2^{d-O(d/\log d)}\) and \(2^d\) with probability tending to one. No limiting law on the finer length scale is asserted.

Aldous and Yu, [*Random Eulerian circuits*, original problem proposed in 1996/2003, printed in 2014](https://www.stat.berkeley.edu/~aldous/Papers/aldous_eulerian.pdf#page=4), singled out the shortest excursion in the cube in example (b). Their deterministic mean length \(2^d\) follows from the arc count. Their separate Conjecture 0.1 concerns a fixed-dimensional lattice torus and is not settled here. The original paper gives the standard BEST sampling method. Ferudun's [September 2026 manuscript](https://eulersolve.org/papers/amr-096-0015/) gives sharp complete-graph excursion counts and explicitly excludes the cube and torus; its first-excursion approach is a useful different benchmark. Exact title/author searches, and searches of the two mathematical repositories, located no prior cube logarithmic law or general joint thinning identity.

## 1. The entire vector of two-step excursions

More generally, let \(G\) be any finite connected simple graph such that all neighbors of \(o\) have degree at least two. On its bidirected version, let \(I_v\) indicate that the arc \(o\to v\) has immediate successor \(v\to o\). If \(\mathcal T\) is a uniform spanning tree of \(G\), then the vector of these indicators has the law of
\[
 I_v'=\mathbf 1_{\{ov\notin\mathcal T\}}\,B_v,\qquad
 B_v\ \text{independent Bernoulli}\big((\deg_G(v)-1)^{-1}\big),
\]
with the \(B_v\) also independent of \(\mathcal T\). This is an identity in law, not a claim that the BEST last-exit tree couples to the indicators in this fashion.

Indeed impose the immediate-successor event for all \(v\) in any subset \(A\) of the neighbors. Those pairs of arcs are disjoint. Contract each segment \(o\to v\to o\) to one specially labeled loop at \(o\), losing no information about the cyclic sequence. The new balanced directed graph is the bidirected \(G-\{ov:v\in A\}\), plus those loops. Every vertex still has positive outdegree, and the outdegree has fallen by one precisely at the \(v\in A\). In the BEST formula the product of \((\text{outdegree}-1)!\) therefore changes by \(\prod_{v\in A}(\deg_G(v)-1)^{-1}\). Loops do not change the number of arborescences directed to \(o\); that number is exactly the count of spanning trees of \(G-\{ov:v\in A\}\). If the latter graph disconnects, both the number of allowed circuits and the tree count are zero. Dividing by the original BEST count gives precisely the joint inclusion probabilities of the proposed thinning. Inclusion-exclusion gives the vector law.

For the \(d\)-cube, conditionally on \(\mathcal T\) in this representation, \(N_2\) is \(\operatorname{Bin}(d-\deg_{\mathcal T}(o),1/(d-1))\). By transitivity,
\(\mathbb E\deg_{\mathcal T}(o)=2(1-2^{-d})\). Thus the conditional mean tends to one in \(L^1\); the usual binomial-to-Poisson total variation bound \((d-\deg_{\mathcal T}(o))/(d-1)^2\) is \(O(1/d)\). Hence even the total variation distance from \(\operatorname{Poisson}(1)\) is \(O(1/d)\).

## 2. Conditional upper bound on an unexplored arc

Fix an outgoing arc at \(o\), write the random circuit starting with it, and reveal arc after arc up to the first return to \(o\). Let the revealed path currently end at \(x\ne o\), let \(R\) be the graph of unused arcs, and let \(r_v\) denote its outdegrees. While all \(r_v\ge1\), \(R\) has one excess outgoing arc at \(x\), one excess incoming arc at \(o\), and is balanced elsewhere.

For a legal revealed prefix, the number of completions, viewed as directed residual Euler trails from \(x\) to \(o\), is
\[
 t_o(R)\,r_o!\prod_{v\ne o}(r_v-1)! ,
\]
where \(t_o(R)\) counts spanning arborescences directed to \(o\). This open-trail BEST form follows by making the final departure at each \(v\ne o\) its last-exit tree arc, permuting every other outgoing arc freely, and ordering all root arcs freely. To see that the construction consumes all arcs, balance forces it to halt at \(o\), and any residual outgoing arc at a nonroot vertex implies its last-exit arc is still unused. Following that tree path forces an unused outgoing arc at \(o\), a contradiction. The same counting formula holds for residual closed trails from \(o\) when the root is first reached, with the start at \(o\) but no initial arc fixed for this residual word.

If \(r_x\ge2\) and we prescribe a particular next unused arc \(e\) out of \(x\), the corresponding count uses \(R-e\) and has factorial ratio \(1/(r_x-1)\). It uses the same vertex set, even if \(e\) ends at \(o\). Since \(t_o(R-e)\le t_o(R)\), the conditional probability of this next arc, given the whole past prefix, is at most
\[
 \frac{1}{r_x-1}.                                                     \tag{1}
\]
An already used arc has probability zero. No independence of residual arcs, and no estimate on typical spanning trees, is used. This inequality is applied only while all outdegrees are safely positive.

## 3. Adaptive Hamming-distance barrier

Take \(K=\lceil2d/\log d\rceil\), \(D=d-K\), \(m=\lfloor D/2\rfloor\), and \(T=T_d\). Stop the exploration at its first return to \(o\), at the first departure which brings any vertex's used-departure count to \(K\), or at step \(T\), whichever happens first. For sufficiently large \(d\), before the stop \(r_x-1\ge d-K=D\). Each possible coordinate flip has conditional probability at most \(1/D\) by (1), and each step flips exactly one coordinate.

Fix any vertex \(w\), also allowed to be selected measurably from the past before a comparison starts. At Hamming distance \(i\) from \(w\), the probability of decreasing distance on the next exposed step is at most \(i/D\). On \(\{0,\ldots,m\}\) set
\[
 a_i=\prod_{j=1}^i\frac{j}{D-j}=\binom{D-1}{i}^{-1},\quad
 h(r)=\frac{\sum_{i=r}^{m-1}a_i}{\sum_{i=0}^{m-1}a_i},
 \quad a_0=1 .
\]
The decreasing \(h\) has boundary values \(1,0\), and satisfies
\(h(i)=\tfrac{i}{D}h(i-1)+(1-\tfrac{i}{D})h(i+1)\).
For the actual filtration, the at-most downward probability makes \(h\) a supermartingale up to hitting \(0\) or \(m\) or stopping the exploration. In particular, from a (possibly random) start at \(r<m\), the chance to hit \(w\) before distance \(m\) and no later than the stop is bounded by \(h(r)\). The assertion includes hits on the step that stops the exploration; optional stopping is applied to the score at that step.

Starting at distance one or two, later attempts after the first hit of \(m\) must enter \(m-1\) from \(m\) and hit \(0\) before returning to \(m\). Their conditional chance is at most \(h(m-1)\) per attempt, and there are at most \(T\) attempts. Thus the total return probability is at most \(h(r)+Th(m-1)\). For large \(D\),
\[
 h(1)=O(D^{-1}),\quad h(2)=O(D^{-2}),\quad
 h(m-1)=O(D\,2^{-D}).
\]
The first two bounds follow by summing the ratios \(a_{i+1}/a_i=(i+1)/(D-i-1)\) up to \(D/4\), where eventually they are less than \(1/2\), and bounding the remaining \(O(D)\) monotone terms by the exponentially small term at that index. The last bound follows because \(m-1\) is exactly or within one of a middle index of \(\binom{D-1}{i}\), and the maximum coefficient is at least \(2^{D-1}/D\). In our window, \(TD2^{-D}\le D2^{-K}\) decays faster than every inverse power of \(d\). Uniformly in the revealed past at the start of the comparison, the probability bound from distances one and two is respectively \(C/d\) and \(C/d^2\) for some absolute \(C\).

We next bound the probability the departure-count stop is ever reached. The root makes only its initial departure before the excursion ends, so it cannot trigger this stop. For another vertex, \(K\) departures by the stop require \(K-1\) returns after its first visit. Apply the distance-one bound conditionally at each departure before the stop, to that vertex; the path has Hamming distance one then. The probability of the sequence of \(K-1\) returns, conditional on its first visit, is at most \((C/d)^{K-1}\) by the tower property. Union over the at most \(T\) positions that can be a first visit gives
\[
 \Pr\{\text{the departure-count stop occurs}\}
       \le T(C/d)^{K-1}\le \exp(-\Omega(d)),
\]
since \(\log T\le d\log2\) and \(K\log(d/C)=(2-o(1))d\). This union is over times in the revealed excursion; it does not condition on a path being typical.

Finally, if the excursion has not ended at its second step, its current Hamming distance from \(o\) is two. The distance-two bound controls its probability of a return by \(T\) before the departure-count stop. Adding the probability of that stop yields \(O(d^{-2})\) for any fixed initial arc. Union over the \(d\) root arcs proves the claimed absence of non-two-step excursions up to \(T_d\) with probability \(1-O(1/d)\). Since the \(d\) lengths sum to \(d\,2^d\), the minimum is deterministically at most \(2^d\). Combining this with Section 1 proves the stated two-point logarithmic law.
