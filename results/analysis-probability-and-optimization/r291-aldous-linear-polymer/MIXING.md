# Uniform mixing-time order for Aldous's linear-polymer model

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r291.md)

Proposed proof. The review is internal, not peer review or formal verification.

Consider the specific size-multiset chain of [Aldous, pp. 1–4](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag_mix.pdf): total mass $n\ge2$, unit-mass constituents, each internal bond of a cluster cut at rate $\beta>0$, each unordered pair of clusters merged at rate $2/n$. Only the multiset of sizes is retained. The [open-problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag.html) asks broadly for relaxation and mixing estimates. This note treats worst-start total variation for this particular model, not arbitrary kernels. It requires no spectral-gap formula.

Define
$$
\mu=\frac{\sqrt{\beta^2+4\beta}-\beta}{2},\qquad
\nu=\beta+\mu,\qquad q=n\mu .
$$
In particular $\mu\nu=\beta$, $0<\mu<1$, $\nu=\mu/(1-\mu)$ and $n\beta=q\nu$.

**Theorem.** For the continuous-time worst-start mixing time to distance $1/4$ there are universal positive constants in
$$
\boxed{\displaystyle
t_{\rm mix}\asymp \frac{\log(2+q)}{\nu+1/n}.}
\tag{1}
$$
This gives $\Theta(\log n)$ for fixed $\beta$, $\Theta(\sqrt n\log n)$ for $\beta\sim b/n$ with fixed $b>0$, and $\Theta(n)$ for $\beta=O(n^{-2})$. No leading mixing constant or cutoff is asserted. The comparison with $\log(2+q)$ rather than $\log n$ matters even for $q\to\infty$ arbitrarily slowly.

## 1. Count and conditional equilibrium

The number $S$ of clusters is a birth–death chain with rates
$$
b_s=\beta(n-s),\qquad d_s=s(s-1)/n,\qquad 1\le s\le n .
$$
Its stationary law $\pi$ satisfies
$$
\frac{\pi(s+1)}{\pi(s)}
 =\frac{\beta n(n-s)}{s(s+1)}
 =\frac{q^2}{s(s+1)}\frac{n-s}{n-q}.
\tag{2}
$$
Given $S=s$ the equilibrium shape law $\rho_s$ is the multiset of parts of a uniform positive composition of $n$ into $s$ parts. One way to realize this law is to choose a uniform $s$-subset of cyclic cut positions on an $n$-cycle and take its gap lengths. Marking one cut uniformly as the root makes the clockwise composition uniform: every rooted composition and root position determine one rooted cut set.

For an arbitrary shape with $s$ parts, lift to the uniform cut set conditional on that multiset. Given an upward count jump, add a uniformly chosen unmarked cut; given a downward jump, erase a uniformly chosen cut. Project back to the multiset, **lifting afresh at every step**. These transitions have the required conditional laws: every internal bond is equally likely at a split, and uniformly ordering the occurrences of the parts around the cycle and deleting a random boundary chooses an unordered pair of distinct occurrences uniformly. This works also for $s=2$. In particular $\rho_s$ is sent to $\rho_{s\pm1}$, since uniform cut sets remain uniform on the new slice. This proves stationarity of the mixture with weights $\pi$. The chain is irreducible by splitting down to singletons and merging. We do not assume pathwise lumpability of a cut process.

The full count path, including holding times, can be generated first. Its transition rates depend only on $s$, and conditioned on it the shape kernels just described apply successively. These facts also follow in the solvable-start setting of [Granovsky and Erlihson, Theorem 1](https://arxiv.org/abs/0711.0503); here the initial shape is arbitrary.

## 2. A lower bound from the count

For bounded $q$ we give the elementary bounds in §6. Suppose $q$ is sufficiently large, and start at one cluster. Put
$$
F(x)=\beta(n-x)-x(x-1)/n
$$
and let $r$ be its positive root. Then $q\le r\le q+1$, by the signs of $F(q)$ and $F(q+1)$. Write $x(0)=1$, $x'=F(x)$, so $1\le x\le r$ and
$$
F(x)=(r-x)\big(\beta+(x+r-1)/n\big).
$$
The coefficient in parentheses lies between $\nu$ and $3\nu$ on this interval when $q\ge2$. Hence
$$
r-x(t)\ge(r-1)e^{-3\nu t},\qquad x(1/\nu)\ge(1-e^{-1})r .
\tag{3}
$$

The stationary mean of $b_S+d_S$ is at most $2\beta n=2q\nu$ by flow balance. The chain from $1$ is stochastically dominated by the stationary one, by the usual order coupling (take common jumps at the smaller of the two birth rates and similarly for deaths). Thus the same upper bound holds for its expected total rate: use $b_s\le\beta n$ and monotonicity of $d_s$ separately. For $M(t)=\mathbb E(S_t-x(t))^2$, the generator gives
$$
M'(t)=-2\mathbb E\left[(S_t-x(t))^2
  \left(\beta+\frac{S_t+x(t)-1}{n}\right)\right]
  +\mathbb E(b_{S_t}+d_{S_t}).
$$
For $t\le1/\nu$ this gives $M(t)\le2q$. For $t\ge1/\nu$ the damping coefficient in parentheses is at least $(1-e^{-1})\nu$, hence $M(t)=O(q)$ uniformly. The stationary comparison with $r$ in place of $x(t)$ gives $\mathbb E_\pi(S-r)^2=O(q)$ as well. At $t=(\log q)/(12\nu)$ the two centers in (3) are separated by order at least $q^{3/4}$, much larger than $\sqrt q$. Chebyshev's inequality at their midpoint gives a distance tending to one uniformly as $q\to\infty$. This proves the required lower bound.

## 3. Count mixing and a typical count interval

We first treat large $q$. In the dense case $\mu\ge1/4$, couple the count chains from $1$ and $n$ monotonically, also sandwiching any prescribed start and a stationary start. For the upper and lower values $U,L$ the conditional drift of $U-L$ is
$$
-(U-L)\big(\beta+(U+L-1)/n\big).
\tag{4}
$$
The coupling can be made simultaneous for all starts by common Poisson clocks with common uniform thinning for births and deaths. Since $\beta=\mu\nu\ge\nu/4$ and $n\le4q$, after time $C\log(2+q)/\nu$ the probability of noncoalescence is arbitrarily small for large fixed $C$.

In the sparse case $\mu<1/4$, let $I=[q/2,2q]\cap\mathbb Z$. For a stationary count chain over any time interval of length $T=O(\log(2+q)/\nu)$,
$$
\mathbb P_\pi(\text{ever outside }I)\le
 C_1(1+Tq\nu)e^{-c_1 q}
\tag{5}
$$
for absolute constants. Indeed (2) gives ratios at least $3/2$ below $3q/4$ for large $q$, and at most $2/3$ above $5q/4$. Thus the tails outside $I$ and the endpoint masses are exponentially small. The expected number of outward crossings is bounded using the stationary flux from those endpoints, where the rates are $O(q\nu)$.

To remove initial dependence on $n$, put $m(t)=\mathbb E(U_t-1)$ for the chain started at $n$. Jensen's inequality gives $m'\le\beta n-m^2/n$, hence $m(t)\le n\sqrt{\beta}+n/t$ for $t>0$ by scalar comparison with this supersolution. In particular $\mathbb E U_{1/\nu}=O(q)$, since $\sqrt\beta\le\nu\le4\mu/3$ in this case. After that time the probability that $U$ ever falls below $q/2$ over a further interval of length $T$ is bounded by (5), by comparison to the stationary copy. Until then (4) contracts the expected discrepancy at rate at least $\mu/2$. More precisely the expectation with a zero value upon first leaving this safe region is at most $O(q)e^{-\mu T/2}$, since killing a nonnegative function only decreases its drift. This proves that the count is within $o(1)$ of stationarity in total variation after $O(\log(2+q)/\nu)$, uniformly as $q\to\infty$.

## 4. Conditional entropy contraction

Write $D(\eta\|\rho)$ for relative entropy. For a law on $s$-subsets of an $n$-set, deletion of a uniformly random element contracts relative entropy to the corresponding uniform law by a factor at most $(s-1)/s$. Here is a proof. Uniformly order the random subset as $Y_1,\ldots,Y_s$. Its relative entropy to the uniform ordered sample without replacement equals the original entropy to the uniform subset, and has chain-rule increments
$$
e_i=\log(n-i+1)-H(Y_i\mid Y_1,\ldots,Y_{i-1}),
$$
where $H$ is Shannon entropy with natural logarithms. These increments are nondecreasing. In fact given the preceding coordinates, $Y_i,Y_{i+1}$ are exchangeable and distinct on $N=n-i+1$ remaining labels. The product of their common marginal with itself has collision probability at least $1/N$. Their conditional mutual information is therefore at least $\log(N/(N-1))$ by mapping both joint and product laws to the indicator of distinctness. This proves $e_{i+1}\ge e_i$ by subtraction and conditional exchangeability. The first $s-1$ increments sum to the entropy after uniform deletion; the claim follows. By complements insertion of a uniform missing point contracts by at most $(n-s-1)/(n-s)$.

The lift of §1 preserves relative entropy exactly since its conditional laws on each fiber agree with equilibrium. Projection can only reduce it. Thus conditional on a prescribed count path the final shape entropy to $\rho_{S_T}$ is bounded by the initial shape entropy to $\rho_{S_0}$ times the product $P_T$ of the above factors along the count jumps. In particular this holds from any initial law conditional on its initial count. At a count $s<n$ the upward jumps contribute instantaneous drift $-\beta P_T$, and at $s>1$ downward jumps contribute $-(s-1)P_T/n$. An initial count $n$ has zero shape entropy, and any path entering $n$ already has product zero from the last insertion.

For the dense case the initial entropy never exceeds $\log\binom ns\le n\log2$. Thus the expected conditional entropy after time $T$ is at most $n(\log2)e^{-\beta T}$, uniformly in the initial law. By Pinsker's inequality and averaging, the total-variation distance to the mixture of the $\rho_s$ with the actual final count probabilities is at most the square root of half this bound. Together with count mixing this proves the dense upper bound.

For the sparse case, kill the product when the count leaves $I$. Throughout $I$, for large $q$ the downward drift term alone gives
$$
\mathbb E_s[P_T\,\mathbf 1_{\{S_{[0,T]}\subseteq I\}}]\le e^{-\mu T/3}.
\tag{6}
$$
But an arbitrary initial shape can cost order $q\log(n/q)$ in entropy, not bounded polynomially in $q$ if $n$ is huge. We next remove that dependence.

## 5. Removing microscopic information in the sparse case

First use §3 for a burn-in, and replace the law of the count by $\pi$ while keeping the conditional shape distribution given count. This costs $o(1)$ in total variation, also at all later times by contraction. Thus during the following interval of length $T=C\log(2+q)/\nu$ the count has its stationary law. Call a path safe if it remains in $I$. By (5) unsafe paths cost $o(1)$. The constant $C$ will be large but absolute.

### 5.1. A smoothed initial shape

Given the initial shape in an arbitrary order $x_1,\ldots,x_s$ with $s\in I$, set
$$
R=\lfloor(n-s)/q^6\rfloor .
$$
Choose integers $0\le r_i\le x_i-1$ summing to $R$ and take $Z$ uniformly over all weak compositions of $R$ into $s$ parts. Use the perturbed initial lengths
$$
\widetilde x_i=x_i-r_i+Z_i .
$$
They are positive with the same sum and $\sum_i|\widetilde x_i-x_i|\le2R$. The ordered perturbed vector is uniform on a subset of positive compositions. Its entropy relative to the uniform positive composition law is
$$
\log\frac{\binom{n-1}{s-1}}{\binom{R+s-1}{s-1}}
=\sum_{i=1}^{s-1}\log\frac{n-s+i}{R+i}
\le7(s-1)\log q
$$
since $n-s+i<q^6(R+1)+i\le(q^6+1)(R+i)\le q^7(R+i)$ for $q\ge2$. Projection to multisets and mixing over the original shapes preserve this upper bound. Leave initial shapes outside $I$ unchanged.

By (6) the contribution on safe paths to the expected terminal shape entropy of the smoothed chain is at most $14 q\log q\,e^{-\mu T/3}$. Integrating Pinsker on the safe paths and charging probability one conditionally on unsafe paths proves that the smoothed chain is $o(1)$ in total variation from equilibrium for sufficiently large $C$: the reference shape is $\rho_{S_T}$ and the unconditioned final count is stationary.

### 5.2. Comparing the smoothed and original chains

Here is a path-space argument for the original chain and a fixed perturbation. Use temporary distinct labels on the blocks, giving newly created blocks fresh labels deterministically according to the jump number and, for a split, left and right order. A microtrajectory specifies at every split the chosen block and the integer position of the cut from the left, and at every merge the unordered pair of blocks. The topology specifies the same information **except** for the cut positions. Conditional on the count path, every feasible microtrajectory has exactly the same probability:
$$
\prod_{\rm splits}\frac1{n-S_{t-}}\,
\prod_{\rm merges}\frac1{\binom{S_{t-}}2}.
\tag{7}
$$
This is because there are $n-s$ available internal bonds in total, irrespective of individual lengths. Formula (7) holds for each initial vector with that count. It is not a statement that all topologies are equiprobable.

Make a graph of the topology, with vertices for initial blocks, split and merge events, and terminal blocks. Each lifetime of a block is a directed edge from its creation to its disappearance, or to the terminal time. Its positive integer label is the length. Interior vertices have conservation of lengths. Initial and terminal vertices have degree one. Call a microtrajectory good if the underlying undirected graph is connected and every newly split daughter has length strictly greater than $R$.

For a good trajectory choose a spanning tree deterministically from the topology alone. On it put a signed integer flow with prescribed divergence $\widetilde x_i-x_i$ at each initial vertex and zero elsewhere, extending by zero off the tree. Such a flow exists since the total is zero; each edge flow has magnitude at most $R$ by summing the divergences on one side of the tree edge. Add this flow to the directed edge lengths, using outgoing minus incoming for the divergence convention. The new initial lengths are exactly $\widetilde x_i$ and terminal lengths are unchanged. Conservation persists. Positivity holds inductively: initial lengths are positive, at a split both new daughters remain positive by the good condition, and at a merge the new length is the sum of two positive lengths. Thus the changed cut positions give a feasible microtrajectory with exactly the same terminal vector. This is an injection for fixed initial vectors: the topology is unchanged and the translation is fixed given that topology. By (7), the overlap of the two conditional terminal laws is at least the probability of good trajectories in the original chain. This comparison need not be an adapted coupling.

It remains to bound bad trajectories. The graph built up to a running time has $M$ connected components, each represented by at least one current block. A split does not change $M$. A merge between components decreases it by one. Given $s$ current blocks, the number of unordered pairs in different components is at least $(M-1)(2s-M)/2$: the minimum occurs when one component has $s-M+1$ blocks and the rest have one each. Since each pair merges at rate $2/n$, the drift of $M-1$ is at most $-(M-1)s/n$. Killing on leaving $I$, we obtain
$$
\mathbb P(M_T>1,\ \text{safe})\le2q\,e^{-\mu T/2}.
$$
Attaching the terminal vertices does not change connectivity. Before leaving $I$, the total rate of cuts producing some daughter of size at most $R$ is at most $2R\beta S\le4\beta R q\le 4\nu/q^4$, since $\beta n=q\nu$. The chance of such a split on a safe path is at most $4\nu T/q^4$.

Averaging the path-space comparison over the perturbations, original shapes, and stationary count paths now bounds the terminal total-variation difference by
$$
\mathbb P_\pi(\text{unsafe})+2q\,e^{-\mu T/2}+4\nu T/q^4=o(1).
$$
Together with §5.1 and the burn-in this proves the sparse upper bound as $q\to\infty$.

## 6. Uniformity for the remaining parameters

Fix a sufficiently large absolute $Q$ to cover the thresholds in the preceding estimates. For $q\le Q$ start from either one cluster or two clusters. Each of these initial shapes has total exit rate at most $\beta n+2/n\le(Q+2)(\nu+1/n)$. Taking the shape of the two with smaller equilibrium probability, which is at most $1/2$, the no-jump event gives a lower bound of order $1/(\nu+1/n)$ on mixing.

For the upper bound, if $\mu\ge1/4$ then $n\le4Q$ and $\nu\ge1/3$. The dense count coupling and entropy estimate above with time $C_Q/\nu$ suffice. Otherwise $\nu\le4\mu/3$ and $\beta n^2=q n\nu\le4Q^2/3$. On an interval of length $4n$, suppress births by requiring no event of a dominating independent rate-$\beta n$ proposal process, with probability at least $e^{-16Q^2/3}$. The pure merger chain then reaches one cluster by time $4n$ with probability at least $3/4$, since its mean time from any start is at most $\sum_{s=2}^n n/[s(s-1)]<n$. Thus the transition kernel over that interval has a common positive atom, uniformly over starting states, and iteration gives a mixing upper bound $O_Q(n)$. This is $O_Q(1/(\nu+1/n))$ in this regime. Since $Q$ is absolute, this completes (1).
