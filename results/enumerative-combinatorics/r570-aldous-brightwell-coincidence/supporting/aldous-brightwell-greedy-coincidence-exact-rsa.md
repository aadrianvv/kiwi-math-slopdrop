# The exact limit of Aldous--Brightwell's greedy coincidence construction

The [May 2001 Aldous--Brightwell notes, §0.3](https://www.stat.berkeley.edu/~aldous/Research/OP/substructures_posets.pdf#page=3) greedily build a common labeled subset of two independent planar random posets by requiring their horizontal comparison intervals and their vertical comparison intervals to be disjoint pairwise. They approximate its acceptance with a union-bound ODE and report a value \(0.728\). Here is the actual finite-input greedy rule's limit, including the whole time horizon. This is not the conjectured limit of the **largest** coincidence subset (Conjecture 1 of the same source).

Write the two positions of label \(i\) as \((X_i^1,Y_i^1),(X_i^2,Y_i^2)\), all coordinates independent uniform on \([0,1]\). Use their enclosed horizontal and vertical intervals \(I_i^x,I_i^y\). Process labels in increasing order of \(|I_i^x|+|I_i^y|\), accepting a label if neither of its two intervals meets an earlier accepted interval of the same color. Let \(G_n\) be the count accepted. It is a coincidence subset: disjoint intervals force both horizontal orders to agree and both vertical orders to agree for each pair.

**Theorem.** Put \(N=n^{1/3}\). There is a uniquely specified vacancy profile \(\theta_t(x)\in[0,1]\), \(t,x\ge0\), continuous in \(t\) for every \(x\), starting at \(\theta_0(x)=1\), and satisfying the following equation in integral form (so derivatives are a.e.):
\[
\begin{split}
 -\partial_t\theta_t(x)=4\int_0^t \theta_t(t-\ell)
 \left[
   (x-\ell)_+\theta_t(x)+(\ell-x)_+\theta_t(\ell)
   +2\int_{\max(x,\ell)}^{x+\ell}\theta_t(z)\,dz
 \right]\,d\ell.                                                     \tag{1}
\end{split}
\]
Then
\[
 \frac{G_n}{N}\ \xrightarrow{L^2}\
 c_{\rm greedy}=4\int_{u,v\ge0}\theta_{u+v}(u)\theta_{u+v}(v)\,du\,dv .
                                                                    \tag{2}
\]
The integral is finite; cutting it at \(u+v\le T\) changes it by at most \(2/T\). In particular the original greedy construction has
\[
 c_{\rm greedy}\ \ge\ \frac43(3/10)^{2/3}\Gamma(2/3)
       \simeq 0.809113,
                                                                    \tag{3}
\]
a simple certified lower limit exceeding the union-bound heuristic value. The exact profile and convergence, not a numerical optimization, are the main conclusion.

### 1. Finite-time sparse interval model and stabilization

Scale all four coordinates by \(N\), and write the intervals as \([s,s+u]\), \([r,r+v]\), with priorities \(t=u+v\). At cutoff \(t\le T\) the density of one label in \((s,r,u,v)\) is \(4/N^4\) on
\[
 u,v\ge0,\quad u+v\le T,\quad 0\le s\le N-u,\quad 0\le r\le N-v .
\]
The factor 4 counts the two orientations in each coordinate. The intensity (sum of densities over labels) is \(4/N\), with Poisson-like local behavior; the inputs in the theorem are still \(n\) fixed and independent labels. Join two distinct labels if their intervals overlap in at least one color.

For a fixed rooted label of time at most \(T\), the expected number of distinct conflict paths with \(k\) strictly decreasing times, starting at that root, is bounded by \(C_T^k/k!\), uniformly in \(N\) and in the root conditioned on its complete mark. Indeed for a neighbor of one given vertex, in a chosen color its start is confined to a window of length at most \(2T\), the other start ranges over length at most \(N\), and the length variables at priority \(t'\) give slice density \(t'\,dt'\). Thus the intensity of neighbors in \(dt'\) is bounded by \(16T^2\,dt'\) including both colors. Iterating that estimate over ordered times gives the bound. Exact binomial factorial intensities of distinct labels are at most the corresponding intensity products; the same bound applies with two fixed roots if paths reaching the other root are handled as part of finite local exploration below. Greedy status at the root is determined by its earlier conflict predecessors, recursively. If no decreasing path has length \(k\), it is determined within radius \(k\). The bound means that this truncation has vanishing error uniformly as \(k\to\infty\).

### 2. The two-color local limit, including the fixed-size sampling model

The limiting environment of a root with lengths \(u,v\) consists initially of an \(x\)-line with its root interval of length \(u\) starting at zero and a \(y\)-line with its root interval of length \(v\) starting at zero. On each line place an independent Poisson process of **other** proposals, with intensity
\[
 4\,ds\,du'\,dv',\qquad s\in\mathbb R,\quad u',v'\ge0,\quad u'+v'\le T.
\]
On an \(x\)-line the proposal's interval is \([s,s+u']\), and that proposal also attaches a fresh independent \(y\)-line on which its own interval is of length \(v'\) starting at zero. The reverse applies to a proposal on a \(y\)-line. Each proposal belongs to its two lines; conflicts occur only between overlapping intervals on a common line. Same-line conflicts can have arbitrary triangles and other local cycles; it is the *tree of lines*, not the whole conflict graph, that has fresh independent branches.

Here is a finite-depth exploration justification, useful because independent thinning of the two colors for a single global vertex graph would be incorrect. Fix a graph depth \(k\). At each discovered line expose its entire same-color strip of starts within \(kT\) of its anchor, carrying all marks \(t\le T\) and all other-color starts. This covers any run of same-color conflicts out to depth \(k\), since each step shifts start by at most \(T\). Only explore at most \(k\) opposite-color switches. A newly found proposal can supply one fresh opposite-color strip. Truncate the procedure after \(M\) discoveries or strip queries. Away from the \(O(kT+T)\) boundary margins, a fresh strip with old portions removed has unseen binomial mean bounded by \(C_{T,k}\) as \(N\to\infty\). More explicitly, every set revealed by at most \(M\) such strip queries has one-label probability \(O_{T,k,M}(1/n)\). Given the exposed labels and points, the remaining labels are independent conditioned not to lie in the revealed union. Thus each fresh strip count has binomial parameters \(n-O(M)\) and \(O(1/n)\) before the truncation. Its uniformly bounded conditional mean (for fixed \(M\) and \(N\) sufficiently large) gives a uniform finite-generation expectation bound for the untruncated number of discoveries up to the stopping threshold, by induction with that bound per strip. Taking \(M\) large at fixed \(T,k\) then discards an arbitrarily small probability, for both the finite exploration in the limit superior in \(N\) and the formal Poisson exploration.

On this truncated exploration, an unknown opposite-color start, given the marks and the fresh strip restriction, is uniform over its allowable interval with at most \(O_{T,k,M}(1)\) deleted length. Therefore it lies near the boundary, near any of the previously listed unrelated opposite-color anchors, or near any other new anchor with probability \(O_{T,k,M}(1/N)\); sum over at most \(M\) discoveries. Require distinct same-color anchors (for different proposed lines) to be more than \(2kT+2T\) apart. This rules out re-entering any unrelated same-color strip and any previously exposed non-anchor point on a newly entered opposite-color strip. One may reveal and place all opposite-coordinate anchors of proposals in a queried strip before choosing which to develop; the same bound applies to all those retained by the truncation. The one connecting anchor proposal is of course kept. Newly queried strips of opposite colors overlap physically in rectangles of total start-coordinate area \(O_{T,k,M}(1)\), whose fresh-label intensity is \(O_{T,k,M}(1/N)\), so their discarded cross rectangles do not affect the limiting law.

The fresh-strip intensity after integrating out the other start tends to \(4\,ds\,du'\,dv'\) in local relative-coordinate and length space: the other start originally ranges over length \(N-v'\) or \(N-u'\), losing only \(O_{T,k,M}(1)\) from earlier queries. The conditional \(n-O(M)\) binomial trials with these \(O(1/n)\) probabilities converge to the stated Poisson process (count Poisson convergence, then normalized location densities), uniformly on good prior transcripts. Querying patches adaptively changes nothing in this argument, because each fresh patch is selected using only previously revealed points. Iterating over finitely many queries, then removing the \(M\) cutoff, proves the asserted local limit. A formally generated proposal on one line never contacts a previously separate line in the limit. Reading this exploration from **two** independent uniformly located conditioned root labels gives two independent limiting trees of lines: the same separation and discarded-cross-rectangle bounds apply, including between the two initial explorations. For fixed lengths, their roots lie inside the required margins with probability \(1-O_{T,k}(1/N)\). This two-root assertion is about typical root starts, not specially chosen nearby labeled endpoints.

The strictly decreasing path bound passes to finite explorations in the limit (accidental length or endpoint ties have probability zero). It proves almost sure finite ancestor exploration in that limit and legitimates its greedy status process. For the finite model, it permits passage from convergence of finite rooted explorations to acceptance probabilities, and likewise for joint acceptance of two typical roots. For the latter, the probability of reaching the other root on any fixed truncated path is \(O_{T,k,M}(1/N)\) by separation before the \(k\to\infty\) limit.

### 3. Cavity equation and the exact expected density

On a fresh single line define \(\theta_t(x)\) as the probability an interval of length \(x\) contains no earlier accepted interval point, with a passive probe (it does not itself affect the process). This probability is independent of probe location, and the definition is the same for both colors by symmetry. In the formal limit, different proposals on one line have independent fresh opposite-color entourages, conditional on their marks and locations on this line. Until its own time \(t\), each proposal cannot convey any information from its shared line into its fresh line: the connecting proposal has not arrived, and no other connection exists. Thus its availability on the fresh line is decided there independently, with probability \(\theta_t(v')\) for an \(x\)-line proposal of opposite length \(v'\). Independently thin the marked \(x\)-line Poisson proposals by these availability events. The accepted intervals on this line are **ordinary chronological one-dimensional random sequential adsorption** of the resulting thinned input, with rate per start, size \(\ell\), and time \(t\)
\[
 a_t(\ell)=4\theta_t(t-\ell),\qquad 0\le\ell\le t .
\]
This is a consequence of the local marked model, not an a priori independence ansatz on the finite input.

If a proposal at time \(t\) first covers part of a fixed still-empty probe interval of length \(x\), then the union of its own interval and the probe had to be empty immediately before \(t\). Its start ranges over those overlapping the probe. The measure of placements wholly inside the probe is \((x-\ell)_+\); the measure of placements containing it is \((\ell-x)_+\); and the other placements have union length from \(\max(x,\ell)\) to \(x+\ell\) with Jacobian one on either side. The causal Poisson compensation identity for this first-hit flux therefore gives (1). It is exact even with exclusions earlier on the same line, since the empty union is the complete local condition. The loss rate is locally integrable for each fixed \(x\), giving the stated continuity and the integral equation.

For clarity, this equation uniquely specifies the whole profile among bounded measurable \([0,1]\)-valued profiles satisfying it in integral form. First, for any **fixed** bounded input rates \(a_t(\ell)\) supported on \(0\le\ell\le t\le T\), the linear empty-interval equation has a unique bounded solution with initial value one. The \((x-\ell)_+\) term supplies a nonpositive diagonal coefficient and can be solved by an integrating factor; the remaining coefficients have total mass uniformly bounded in \(x\) on this horizon (the union-length integration range has length at most \(T\)). Taking the sup of differences over \(x\) and over times at most \(t\) gives Gronwall. Thus any nonlinear solution equals the actual vacancy profile of one-dimensional parking with the input rates it defines. For two such self-consistent profiles, couple their line inputs by common raw marks of intensity 4 and common uniform thinning marks. Vacancy of any probe of size \(\le T\) can differ only if some chronological predecessor chain reaches a proposal whose thinning decisions differ. At a terminal time \(s\) on that chain this happens with conditional probability at most \(\sup_{x\le T}|\theta_s(x)-\widetilde\theta_s(x)|\). Integrating the chain times and summing over lengths as in §1 bounds the vacancy difference by
\[
 C_T\int_0^t e^{C_T(t-s)}
          \sup_{x\le T}|\theta_s(x)-\widetilde\theta_s(x)|\,ds .
\]
For the first chain link the given probe also has length \(\le T\), so the same constant bounds its range. Taking the running sup in time gives Gronwall on \([0,T]\); once those rates agree, the linear uniqueness handles all probe lengths. Existence was already given by the locally constructed greedy process. This gives a deterministic specification of the constant by bounded-horizon equations.

Acceptance at a root of sizes \(u,v\) is the independent availability of its two root lines just before its own time, so has probability \(\theta_{u+v}(u)\theta_{u+v}(v)\). The one-label length marginal before selection has density \(4N^{-2}(1-u/N)(1-v/N)\) on the cutoff triangle. The one-root convergence therefore gives
\[
 N^{-1}\mathbb E G_n(T)\longrightarrow
       c(T)=4\int_{u+v\le T}\theta_{u+v}(u)\theta_{u+v}(v)\,du\,dv .
\]
The two-root result in §2 gives the normalized off-diagonal second moment tending to \(c(T)^2\) by bounded convergence under that same restricted length density; the diagonal contribution is \(O_T(1/N)\). This proves \(L^2\) convergence at fixed \(T\). In the finite input, every accepted interval is disjoint from the other accepted ones in its color, so the sum of \(u+v\) is at most \(2N\). Hence \(0\le G_n-G_n(T)\le2N/T\) pathwise. The same bound on the difference of limits and the \(L^2\) triangle inequality give (2) on the whole horizon. No monotonic de-Poissonization of greedy with respect to adding candidates was used.

Finally the vacancy of a probe of length \(x\) is at least the probability that no **raw unthinned** proposal with time \(<t\) overlapped it. This gives
\[
 \theta_t(x)\ge
 \exp\left(-4\int_{\ell+v<t}(x+\ell)\,d\ell\,dv\right)
 =\exp(-2xt^2-\tfrac23t^3).
\]
Putting \(t=u+v\), (2) is bounded below by \(4\int_0^\infty t e^{-(10/3)t^3}\,dt\), which is (3). Thus the greedy rule also gives this lower bound for the original optimum.

### 4. Priority and scope

[Aldous--Brightwell, §0.3, equations (4) and its rescaling](https://www.stat.berkeley.edu/~aldous/Research/OP/substructures_posets.pdf#page=4) use precisely the increasing-total-displacement greedy rule, and explain that their integral substitutes a bound on interference by previously accepted labels. Their reported \(0.728\) is the output of that approximation, not the actual limiting count for the full greedy rule. Generic greedy MIS local-limit arguments (e.g. [Krivelevich--Mészáros--Michaeli--Shikhelman](https://arxiv.org/abs/1907.07216)) motivate decreasing-path stabilization, but the local neighborhoods here are interval-line trees with dependent priority and length, not ordinary locally tree-like graphs with independent clocks. Variable-length one-dimensional random parking is classical (e.g. [Hassan et al.](https://arxiv.org/abs/cond-mat/0110036)), whereas the intensity depending on opposite-line vacancy and the fixed-size local limit are specific here. Targeted searches did not find this kinetic description of the 2001 greedy procedure. This does not identify or prove existence of the full optimum's normalized limit.
