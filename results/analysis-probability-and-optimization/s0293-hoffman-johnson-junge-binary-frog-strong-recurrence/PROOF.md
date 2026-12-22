# The one-frog binary tree is strongly recurrent

Consider the synchronous simple-random-walk frog model on the rooted binary tree, with one active frog at the root and exactly one dormant frog at every other vertex. Let \(N_t\) count the frogs occupying the root at time \(t\), and let \(R_t\) count nonroot-origin frogs making their first visit to the root at time \(t\). Then
\[
             \inf_{n\ge1}{\bf E}R_{2n}>0,\qquad
             \inf_{n\ge1}{\bf P}(N_{2n}>0)>0.                              \tag{1}
\]
Only even times are possible under the one-step synchronous convention. This answers the binary half of [Hoffman–Johnson–Junge, Open Question 3](https://arxiv.org/pdf/1404.6238#page=3), repeated with their simulation discussion on [PDF p.22](https://arxiv.org/pdf/1404.6238#page=22) (Ann. Probab. 45 (2017), 2826–2854, [DOI](https://doi.org/10.1214/16-AOP1125)). The ternary weak-recurrence assertion is not settled here. Their Theorem 1(i) already proves recurrence, which is an input. [Their high-density tree result, restated as Theorem 2.2 in *Cover time for the frog model on trees*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/ADD6CB78A0B70C59CA9096A1B9F9F0C6/S2050509419000379a.pdf/cover-time-for-the-frog-model-on-trees.pdf#page=5), gives a strong Poisson lower bound but assumes much larger Poisson-dominated initial counts. An exact-scope search did not locate (1) at deterministic count one. We use HJJ's stopped nonbacktracking comparison and qualitative recurrence but need a new *time-dependent* recursion; we do not identify the shadow return times with actual return times.

## 1. Fast export in the binary nonbacktracking cavity

Use the HJJ self-similar model with each descendant subtree entered from its parent at most once; stop returners crossing the top edge, and use unit synchronous steps. A cavity starts with one entrant at its vertex \(v\) at time zero arriving from the parent (so its next step picks a child), and the dormant frog at \(v\) wakes then. Let \(V_t\) count exports to the parent by time \(t\), \(f_t(x)={\bf E}x^{V_t}\), with \(0^0=1\). HJJ Proposition 6 and the proof of Theorem 1(i) imply \(V_\infty=\infty\) a.s. for this cavity (equivalent to their initial root-to-child step followed by the stopped self-similar model). Thus \(f_t(x)\downarrow0\) for each \(x<1\).

We claim
\[
       \forall B<\infty,\quad \forall x<1,\qquad
       f_t(x)\le C_{B,x}(1+t)^{-B},\qquad 0\le x<1.                        \tag{2}
\]
To see this, fix integers \(s\ge0\), \(u=t-s-3\ge0\), and put \(r=t-2\), \(a=(1+x)/2\), \(z=f_r(a)\). Call the entrant's selected child the first child. Unless the dormant frog selects the other child at time one, the other child is opened by the first subsequent return from the first child that takes that direction. A first-child export to \(v\) chooses independently between the parent of \(v\) and its sibling. If the sibling direction is selected among the first \(V_s\) such exports (time at \(v\) at most \(s+1\)), the sibling is entered by \(s+2\). Its independent cavity then has at least \(u\) units to produce exports to \(v\) and still one step to reach the parent. Conditioning on the first cavity clocks and routing coins, if \(N_r\) counts the first cavity's exports taking the parent direction by horizon \(r\), set \(g={\bf E}[x^{N_r};\text{no sibling choice among the first }V_s]\). Then \(g\le z\), and the thinning coins give
\[
                  g={\bf E}[(x/2)^{V_s}a^{V_r-V_s}]\le f_s(x/2).
\]
The three equiprobable dormant directions give the upper bound
\[
 f_t(x)\le \tfrac13 z^2+\tfrac{x+1}{3}\{z f_u(a)+g(1-f_u(a))\}.
\]
In the both-children-open case they start simultaneously; in the others we ignore sibling contributions if it opened too late. In the case of two first-child entrants, retain the original one, as allowed by the cap. A sibling export can never enter an already used first cavity. For any \(b\in[f_u(a),1]\) replace \(f_u(a)\) by \(b\) while \(z-g\ge0\), then use \(z\le f_u(a)\le b\). In particular
\[
       f_t(x)\le \frac{x+2}{3}b^2+\frac{x+1}{3} f_s(x/2)(1-b).             \tag{3}
\]

Here is a simultaneous induction giving (2) without losing uniformity as \(x\uparrow1\). Fix \(B>1\), put \(x_j=1-2^{-j-1}\), \(v_t=\max(1,t/T)\), and prove
\[
       f_t(x_0)\le A v_t^{-B};\qquad
       f_t(x_j)\le v_t^{-B2^{-j}}\quad(j\ge1).                             \tag{4}
\]
For \(x_0=1/2\), choose \(\theta<1\) close enough to one, then \(\theta'<\theta\) with \((\theta')^{-B}<2\). Use \(s=\lfloor\theta t\rfloor\) and \(b=v_u^{-B/2}\). For all \(t>T\) when \(T\) is large, \(v_u\ge c_\theta v_t\), \(v_s\ge\theta'v_t\). Since \(f_s(1/4)\le f_s(1/2)\), (3) is bounded by
\[
       \bigl((5/6)c_\theta^{-B}+\tfrac12A(\theta')^{-B}\bigr)v_t^{-B}
                         \le A v_t^{-B}
\]
on fixing \(A\ge1\) large enough, independently of \(T\).

For every \(j\ge1\), use \(s=\lfloor\epsilon t\rfloor\) with a single sufficiently small \(\epsilon>0\), and \(b=v_u^{-B2^{-j-1}}\). Write \(\delta=1-x_j\le1/4\). The first term of (3) divided by \(v_t^{-2B\delta}\) is at most \((1-\delta/3)(1-2\epsilon)^{-2B\delta}\le1-c\delta\), once \(T\) is large. Also \(1-b\le B\delta\log v_t\), hence the second term divided by that same target is at most \(C_B\delta f_s(1/2)v_t^{B/2}\log v_t\). For all \(t>T\), the inductive low-parameter bound gives \(f_s(1/2)\le A(2/\epsilon)^B v_t^{-B}\). Independently, qualitative recurrence gives \(f_s(1/2)\le\varepsilon_T\to0\) uniformly over \(t>T\). The supremum over \(v_t\ge1\) of
\(\min(\varepsilon_T,A(2/\epsilon)^B v_t^{-B})v_t^{B/2}\log v_t\)
tends to zero (cut the half-line at a large fixed point). Choose \(T\) so the second term absorbs into \(c\delta\). This proves the simultaneous induction on integer \(t\), with trivial base \(t\le T\); all horizons on the right are earlier. Varying \(B\) arbitrarily and using \(f_t(x)\le f_t(x_j)\) for \(x\le x_j\) proves (2).

In this shadow process, from entry at a fresh vertex the time to enter either prescribed child has all finite moments with a uniform tail \(C_M(1+t)^{-M}\) for each \(M\). Indeed, if the entrant selects the other child, that child's exports supply independent fair choices of the desired child, and the absence probability by \(t\) is at most \(f_{t-2}(1/2)\). The same statement holds if the starting vertex has only the initial frog, its first nonbacktracking direction guaranteed to be a child. At subsequent levels of any prescribed ray the entering frog has its ordinary fresh nonbacktracking continuation, and descendants are still unvisited. At the entrance stopping times one uses only past nonbacktracking steps, not the preassigned future. If \(\tau_\ell\) is the time to advance \(\ell\) prescribed levels, the conditional single-edge bounds and the \(L^p\) triangle inequality give \({\bf E}\tau_\ell^p\le C_p\ell^p\), \(p\ge1\).

## 2. Good real activations and their interepoch tails

Independently preassign to every frog a simple walk on the homogeneous degree-three tree obtained by attaching an extra branch at the root. The actual rooted walk is obtained by deleting excursions into the extra branch, and using independent rooted continuation if the virtual walk leaves forever, exactly as in HJJ Proposition 7. The portion inside the original tree of each virtual walk's escape geodesic is an ordered subsequence of its actual path up to any such vertex. Call a nonroot dormant frog *good* if its escape geodesic initially points to a child of its birthplace; this has probability \(2/3\), independently between frogs.

Take a uniform boundary ray \(v_0=o,v_1,v_2,\ldots\), independent of the model, and put \(T_k=T(v_k)\), the actual first activation time. Every \(T_k\) is a.s. finite: HJJ recurrence gives unbounded root visits a.s.; choose successive root-occupation stopping times at least \(k\) apart and test each time a present frog's next \(k\) moves along the prescribed route. Each test has a fixed positive conditional success probability. Write \(\mathcal F_k\) for the revelation just before reading \(v_k\)'s dormant path: reveal all paths of other activated frogs up to time \(T_k\), the ray and the auxiliary clocks through index \(k\) used below. Paths at simultaneous activations are not needed to determine \(T_k\), so this can be done without reading the path at \(v_k\). No strict descendant has been activated by \(T_k\). This adaptive full-path exploration leaves all these unread paths independent with their original laws. Let \(\mathcal G_k\) further reveal just the good flag \(A_k\) at \(v_k\). The \(\mathcal G_k\)'s increase with \(k\).

Conditional on \(\mathcal G_k\) and \(A_k\), the dormant frog at \(v_k\) and all strict descendants can be used to run a fresh shadow process started at \(v_k\) with its one guaranteed-forward geodesic, ignoring other frogs. There is a uniform chronological transfer:
\[
 {\bf P}\{T_{k+\ell}-T_k>C s^2\mid\mathcal G_k\}
         \le C_p\ell^ps^{-p}+C e^{-cs}\quad\text{on }A_k,\qquad \ell,s\ge1. \tag{5}
\]
Indeed, conditional on a prescribed initial escape-geodesic segment, the time to hit its next vertex after first hitting the preceding one has an exponential tail, uniformly. A direct derivation uses the strong Markov property at the prescribed next vertex: conditioning that the end lies beyond that edge gives the first passage time conditional on finite hitting, since the event of ending there after the hit has a constant probability at the next vertex. Longer specified geodesic prefixes likewise only weight the hit by its position, not its time. On the homogeneous tree the conditional passage along an edge is the first inward step level passage of the walk with down probability \(2/3\) and up probability \(1/3\) (Doob transform by \(2^{-\mathrm{dist}}\)); it has an exponential tail. Delete extra-branch excursions for actual time, which only shortens the required path prefixes.

If \(\tau_\ell\le s\), at most the first \(s\) geodesic edges of frogs in the depth-\(s\) descendant cone are needed. There are at most \(s2^{s+1}\) potential edge clocks; picking \(C\) large, the union probability that any exceeds \(Cs\) is \(O(e^{-cs})\). No independence between this bound and the shadow event is required. Each shadow arrival by time \(s\) has a temporal activation witness of at most \(s\) edges, by recursively following the activating frog and its predecessors. The actual preassigned paths realize this witness by elapsed time \(Cs^2\); an earlier actual birth of a frog can only improve this upper bound. This is chronological comparison of *activation times*, not exact-time occupancy comparison. The shadow moment bound gives the other term in (5).

## 3. Exact-time return intensity and an overshoot at good epochs

Let \(\eta_j\) be independent copies of the first passage from level one to zero of the inward-biased walk (independent of everything else). They are positive odd, have finite exponential moments near zero, and give positive probability to every positive odd integer. Set \(H_k=\eta_1+\cdots+\eta_k\) and \(S_k=T_k+H_k\). Each \(S_k\) is even and the sequence is strictly increasing. At every good epoch \(S_k\), the elapsed time until the next good epoch has a uniform integrable stochastic tail, conditionally on \(\mathcal G_k\). In detail the next good index distance \(D\) has \({\bf P}(D>\ell\mid\mathcal G_k)=(1/3)^\ell\), since all the flags strictly below are initially fresh. Irrespective of dependence on \(D\), the elapsed gap is bounded by \(T_{k+\ell}-T_k+\sum_{j=1}^\ell\eta_{k+j}\) on \(D\le\ell\). In (5) take \(\ell=\lfloor h^{1/4}\rfloor\), \(s=\lfloor c_0\sqrt h\rfloor\) with \(Cs^2\le h/2\), and a sufficiently large moment order; the auxiliary clock term has the same or better tail by its moments. This gives a common tail \(b(h)\) with \(\sum_{h\ge0}b(h)<\infty\).

The first good epoch is almost surely finite. For even \(t\) large, let the selected good epoch be the first \(S_k\ge t-L\) among good indices, for a large fixed even \(L\). Except on an event of probability \(o(1)\), the first good epoch was before \(t-L\). The chance of having no good epoch in \([t-L,t-2]\) thereafter is bounded by
\(\sum_{h\ge L-2}b(h)\): sum over prior good epochs \(S_i<t-L\) for which the next gap would skip that interval. Given \(\mathcal G_i\) the gap tail bound applies, and each possible integer value of \(S_i\) occurs at most once on each path. Fix \(L\) large enough that this bound is below \(1/4\). The selected good index is a stopping index for \(\mathcal G_k\). Conditional on its \(\mathcal G_k\), the dormant frog at \(v_k\) has a fixed positive probability of taking its very first *actual* step to the desired child \(v_{k+1}\) (under the good flag); by homogeneity this is bounded below, independently of the vertex and child. This forces \(T_{k+1}=T_k+1\). On \(S_k\in[t-L,t-2]\), next choose the independent \(\eta_{k+1}=t-S_k-1\), one of finitely many positive odd values. It follows that
\[
                          \inf_{t\ {\rm even,\,large}}
                     {\bf P}\{t=S_k\text{ for some }k\}\;>\;0.            \tag{6}
\]

Finally, reveal actual full paths at birth, in increasing birth time with a deterministic tie order. The indicator that a nonroot frog at \(v\) first hits the root at time \(t\) is a Bernoulli mark with predictable parameter \(q_v={\bf P}_v(\tau_o=t-T(v))\) for \(T(v)\le t\), zero otherwise. The real first-hit law from depth \(k\) is \(2^{-k}{\bf P}(H_k=\cdot)\) by the same inward transform. Therefore, for every fixed realized activation array, the predictable intensity \(Q_t=\sum_v q_v\) equals the conditional probability over an independent uniform ray and auxiliary clocks of \(t=S_k\) for some \(k\). The strict monotonicity of \(S_k\) gives \(Q_t\le1\) pathwise. There are only deterministically finitely many possible births by \(t\); pad the reveal sequence if needed. The centered mark sum has variance at most \({\bf E}Q_t\). Thus
\[
        {\bf E}R_t={\bf E}Q_t,\qquad
        {\bf E}R_t^2\le 2{\bf E}Q_t^2+2{\bf E}Q_t\le4{\bf E}R_t.
\]
Use (6) and Cauchy–Schwarz. At each fixed small positive even time a frog born at level one can first hit the root then with positive probability, so reducing the constant finitely many times proves (1).

The final predictable-intensity identity in fact works for every regular \(d\)-ary tree, replacing \(2^{-k}\) by \(d^{-k}\) and the auxiliary inward-walk down probability by \(d/(d+1)\), without proving the required activation estimate there. In particular root occupation tends to zero iff \({\bf E}R_t\to0\): the lower follows from the same second moment, and the upper from the first-root arrivals convolved with the summable single-walk root return probabilities, plus the initial frog. The same identity cannot identify the binary and ternary activation clocks.
