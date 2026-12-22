# Georgakopoulos's equal-time Naïm kernel also fails to converge

**Theorem.** There is a connected, locally finite, simple unweighted planar transient graph with root \(o\) on which two independent discrete-time simple random walks \(X,Y\) from \(o\) have, almost surely on the event of opposite eventual rails (which has probability \(1/2\)),
\[
 \liminf_{t\to\infty}\Theta(X_t,Y_t)<\infty,\qquad
 \limsup_{t\to\infty}\Theta(X_t,Y_t)=+\infty .
\]
Here \(g(x,y)=\deg(y)^{-1}\sum_{n\ge0}P^n(x,y)\), and \(\Theta(x,y)=g(x,y)/(g(o,x)g(o,y))\). In fact both assertions hold along the same deterministic sequence of times. The opposite rails give distinct atoms of the harmonic/Poisson boundary. The ratio \(F(X_t,Y_t)/(F(X_t,o)F(o,Y_t))\) in [Georgakopoulos, Warwick May 2015, Question 8](https://warwick.ac.uk/fac/sci/maths/research/events/2014-15/nonsymposium/random/Openprobs.pdf#page=5) equals \(g(o,o)\Theta(X_t,Y_t)\). Thus this answers that equal-clock question, not just [Problem 4.1 in the 2015 preprint / 2017 Cambridge chapter](https://doi.org/10.1017/9781316576571.009) with two independent time indices, already refuted by the simpler [tooth counterexample](georgakopoulos-naim-kernel-double-time-counterexample.md). It does not assert a counterexample supported on a purely nonatomic boundary or bounded-degree graphs. The two independent walks use no alterations of their clocks.

## 1. Network and finite holding pockets

Use two symmetric rails with common origin \(o=A_0=B_0\). On rail \(A\), stage \(k\) has entry \(S_k\), gate \(A_k\), and a tooth of length \(L_k\) from gate \(A_k\). The other rail has entry \(S'_k\), gate \(B_k\), and the mirrored tooth. Use the same sequences on both rails. Put
\[
 \ell_k=\max\{2,\lceil k(\log(k+e))^2\rceil\},\quad
 J_k=\lceil 2\log_2\ell_k\rceil+2,\quad L_k=4^{J_k}+1 .
\]
The two depth-\(L_k\) tips at level \(k\) are joined by a unit-edge path of length \(\ell_k\). The adjacent edges \(A_{k-1}S_k\) and \(S_kA_k\) each have conductance \(W_k\); every tooth edge has conductance \(C_k=W_{k+1}\). At depth \(i_j=4^j\), for \(1\le j\le J_k\), attach one tap to \(S_k\) of conductance \(w_{k,j}=W_k2^{-j}\). Choose the integers \(W_k\) recursively to be multiples of \(2^{J_k}\), at least doubling and sufficiently large to ensure
\[
 4W_k2^{J_k}/C_k\le 1/2,\qquad 2L_k/C_k\le\ell_k .
\]
Each marked site has a new pendant pocket whose center is joined to it by conductance \(4C_k\); at the center attach \(M_k\) fresh leaves of unit weight. The finite \(M_k\) will be chosen below. All positive integer conductances outside the bridge and the pocket leaves are realized by twice that many parallel paths of length two, with distinct private internal relay vertices and unit edges. Thus they have the stated trace conductances. The resulting graph itself is simple, locally finite and unweighted. It is planar: draw two vertical rails and a rung in a separate horizontal strip for every level; the taps at each entry form a fan below its own half of the rung and the pendant pockets can be tucked above it. Replace every weighted bond by parallel short paths in a narrow edge strip. One rail without teeth has finite series resistance, so the resulting graph is transient.

Delete all bridge interiors and edges for a reference single-rail walk, reflected at \(o\). Choose integers \(t_k\) increasing to infinity, recursively in \(k\), with \(t_k\ge 10\). For all possible starts in the finite prefix formed by \(o\) and the stages up to \(k-1\), require that the reference walk hit \(S_k\) by time \(\lfloor t_k/2\rfloor\) with probability at least \(1-2^{-k}\). This is possible uniformly on the finite prefix: the appropriate stopped network is finite with the single reachable target \(S_k\), and the hitting law does not depend on the outgoing edges or pockets in stage \(k\). Then choose \(M_k\ge 100(1+t_k)\,4C_k\). From a pocket center, at each step from the center the chance to choose a relay leaving towards the marked tooth vertex is at most \(2(4C_k)/(M_k+2(4C_k))\). A union bound shows that the walker stays among the center and its leaves for \(t_k\) more steps with probability at least \(49/50\). All these choices are deterministic.

## 2. Root potential and a uniform killed-Green lower bound at marked sites

Write \(h(x)=g(o,x)\). Compute first in finite circuits, with both rails grounded at entries \(S_{m+1},S'_{m+1}\), then exhaust. Root injection is one unit, and by exchange symmetry the two tip potentials at each stage are equal, so there is no current in a bridge or in any finite pendant pocket. Each rail carries a net current \(1/2\) through its stages. The left connector from stage \(k-1\) to \(S_k\) has conductance \(W_k\); the whole stage between \(S_k,A_k\) has resistance at most \(1/W_k\) by its direct edge. Thus, for universal constants and preparation independent of the pocket sizes,
\[
 \frac1{2C_k}\le h(A_k)\le\frac{2}{C_k},
 \qquad 0\le h(S_k)-h(A_k)\le\frac1{2W_k}.                                  \tag{1}
\]
The lower bound uses the first downstream connector \(W_{k+1}=C_k\), traversed by all forward current. The maximum principle between \(A_k,S_k\) shows that the current injected into a tap at depth \(4^l\) is nonnegative and at most \(w_{k,l}/(2W_k)=2^{-l-1}\). For a point at depth \(i\), its voltage increase from \(A_k\) is the sum of injected currents weighted by \(\min(i,4^l)/C_k\), because the net current on each tooth edge is the sum of the injections above it. Splitting at \(l=j\) therefore gives
\[
 h(A_{k,i_j})\le\frac{2}{C_k}+\frac1{C_k}\sum_{l=1}^{J_k}\min(4^j,4^l)2^{-l-1}
                     \le \frac{c_0\,2^j}{C_k},                             \tag{2}
\]
and the same upper bound with \(j=J_k\) up to a universal factor holds at the tip. Also every tooth voltage is at least \(h(A_k)\). The same estimates hold on rail \(B\). For a pocket vertex the value of \(h\) is exactly the value at its marked site, since exit through that site is certain. The same applies to \(g(x,y)\) when \(x,y\) are in pockets of different rails: first hit their respective attachment sites, using symmetry for the second variable.

Kill the walk at the four terminals \(A_k,B_k,S_k,S'_k\) and restrict to the level-\(k\) rung with its taps terminating at the grounded entries, ignoring pendant pockets by electrical reduction. Without the tap killing, the Dirichlet Green \(G_0\) on the series path (resistance coordinates) between depths \(i_j,i_l\) from the respective ends is
\[
 G_0(A_{k,i_j},B_{k,i_l})
    =\frac{(4^j/C_k)(4^l/C_k)}{2L_k/C_k+\ell_k}
    \ \ge\ \frac{4^{j+l}}{2C_k^2\ell_k}.                                    \tag{3}
\]
The grounded taps add diagonal killing \(D\) of weights \(w_{k,j}\) at the marked sites. For the new Green \(G_D\), positivity and the resolvent identity give \(G_D\ge G_0-G_0DG_0\) entrywise. For any intervening site \(z\), the paths first hitting \(z\) give \(G_0(x,z)G_0(z,y)\le G_0(z,z)G_0(x,y)\). At a marked site of depth \(4^j\), the Dirichlet diagonal is at most \(4^j/C_k\), its resistance to its own gate. Thus the fractional comparison error is at most
\[
   2\sum_{j=1}^{J_k} w_{k,j}4^j/C_k \le 4 W_k2^{J_k}/C_k\le 1/2.
\]
Killing only decreases the full Green. Combining (2)–(3) proves that for any two pocket vertices \(x,y\) of respective marks \(j,l\) at level \(k\) on opposite rails,
\[
                                 \Theta(x,y)\ge c_1 2^{j+l}/\ell_k.        \tag{4}
\]

## 3. Pairs of shallow pockets have uniformly bounded kernel

We give a separate upper bound, since (4) alone does not disprove extended-real convergence. First trace the whole network to its **core terminals**, \(o,S_k,A_k,S'_k,B_k\) for all \(k\). In each rung module the trace can only add conductance edges among its four terminals, and all additive trace conductances are nonnegative by the first-entry formula for a finite Dirichlet trace. The total conductance of the traced edges across rails at stage \(k\) is at most \(1/\ell_k\). Indeed impose potential 1 on the two terminals on one side and 0 on the other two. The minimized energy of the trace equals exactly its total cross conductance. The admissible original potential constant on each side and linear only on the unit bridge has energy \(1/\ell_k\).

Fold both rails onto one for symmetric electrical solutions. This gives a line of alternating entries and gates with interstage conductance \(W_k\), and intrastage conductance between \(S_k,A_k\) in \([W_k,2W_k]\): the lower bound is the direct bond, and the upper bound follows since a stage voltage drop of one induces current at \(S_k\) no larger than the total of its direct bond and taps, \(W_k+\sum_j w_{k,j}\le2W_k\) (maximum principle). For core vertices \(u,v\ne o\), use a unit source at each of \(u,\iota u\), with \(\iota\) the exchange symmetry, so that each rail in the folded equation sees a unit source at its representative and has reflection at the initial endpoint. The original source pair potential at \(v\) is \(g(u,v)+g(\iota u,v)\). The reflected line Green is its resistance from the higher of the two representatives to infinity, hence is at most that from \(v\) to infinity. Root injection in the folded line is half a unit, so this last resistance is \(2h(v)\). Therefore
\[
                                    g(u,v)\le 2h(v)                        \tag{5}
\]
on the core, by the symmetric finite exhaustion and then the limit. The fold also shows \(h(S_k)\ge1/(4W_k)\) and \(h(A_k)\ge1/(2W_{k+1})\).

For opposite core terminals \(u,v\), first kill at \(o\), then decompose at the first core cross edge \(x\to y\). If \(K\) denotes the Green killed on crossing or reaching \(o\), this gives \(g^o(u,v)=\sum_{x\in A,y\in B}K(u,x)c(x,y)g^o(y,v)\). On any finite grounded exhaustion this follows in counting-measure continuous time, for which the Green equals the normalized discrete Green: occupancy at \(x\) times the cross rate \(c(x,y)\) is its first-exit mass. The bounds below are uniform, and the exhaustion limit gives the estimate on the infinite graph. Deleting cross killing and reflecting at \(o\) bounds \(K(u,x)\) by the reflected **one-rail** trace Green, with the original same-rail trace bond weights. These weights are at least the direct conductances \(W_k\) for both stage bonds, so \(K(u,x)\) is at most a constant times \(1/W_k\) for \(u=S_k\) or \(1/W_{k+1}\) for \(u=A_k\). By the lower bounds on \(h\), it is at most \(12h(u)\). Using (5) and the total cross conductance estimate gives
\[
      \sup_{\text{opposite core }u,v} \Theta(u,v)
                    \le \frac1{g(o,o)}+24\sum_{k\ge1}\ell_k^{-1}<\infty.   \tag{6}
\]
Here \(g(u,v)=g^o(u,v)+h(u)h(v)/g(o,o)\) by the first hit of \(o\).

Now take the two depth-4 marked sites \(x,y\) of stage \(k\), on opposite rails. Their pocket vertices have identical kernel values, so it suffices to work on the teeth. Let \(K_k\) be the four terminals of their stage. For \(a\in K_k\) write \(\alpha_x(a)\) for \(P_x(X_{T_{K_k}}=a)\), and similarly \(\alpha_y\). Strong Markov and Green symmetry give
\[
 g(x,y)=g^{K_k}(x,y)+
         \sum_{a,b\in K_k}\alpha_x(a)\alpha_y(b)g(a,b).
\]
The killed first term is at most the no-tap Green on the series path, at most \(16/(C_k^2\ell_k)\). Since \(h(x),h(y)\ge 1/(2C_k)\) this normalized term is \(O(1/\ell_k)\). For the second term define probability weights \(q_x(a)=\alpha_x(a)h(a)/h(x)\) and \(q_y\) similarly, using harmonicity of \(h\) in the finite stage. Contributions of \(a,b\) on opposite rails are bounded by (6). A wrong-rail exit from \(x\) must first reach the far bridge tip. Even if all taps are removed, the no-tap series hitting probability of this before its own gate is at most \(4/(C_k\ell_k)\), by the resistance-coordinate gambler's-ruin formula; the grounded taps can only reduce it. The same holds for \(y\). Any term with \(a\) on the wrong rail for \(x\) can be bounded by (5); after summing over \(b\) its normalized contribution is at most \(2\Pr_x(\mathrm{wrong})/h(x)=O(1/\ell_k)\). Similarly use the symmetric bound when \(b\) is wrong for \(y\). These cases include every same-rail pair of exits. This proves an absolute uniform bound for all the designated pairs of two shallow pockets (constants may depend on the fixed construction).

## 4. Equal deterministic time marks, and transfer to the true walks

Work first with independent bridge-free reference walks on opposite rails, from arbitrary fixed initial vertices and with arbitrary fixed initial offsets of their clocks. For large \(k\) the first arrival at their respective entries \(S_k,S'_k\) exists and occurs before the first arrival at the next entry. The strong Markov property gives a stage mark with probability at least \(c\,2^{-j}\) for each \(1\le j\le J_k\): require the first two subsequent steps to go through a tap relay to depth \(4^j\); then the very next two steps to go through a pocket relay to its center; then require \(t_k\) further steps within the center and its leaves. The first requirement has chance at least \(2^{-j}/6\), since the respective conductance is \(W_k2^{-j}\) against total entry conductance at most \(3W_k\), and a relay forwards with probability \(1/2\). The second has a fixed positive probability since the pocket connection \(4C_k\) exceeds the two hair conductances and tap combined, with the same relay factor. The third has the holding probability of §1. Distinct \(j\) are disjoint choices. The success or failure of this mark is known no later than first arrival at the next entry: a failure of the first prescribed step segments is seen locally, an early exit from the pocket reveals failure at that exit, and a successful hold finishes entirely in the current pocket. Thus the marks are independent at successive large stages on each rail and across the two reference walks.

By the summable entrance estimate of §1, almost surely for each fixed initial vertex and clock offset, eventually the first entrance to stage \(k\) is before absolute time \(t_k-4\). Indeed a fixed start is in the finite prefix for all sufficiently large \(k\), and its finite clock offset is absorbed by the second half of \(t_k\). Therefore if the mark succeeds, the walker is in the selected pocket at **absolute time \(t_k\)**, irrespective of how much earlier it arrived. There is no parity condition: both pocket center and its leaves have the same normalized Green values for the comparisons above.

Write \(w_k=\sqrt{\log\log(k+e^e)}\) and \(m_k=\lceil\log_2(\ell_k w_k)\rceil\). For sufficiently large \(k\), all the \(m_k-1\) choices \(j+l=m_k\) with \(j,l\ge1\) are available. The disjoint alternatives have total mark probability at least \(c(m_k-1)2^{-m_k}\), bounded below by \(c'/(k\log k\sqrt{\log\log k})\). Independence and Borel–Cantelli give infinitely many such successes. At these **equal** times \(t_k\), (4) gives an unbounded kernel subsequence. Both marks being 1 has probability uniformly bounded below and occurs infinitely often by the same independence. These are equal times at which §3 gives the bounded subsequence.

Finally, in the actual graph, the expected number of crossings from a tip into its bridge is the visit Green divided by the tip degree, exactly \(h(\text{tip})\). By (2) and the choices of \(C_k\), these expected numbers are summable over both rails and all \(k\); thus bridges are entered only finitely often almost surely, and each entered finite bridge is eventually exited. The walk also visits \(o\) only finitely often and hence has an eventual rail. By symmetry and independence the two eventual rails are opposite with probability \(1/2\). As in the double-time proof, for any deterministic cut times after which the walks avoid both \(o\) and all bridge interiors, their restricted future law is dominated by that of independent bridge-free reference walks, with the same cut vertices and clock offsets: cylinder likelihoods decrease only by the retention factors at the tips with the extra bridge neighbor. Take limits of finite avoidance and then the countable union of deterministic cuts and states. It follows that both equal-time subsequence conclusions hold almost surely conditional on distinct eventual rails in the actual graph. Each rail label is a Poisson atom by the same bounded-harmonic-value argument as in the two-time proof: every sufficiently high gate along that rail is visited, while a bounded harmonic martingale converges, and its limit separates the labels for the function \(x\mapsto P_x(\mathrm{eventual\ rail}\ A)\).

The novel device is the sampler's sparse depths \(4^j\) with choice weights \(2^{-j}\): their cumulative voltage cost grows only as \(2^j\), leaving the needed gain of order \(2^j\) while the appended finite pockets synchronize observations at the chosen deterministic times without changing electrical voltages. This does not contradict conditional/last-exit limits. No exact earlier equal-clock counterexample was located in the priority searches accompanying the two-time manuscript.
