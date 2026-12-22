# Georgakopoulos's two-time Naïm kernel need not converge

**Theorem.** There is a connected, locally finite, simple unweighted planar transient graph \(G\) with root \(o\) such that, for independent discrete-time simple random walks \(X,Y\) from \(o\), with probability at least \(1/2\),
\[
 \liminf_{s,t\to\infty}\Theta(X_s,Y_t)<\infty,\qquad
 \limsup_{s,t\to\infty}\Theta(X_s,Y_t)=+\infty .
\]
The two walks in this event escape on opposite rails, representing distinct atoms of the harmonic/Poisson boundary. The kernel is \(\Theta(x,y)=g(x,y)/(g(o,x)g(o,y))\) for the symmetric Green function \(g(x,y)=\sum_{j\ge0}P^j(x,y)/\deg(y)\). The original published convention differs by the constant \(1/\deg(o)\). This answers negatively the **independent two-time** assertion in [Georgakopoulos, *Group-Walk Random Graphs*, Problem 4.1, arXiv p.7, May 2015](https://arxiv.org/pdf/1506.02697#page=7), retained in [the Cambridge chapter, published 2017, p.197](https://doi.org/10.1017/9781316576571.009). The v1 display uses \(G(o,x)\) in place of its second target factor \(G(o,y)\); the version of record (p.196) uses \(G(x,o)G(o,y)\), equivalently the normalization here. [Warwick 2015 Question 8](https://warwick.ac.uk/fac/sci/maths/research/events/2014-15/nonsymposium/random/Openprobs.pdf#page=5) instead uses the equal-time pair \(X_t,Y_t\), which is **not** answered by this construction. No failure for a nonatomic boundary alone is claimed.

## 1. Two rails, with finite cross paths inside long teeth

Use two infinite rails, with gates \(A_k,B_k\) at level \(k\ge0\), sharing \(A_0=B_0=o\). Between successive gates \(k,k+1\) use conductance \(c_k=2^k\). At each gate \(k\ge1\) attach a tooth (path) of \(L_k\) edges, each of conductance \(c_k\); its depth-\(i\) vertex is \(A_{k,i}\) or \(B_{k,i}\), with depth zero the gate. Join their two tips at level \(k\) by a new path of \(\ell_k\) ordinary unit edges. Choose, for \(k\ge1\),
\[
 \ell_k=\max\{2,\lceil k(\log(k+e))^2\rceil\},
 \qquad L_k=\ell_k^2,\qquad a_k=1/\ell_k .
\]
Every conductance \(c_k\) is realized by \(2c_k\) disjoint length-two unit paths in parallel, with distinct new relay vertices, rather than a multiple edge. This makes the whole graph simple and locally finite. It is planar: draw the rails vertically with the teeth and cross path as a rung at each level, then lay the finitely many parallel short paths inside narrow bands of their respective edges. For electrical computation each such band traces exactly to conductance \(c_k\). Transience already holds on one rail since its series resistance to infinity is finite; reinserting the other edges cannot increase that resistance.

For every tooth vertex (including its gate), exactly
\[
 g(o,A_{k,i})=g(o,B_{k,i})=2^{-k},\qquad g(o,o)=1.                          \tag{1}
\]
To see this, ground both gates at a finite level \(M+1\) with all level-\(\le M\) rungs retained; take a unit source at \(o\). In the finite circuit the rail-exchange symmetry makes matching tip voltages equal. Each cross path and both teeth at that level then carry no current. Each rail carries \(1/2\) of the current; the rail drop from level \(k\) to the ground is \((1/2)\sum_{j=k}^M c_j^{-1}\). Increasing \(M\) gives the actual Green voltages (the killed domains exhaust the graph), proving (1).

## 2. Bounded gate-to-gate kernel and arbitrarily high tooth spikes

Write \(g^o\) for the Green function killed at \(o\). First hitting decomposition and reversibility give
\[
 \Theta(x,y)=1+\frac{g^o(x,y)}{g(o,x)g(o,y)}\qquad(x,y\ne o).                \tag{2}
\]
For \(x=A_k,y=B_l\), trace each rung as a series path from gate to gate, of conductance \(d_k=(2L_k/c_k+\ell_k)^{-1}\le a_k\). To bound the off-diagonal Green, first put a finite grounded upper endpoint as above as well as ground at \(o\). On the two rails the symmetric sector has the Laplacian of just one Dirichlet rail, with inverse \(K\). The antisymmetric sector has in addition killing \(2d_j\) at level \(j\), with inverse \(K'\). It follows by using the orthonormal symmetric and antisymmetric sectors that the cross-rail Green is \(\tfrac12(K-K')(k,l)\). Both kernels are nonnegative, \(K'\le K\) entrywise (additional killing), and the resolvent identity \(K-K'=K\,\mathrm{diag}(2d)\,K'\) gives
\[
 0\le g^o(A_k,B_l)\le \sum_{j\ge1}d_j K(k,j)K(j,l).
\]
Here one can pass to the actual infinite network after applying the estimate on finite intervals. A single rail Green is bounded above by its Green with reflection at \(0\) instead of killing there, and no finite killing at the far end. This is \(2^{\,1-\max(k,l)}\): a unit source at level \(k\) sends no current left of \(k\), and the voltage to the right is the remaining resistance to infinity. Thus (1)–(2) imply the uniform gate bound
\[
                     \Theta(A_k,B_l)\le 1+4\sum_{j\ge1}a_j<\infty.         \tag{3}
\]

In contrast, kill at both gates \(A_k,B_k\) and restrict to the level-\(k\) rung. For \(i,j\ge1\), the points \(A_{k,i}\), \(B_{k,j}\) are at resistance-coordinate distances \(i/c_k\), \(j/c_k\) from the respective ends. On the series path, the Dirichlet Green between these two positions is
\[
 \frac{(i/c_k)(j/c_k)}{2L_k/c_k+\ell_k}.
\]
Indeed the Green is linear in resistance coordinates to either side of the source and has unit derivative jump in current, which gives this usual grounded-interval Green formula. Killing only removes path contributions to the Green. Together with (1), this gives
\[
       \Theta(A_{k,i},B_{k,j})\ge\frac{ij}{2L_k/c_k+\ell_k}
                               \ge\frac{ij}{2\ell_k}                      \tag{4}
\]
for all sufficiently large \(k\), since \(2L_k/c_k=o(\ell_k)\).

## 3. Opposite eventual rails and independent excursion marks

Actual walks enter bridge interiors only finitely often almost surely. Indeed, the expected number of traversals from a tip \(z=A_{k,L_k}\) into its cross-path neighbor is the expected occupation at \(z\) divided by \(\deg(z)\), which is \(g(o,z)=2^{-k}\) by (1). The same holds for the other tip, and the sum over levels is finite. Each entered finite cross path is left almost surely. Visits to \(o\) are also finite by transience. It follows that the walk eventually stays on one of the rails with its teeth and relays. Symmetry gives probability \(1/2\) to each eventual label, independently for \(X\) and \(Y\). On any fixed label a transient walk hits every sufficiently high gate on that rail, since removing any gate separates its past from all higher levels once bridge entries cease, and the prefix of levels up to any bound is finite. For any bounded harmonic function \(h\), the martingale \(h(X_t)\) converges and this gate subsequence forces a deterministic limit for each rail. The two labels are distinct because \(h(x)=\Pr_x(\text{eventual label } A)\) has martingale terminal value the indicator of \(A\). Thus the Poisson boundary here consists of two atoms; by the usual countable Martin convergence the gate subsequences also determine the respective two sampled Martin endpoints.

Consider the reference walk on a single rail and its teeth with all bridges absent, reflected at the finite end \(o\). On the macro vertices, ignoring returns along a relay until the next different macro vertex, the walk moves with probabilities proportional to the stated conductances. This holds since each independent piece selected among the relay paths succeeds with probability \(1/2\) in reaching its far endpoint. If tooth excursions are additionally ignored, the rail moves up with probability \(2/3\), down with \(1/3\) away from \(o\). Consequently the reference walk almost surely reaches all high gates even from an arbitrary initial point, and each individual finite tooth excursion ends almost surely.

After the first arrival at gate \(k\), record \(D_k=0\) unless the first different macro-vertex is its tooth of depth one. In the latter case record the maximum depth of this first tooth excursion before returning to gate \(k\). The chance of making the tooth choice is \(2/5\). For \(1\le i\le L_k\), the gambler's-ruin probability of reaching depth \(i\) from depth one before zero is \(1/i\). Hence for the reference walk
\[
 \Pr(D_k\ge i)=\frac{2}{5i},\qquad
 \Pr(D_k=i)=\frac{2}{5i(i+1)}\quad(1\le i<L_k).                              \tag{5}
\]
The mark is completed no later than first arrival at gate \(k+1\): if the first move is upwards, it is zero at that arrival; if it is downwards, it is already zero; if it is a tooth excursion, that excursion returns before the next gate can be hit. Therefore marks at all sufficiently high successive levels are independent by strong Markov at successive first arrivals. Starting two independent reference walks on opposite rails gives independent pairs of marks as well.

Fix \(w_k=\sqrt{\log\log(k+e^e)}\to\infty\), \(r_k=\lceil w_k\ell_k\rceil\), so \(r_k<L_k\) for large \(k\). For those \(k\), using (5) with the disjoint possibilities \(D^X_k=i\) and threshold \(\lceil r_k/i\rceil\) on the other mark, gives
\[
 \Pr(D^X_kD^Y_k\ge r_k)
 \ \ge \sum_{i=1}^{r_k}\frac{2}{5i(i+1)}\,
                 \frac{2}{5\lceil r_k/i\rceil}
 \ \ge c\,\frac{\log r_k}{r_k}.
\]
The last series diverges by comparison to \(1/[k\log k\sqrt{\log\log k}]\). These events are independent across the high levels, so infinitely many occur almost surely in the paired reference law.

## 4. Transfer to actual walks and time scope

At any deterministic cut times \(s_0,t_0\) at which the two walks occupy opposite rails (possibly at relays or tooth sites), restrict their respective futures to never hit \(o\) or any cross-path interior. This pair of restricted laws is absolutely continuous with respect to the pair of independent reflected reference laws from the same vertices. For finite cylinders, along paths avoiding those forbidden vertices all actual transition factors equal the reference transition factors except at tips, where the factors for staying in the reference subgraph are smaller by \(\deg_{\rm ref}(z)/\deg(z)\). This proves domination for finite cylinders intersected with avoidance until any sufficiently large time, then for the restriction to never entering the forbidden set, by monotone limits and the extension of a measure inequality from cylinders. In particular any reference null event remains null on the restricted pair of futures. The countable union over deterministic cut times and starting vertices covers the event of distinct eventual labels proved above.

Consequently, almost surely on that event, infinitely many \(k\) have both maxima in (5) actually realized on their respective teeth with product at least \(r_k\). The two realization times may differ. Both go to infinity with \(k\), and by (4) the kernel at the paired times is at least \(w_k/2\). Meanwhile taking the first arrival times at arbitrarily high opposite gates gives a sequence of pairs obeying (3). This proves nonconvergence even in the extended-real sense. In the notation of Problem 4.2, choosing the two rail boundary atoms also makes \(\mu_{X_s}(\{A\})\mu_{Y_t}(\{B\})\to1\) on the oriented \(A,B\) event, so that multiplying by the stated conditioning factors does not restore its raw double-time limit as written.

[The earlier same-project positive result for sampled last exits and raw two-time lower limit](georgakopoulos-naim-kernel-last-exits-and-exact-liminf.md) is compatible with this counterexample: its finite-density upper direction was left open, and (3) and (4) isolate the failure of that direction. This counterexample does not contradict Silverstein's averaged boundary formula or previously established fine/conditional convergence. Targeted searches located the exact old question and the interlacement formulas, but no earlier construction with this two-time failure.
