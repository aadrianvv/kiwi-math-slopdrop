# Positive lamplighter speed strictly below the base percolation threshold

**Research draft, 19 December 2026.** [Benjamini–Lyons–Schramm (1999), Conjecture 1.4, PDF p. 3](https://rdlyons.pages.iu.edu/pdf/perturb.pdf#page=3) ask whether positive simple-random-walk speed on a Cayley graph is always preserved on its infinite Bernoulli bond-percolation clusters. [Chen–Peres (2004), Theorem 3.2 and Lemma 3.5, PDF pp. 9 and 13](https://arxiv.org/pdf/math/0303321#page=9) already prove positive lamplighter speed when the ordinary percolation cluster of the base at that **same** parameter is transient, and make the underlying projection comparison. Their separate [overview, p. 41](https://dmtcs.episciences.org/articles/3340/download#page=3) explicitly singles out the remaining question for **all** supercritical parameters even on lamplighter groups. We prove an explicit interval on the other side of their base threshold, not all supercritical parameters. The improvement uses seven-edge routes involving lamp flips, not horizontal percolation at the original density.

Use the standard switch-or-move Cayley graph of \(\Gamma=\mathbb Z_2\wr\mathbb Z^d\), \(d\ge3\). A vertex is \((x,\eta)\), where \(x\in\mathbb Z^d\) and \(\eta\) is a finite subset of \(\mathbb Z^d\). There are \(2d\) edges moving \(x\) by a coordinate unit vector without changing \(\eta\), and one edge toggling the lamp at \(x\) without moving. There are no additional generators. Let \(p_b=p_c^{\rm bond}(\mathbb Z^d)\), and for \(0<p<1\) set
\[
 a_d(p)=\frac{p(1-p^5)^{2d-1}}{1-p+p(1-p^5)^{2d-1}},\qquad
 q_d(p)=p+(1-p)p^5 a_d(p)^2.
 \tag{1}
\]

**Theorem.** If \(q_d(p)>p_b\), then ordinary simple random walk on the almost surely unique infinite cluster of \(p\)-bond percolation on \(\Gamma\) has strictly positive speed, measured even in the ambient Cayley metric. Its base projection visits every fixed site only finitely often almost surely, and the final lamp configuration defines a nontrivial quenched boundary. In particular there is \(\varepsilon_d>0\) such that these assertions hold for every \(p\in(p_b-\varepsilon_d,1)\); the subinterval below \(p_b\) is the new part of the positive-speed conclusion. No sharp lower endpoint, general generating set, or all-supercritical claim is made.

## 1. A finite detour gives independent domination beyond \(p\)

Fix a lamp pattern \(\eta\) and call the set \(\{(x,\eta):x\in\mathbb Z^d\}\) its horizontal layer. For a base edge \(e=\{u,v\}\), in addition to the direct horizontal bond use the route
\[
 (u,\eta),\ (u,\eta\triangle\{u\}),\
 (v,\eta\triangle\{u\}),\ (v,\eta\triangle\{u,v\}),\
 (u,\eta\triangle\{u,v\}),\ (u,\eta\triangle\{v\}),\
 (v,\eta\triangle\{v\}),\ (v,\eta).
 \tag{2}
\]
It uses only the prescribed generators. Declare the virtual horizontal bond present if the direct bond is open or all seven route bonds are open. Fixing the layer, the first and last bonds of route (2) are the two switches out of the original layer at \(u,v\). They may be reused at the same endpoint by other routes. Its five interior bonds are not reused by any other base edge: an interior horizontal bond has projection \(e\), and an interior switch involves a pair of different edited lamp sites exactly \(\{u,v\}\). They are also disjoint from all direct bonds and all layer switches. Thus the virtual-bond field in a fixed layer is
\[
 X_e\ \vee\ (\sigma_u\sigma_v Z_e),
 \tag{3}
\]
where the direct bits \(X_e\), switch bits \(\sigma_u\), and five-bond tests \(Z_e\) are independent families of independent bits with probabilities \(p,p,p^5\), respectively. No independence between different layers is asserted or used.

Enumerate the base bonds. When testing \(e=\{u,v\}\) condition on any earlier virtual-bond outcomes and also, for this calculation, on every switch bit other than \(\sigma_u,\sigma_v\). No earlier bond touches both endpoints. Conditional likelihood for previously tested edges incident to one endpoint depends on that endpoint's switch alone. An open-edge observation can only increase the posterior odds of its switch being on. A closed observation multiplies those odds by either 1 or \(1-p^5\), according as the other endpoint's switch is off or on. At most \(2d-1\) earlier bonds touch each endpoint. Consequently the two switch posteriors factor and each is at least \(a_d(p)\). The direct and interior bits of the tested edge are still fresh. After removing the additional conditioning, its conditional probability of virtual openness is at least \(q_d(p)\). The usual successive-uniform construction gives stochastic domination of iid bond percolation of density \(q_d(p)\) on the layer.

By [Grimmett–Kesten–Zhang (1993), Theorem 1 and the higher-dimensional consequence](https://www.statslab.cam.ac.uk/~grg1000/papers/ptrf96-33.pdf), when \(q_d(p)>p_b\) a transient iid infinite cluster in the virtual graph occurs with positive probability at the origin. Rayleigh monotonicity makes the origin's own virtual component transient on this event. Each virtual bond is realized by an open path of the original lamplighter graph, so that component lies in an original infinite cluster. The lamplighter group is amenable (it is locally-finite-by-abelian), and the [Burton–Keane uniqueness theorem, e.g. Lyons–Peres, Theorem 7.6](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf#page=248) gives uniqueness of the original infinite component. Since (1) is continuous and \(q_d(p_b)>p_b\), the strict interval and existence in the theorem follow. We next prove why this transient horizontal **subnetwork** forces transience of the projection of the walk that also uses the switches.

## 2. Compare the full and virtual walks on the augmented state space

Write \(\Omega\) for the Bernoulli edge space, \(\pi:\Gamma\to\mathbb Z^d\) for base projection, and \(g\omega\) for left translation of the environment. The right actions
\[
 T_g(\omega,z)=(g^{-1}\omega,z+\pi(g))
\]
preserve the product of \(\mathbb P_p\) with counting measure in \(z\). Restrict this measure to states with the identity in the unique original infinite component; denote the restriction by \(\mu\). This is a sigma-finite space; its single-base fibers have finite positive mass. Let \(P\) try each of the \(2d+1\) generators with probability \(1/(2d+2)\) and otherwise hold, also holding on closed edges, and update by \(T_s\) on successful moves. On this space \(P\) is reversible with respect to \(\mu\). It is the usual delayed walk in the rooted environment with its base location retained. Let \(V\) use the same probabilities for horizontal generators but accept virtual bonds and never switch. Reversal of (2) realizes the same virtual edge in the opposite direction; it follows that \(V\) also preserves the restricted space and is reversible. On a virtual walk all absolute lamp states remain fixed.

For their nonnegative forms \(\mathcal E_P(f)=\langle f,(I-P)f\rangle_\mu\) and \(\mathcal E_V\) one has
\[
 \mathcal E_V(f)\le C_d\mathcal E_P(f).
 \tag{4}
\]
Indeed for a virtual move use the direct edge if open and otherwise (2); telescope the difference of \(f\), and bound its square by the route length times the sum of squared step differences. For any one of the finitely many directed generator/route/step choices, change variables by the fixed prefix \(T_g\). It preserves the unrestricted product measure. Its actual domain is inside the original infinite component and its next edge is open, as the whole used route is open. The resulting integral is bounded by the unrestricted integral over original infinite-component states with that next generator open. Summing the finitely many choices proves (4) with finite deterministic \(C_d\ge1\). This argument does not assume the virtual paths in different layers are independent.

Let \(B\) be the states at \(z=0\) where the empty horizontal layer of the rooted environment has finite virtual return Green function at the origin, at most \(M\), and the origin is in an infinite virtual component. For some finite \(M\), \(\mu(B)>0\) by §1. The Green function here uses delay \(1/(2d+2)\) per accepted direction; on the component its bounded holding factors preserve Green finiteness. Along the virtual walk a return to base coordinate zero from \(B\) returns to its original **group element**, because there was no change of absolute lamps. Therefore
\[
 \sum_{n\ge0}\langle {\bf1}_B,V^n{\bf1}_B\rangle_\mu
 \le M\mu(B).
\]
For \(0<r<1\), (4) and \(C_d\ge1\) give \(I-rP\ge C_d^{-1}(I-rV)\) as forms. Invert the positive operators, test against \({\bf1}_B\), expand into convergent resolvent series, and let \(r\uparrow1\) by nonnegativity of the transition terms. This gives
\[
 \sum_{n\ge0}\langle {\bf1}_B,P^n{\bf1}_B\rangle_\mu
 \le C_d M\mu(B)<\infty .
 \tag{5}
\]
In particular, for almost every starting state in \(B\), the full walk visits \(B\) only finitely often. To promote this conclusion to every single-base fiber needs a separate step, since a whole fiber need not have finite mean Green function.

## 3. Propagate from \(B\) to each whole fiber

First, every positive-measure set in the restricted space has full saturation under open finite paths, up to null sets. An open-path-invariant indicator \(b\) on the restricted space extends to the unrestricted space by evaluating \(b(T_g(\omega,z))\) for any \(g\) in the unique infinite component of \(\omega\). Connectivity makes this independent of \(g\); an enumeration makes the extension measurable. Under \(T_s\) the choice of \(g\) is reindexed by \(s^{-1}g\), so the extension is invariant under every \(T_s\). In each fiber \(z\), the lamp subgroup \(\ker\pi\) acts ergodically on the iid edge environment: a sequence of its elements escaping every finite set translates every finite edge set off every fixed finite edge set eventually, proving mixing on cylinders. Thus the extension is constant almost surely in each fiber; horizontal translations make the constants equal. Countability allows all null sets to be made invariant. Apply this to the open-path saturation indicator.

The probability of infinitely many visits to \(B\) is a nonnegative \(P\)-harmonic function and vanishes on \(B\) almost everywhere by (5); since every allowed one-step probability is positive, it vanishes on its whole open-path saturation. Thus \(B\) is visited finitely almost surely for \(\mu\)-almost every starting state. Fix a fiber \(A=\{z=z_0\}\) in the restricted space and put
\[
 A_k=\{m\in A:\mathbb P_m(\text{hit }B\text{ by time }k)\ge1/k\}.
\]
The sets increase to full \(\mu\)-measure in \(A\), since a finite open route to \(B\) is available almost everywhere. Each \(A_k\) is itself visited only finitely often: if visited infinitely, select visits at least \(k+1\) steps apart, and successive conditional trials from those stopping times have success probability at least \(1/k\), forcing infinitely many visits to \(B\).

For completeness, write \(R_A\) for the substochastic first strictly positive return kernel to \(A\). It is reversible on the finite restricted measure \(\mu|_A\), by reversing each path from \(A\) to \(A\) with its interior off \(A\), and therefore \((\mu|_A)R_A^j\le\mu|_A\). Start from \(\mu|_A/\mu(A)\). The probability of infinitely many returns to \(A\), with eventually no \(A_k\) visit, is at most \(\mu(A\setminus A_k)/\mu(A)\): at the \(j\)-th return the probability of landing in \(A\setminus A_k\) is bounded by this ratio, and Fatou's lemma applies as \(j\to\infty\). Let \(k\to\infty\). The walk therefore visits \(A\) finitely almost surely for \(\mu|_A\)-almost every start. The corresponding nonnegative harmonic probability of infinitely many visits to \(A\) vanishes everywhere up to a null set by the same saturation argument. Doing this for countably many base fibers proves the claimed projection transience for almost every environment and all starting vertices of its infinite component, by translating the rooted conclusion to each vertex. Erasing holding steps gives the same conclusion for ordinary simple random walk.

## 4. The resulting quenched boundary is nontrivial

Projection transience means each lamp is modified finitely often, so the final lamp configuration exists coordinate by coordinate from every vertex of the infinite component. For a fixed environment and a fixed site \(x\), the probability that its final lamp is on is a bounded harmonic function \(h_{x,\omega}\) on this component. If all these functions are constant, martingale convergence along the walk makes each constant 0 or 1. The event that they are all constant is measurable and group-invariant: translations permute sites or flip the prescribed lamp values, and the infinite component is unique. By iid ergodicity its probability is zero or one.

If its probability were one, let \(b_x(\omega)\) be the common deterministic final value at \(x\), independent of the starting vertex in the infinite component. It is invariant under the infinite subgroup of lamp configurations which do not flip \(x\). The same iid mixing argument as in §3 makes \(b_x\) almost surely constant as a function of \(\omega\). But translating the environment by the single lamp flip at \(x\) complements \(b_x\) and preserves its law, a contradiction. Thus almost surely some \(h_{x,\omega}\) is nonconstant.

Finally, [BLS Lemmas 4.2 and 4.6, PDF pp. 16 and 19](https://rdlyons.pages.iu.edu/pdf/perturb.pdf#page=19) give existence of speed and the equivalence between zero speed in the ambient graph and absence of nonconstant bounded harmonic functions for this invariant percolation on a unimodular Cayley graph. Speed is a characteristic of each cluster for the stationary delayed walk, and by uniqueness and iid ergodicity it is a deterministic constant on the infinite cluster. A zero constant (and speed zero on all finite clusters) would contradict the preceding paragraph. Therefore it is positive, and deleting holding steps preserves its positivity for ordinary simple random walk. The same bound in the intrinsic metric follows immediately by distance comparison.

## Independent overlapping work and exact novelty

Siyuan Li, [*Speed on Bernoulli percolation clusters of linear and virtually nilpotent-by-abelian groups*](https://hexagonmath.org/pdf/2612.04648v1), December 20, 2026, proves the full positive-speed result for linear groups, including the lamplighter group. Our exact draft versions were committed on December 19 at 15:57:58 UTC (ff5781dceccc8880356f1d7ab0b3132386072e96); this does not establish first public accessibility. We retain the independent proof and focus on distinct normalized annealed marker escape monotonicity/right continuity, the marker dichotomy and explicit detour/projection arguments, not a claim to the current frontier speed threshold.
