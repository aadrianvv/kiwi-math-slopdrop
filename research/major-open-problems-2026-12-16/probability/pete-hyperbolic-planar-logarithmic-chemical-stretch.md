# Sharp logarithmic all-pairs chemical stretch above the uniqueness threshold in the hyperbolic plane

## 1. Scope and prior

Gábor Pete's *Probability and Geometry on Groups*, [Question 12.35, (12.43), pp.169–170 of the author's notes](https://math.bme.hu/~gabor/PGG.pdf#page=170), asks about uniform all-pairs conditional chemical stretch for p>p_u and an exponent strictly below 1 as p decreases to p_u. This is already Question 12.28 in the [January 2013 version](https://www.yumpu.com/en/document/view/7453492/my-notes-on-probability-and-geometry-on-groups). Here we resolve this for the nonamenable planar-map class with a *sharp logarithmic* bound. The general transitive-graph question remains open. This is the same named-question package as the triangular-site result, but with a different model and proof.

Let M be a connected, locally finite, nonamenable, quasi-transitive, simply connected planar map with locally finite dual M*, in the exact sense of [Hutchcroft, §6, pp.28–29](https://arxiv.org/pdf/1904.05804#page=29). In particular this covers the regular hyperbolic tessellations. Use Bernoulli **bond** percolation. Write D_p(x,y)=infinity if disconnected and otherwise for shortest open-path length, d_M for graph distance, and ε=p−p_u(M). For 1≤m≤infinity put

    K_m(p)=sup_{x≠y} E_p[D_p(x,y)∧m | D_p(x,y)<∞]/d_M(x,y).

There are graph-dependent positive constants c,C,ε₀ such that for every 0≤ε≤ε₀ and all m≥1,

    c[1+log min(m,1/ε)] ≤ K_m(p) ≤ C[1+log min(m,1/ε)] .    (1)

Here 1/0=infinity. In particular K_∞(p) is finite for every p>p_u and diverges exactly in order log(1/(p−p_u)); no leading multiplicative constant is asserted. Both finite and infinite clusters are in the conditioning. The near-side regime p>p_u is the new statement: [Hutchcroft's Theorem 6.1 and (6.3)](https://arxiv.org/pdf/1904.05804#page=29) already settle the *endpoint* Exercise 12.68, with an n^(-1) supremum of adjacent conditional tails at exactly p_u; equation (6.2) records off-endpoint fixed-parameter exponential adjacent tails. We use these facts as prior and do not claim those endpoints or tails afresh. The all-pairs upper bound below needs a version of the adjacent estimate stable under opening arbitrary deterministic sets of primal edges; an unmodified adjacent bound alone cannot be concatenated when intermediate vertices are disconnected.

## 2. Dual facts and deterministic deletion-stable local bound

[Benjamini–Schramm's duality, as stated in Hutchcroft (6.1)](https://arxiv.org/pdf/1904.05804#page=29), gives

    0<p_c(M)<p_u(M)<1,   p_u(M)=1−p_c(M*).

There is an almost surely unique infinite primal cluster at p≥p_u; see also Hutchcroft Remark 6.2 for equality. The dual at q≤q_c=p_c(M*) has only finite clusters almost surely. M* is quasi-transitive with bounded degree (there are finitely many face orbits, by incidence with the finitely many vertex representatives). It is rough-isometric to M: choose an incident face per vertex and an incident vertex per face. Images of neighboring vertices can be joined in the dual through the bounded sequences of incident faces at the edge's endpoints; images of neighboring faces connect through their bounded face boundaries. Both compositions move an input a bounded distance. Thus M* is nonamenable and Gromov hyperbolic, by the hyperbolicity of this map class cited at the start of Hutchcroft §6. The mean-field [Hutchcroft, *Percolation on hyperbolic graphs*, Corollary 1.5 (1.1),(1.4)](https://arxiv.org/pdf/1804.10191#page=4) is for the quasi-transitive class. Uniformly in the dual root f, it gives for q_c−ε₀≤q≤q_c

    P_q(|C_f^*|≥n) ≤ C n^(−1/2),    E_q|C_f^*| ≤ C/(q_c−q) if q<q_c.  (2)

The first bound below critical follows by domination by the critical law; uniformity follows from the finite number of orbits. For q farther below critical one may use monotonicity and a fixed q<q_c.

Fix any deterministic set F of edges forced open in the primal, and leave all other primal edges independent of probability p. Equivalently, on the dual delete F* deterministically and use independent q=1−p elsewhere. All dual clusters are still finite. For any distinct adjacent vertices u,v, choose a particular primal edge e between them. If e is open or forced open, D(u,v)=1. Otherwise remove the corresponding open e* provisionally and let A,B be the two finite dual components rooted at its endpoints. If a simple primal path from u to v exists, that path together with e makes a Jordan curve. Its dual cut includes e* and none of its other dual-open edges, so A and B are distinct and one lies entirely inside the curve. Since the entire bounded side contains a finite set of faces, its dual edge boundary has size at least h min(|A|,|B|), with a positive Cheeger constant h of the *ambient* dual. The boundary edges cross the curve only at its edges, giving D+1 ≥ h min(|A|,|B|).

Conversely, if A and B are distinct then all dual boundary edges of either set are closed except e*. The crossed primal edges form a finite even subgraph: at any primal vertex the cyclic sequence of incident faces has an even number of transitions into or out of the selected face set. Every edge in a finite even graph lies on a cycle, so deleting e from a cycle in this subgraph through e leaves an open u-to-v path. The smaller of the two boundaries has size at most Δ* min(|A|,|B|), where Δ* is the ambient dual maximum degree. Therefore on finite connection with e closed,

    h min(|A|,|B|)−1 ≤ D(u,v) ≤ Δ* min(|A|,|B|).              (3)

If e* is a loop the distinct-components case cannot occur, and e closed cannot yield a connecting primal path by the first direction. Parallel primal edges cause no change; a direct alternative open edge just gives D=1. These facts apply verbatim with deterministic deleted dual edges, and use no symmetry of the modified network.

Let Z_F(e)=D(u,v) on finite connection in the forced configuration, and 0 otherwise. For t≥2, (3) means that Z_F(e)≥t requires two distinct dual clusters of size ≥ceil(t/Δ*) in the model with e* and F* absent. Take disjoint connected witnesses for these two increasing size events and apply BK on the remaining product edges. Each marginal is at most the ordinary size probability in (2). Thus uniformly over F and e,

    P_p(Z_F(e)≥t) ≤ C min(t^(−1), ε^(−2)t^(−2)),              (4)

where the second term is simply omitted at ε=0. Summing this tail to m gives

    E_p[Z_F(e)∧m] ≤ C[1+log min(m,1/ε)]                       (5)

uniformly for m≥1 and small ε≥0. Indeed use the harmonic estimate up to ε^(−2), and the quadratic bound above it; log min(m,ε^(−2)) is at most twice log min(m,ε^(−1)).

## 3. Delete a temporary geodesic, one edge at a time

Fix x≠y and a deterministic simple ambient geodesic γ=(e₁,...,e_r), r=d_M(x,y). For j=0,...,r, let ω_j be the original configuration ω with just e_{j+1},...,e_r forced open. Thus γ is a path in ω₀ and ω_r=ω. On the event that x↔y in the original configuration we maintain a simple open x-to-y path P_j in ω_j. Start at γ. When restoring e_j to its original state, keep the current path if e_j remains open or if the path does not use it. If e_j closes and is used, its two endpoints are still connected in ω_j: follow the two unchanged portions of the current path to x and y, with any original open x-to-y path between them. Replace e_j by a shortest connecting detour in ω_j and erase loops. The length increases by at most Z_{F_j}(e_j), where F_j={e_{j+1},...,e_r} is a deterministic set, irrespective of how the path was selected. Consequently on original connection,

    D_p(x,y) ≤ r+Σ_{j=1}^r Z_{F_j}(e_j).

The nonnegative truncated version is bounded by r+Σ_j (Z_{F_j}(e_j)∧m). Multiplying by the connection indicator and taking expectations, the right side is bounded by its unconditional expectation, to which (5) applies term by term. No adaptive conditioning of the remaining dual edge states is needed.

Finally P_p(x↔y) is uniformly bounded below for p≥p_u: choose p₀ strictly between p_c(M) and p_u. Each vertex's probability of lying in an infinite cluster at p₀ is uniformly positive by finite energy and the finitely many vertex orbits. At p≥p_u, Harris gives the product lower bound for both endpoints in its unique infinite cluster. Dividing by r and this connection probability yields the upper bound of (1). For ε beyond ε₀, all the same local bounds at q≤q_c−ε₀ apply by monotonicity to the two **dual size** marginals, and prove finiteness of K_∞(p) as well.

## 4. Lower bound: thin a protected dual bridge

For finitely many representative primal edges e with distinct endpoints, let D_e be the adjacent endpoint distance. Hutchcroft Theorem 6.1, with P_{p_u}(endpoints connected)≥p_u, implies for each large n

    Σ_e P_{p_u}(D_e≥Δ* n, D_e<∞) ≥ c/n.                     (6)

On each event in (6), e is closed, e* is an open bridge of a finite dual cluster, and the two components of that cluster when e* is removed have size at least n by (3). Choose two n-vertex rooted witness trees by a deterministic finite-prefix rule. From critical q_c dual percolation thin each open dual edge independently with retention q/q_c, where q=q_c−ε. Conditionally on the critical configuration, retain e* and both witness trees with probability (q/q_c)^(2n−1), bounded below uniformly for ε≤ε₀ and n≤1/ε. Thinning cannot make the separated dual components join; the kept e* is still a bridge, now with both sides of size at least n. Formula (3), including its converse, ensures *finite* primal connection and D_e≥h n−1 even though primal opening may shorten the original detour. Thus for n in this whole range the sum of the corresponding near-side tail probabilities is at least c'/n. At ε=0 the same argument applies without thinning for all n.

Sum over n up to a constant multiple of min(m,1/ε), using the discrete tail formula at the integer thresholds below h n−1 (bounded repeats can be absorbed in constants). The finite sum of truncated unconditional means on connection is at least c log min(m,1/ε), up to a bounded initial range. At least one representative edge gives this order, and its conditional mean is no smaller than its unconditioned contribution. Since all conditional distances are at least 1 for adjacent pairs with m≥1, the constant term follows as well. This proves (1).

Scope: per fixed map graph-dependent constants, p decreasing **from above** p_u, worst-pair conditional stretch, no claim of a leading constant, exact per-edge lower for every edge type, or of any extension to nonplanar graphs. The old p=p_u adjacent-tail theorem is credited in full; the new truncated comparison propagates the same logarithmic order to the all-pair supremum while retaining a uniform near-side cutoff.