# Cameron BCC12.5: an ordinary-subgraph limit, but maximal oscillation for induced subgraphs

**Primary scope and results.** Peter Cameron's [BCC Problem List, BCC12.5](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=3) records his question from July 1989 about the mean edge density over the distinct labelled \(n\)-vertex subgraphs of a fixed infinite graph. [His own separate list](https://webspace.maths.qmul.ac.uk/p.j.cameron/pjcatbcc.html) uses the same wording. Neither passage says “induced”; we do not identify the two interpretations.

1. Under ordinary subgraph containment the answer is **yes**. In fact a uniformly chosen distinct subgraph has density tending in probability to \((1-1/r)/2\), where \(r+1\) is the least chromatic number of a finite graph not embeddable as a subgraph, and \(r=\infty\) if no such graph exists. This is a short consequence of existing container results.
2. Under induced containment the answer is **no in the strongest possible sense**. One countable connected host \(G\) has subsequences of sizes along which a uniformly chosen distinct graph in its induced age has edge density tending in probability to 0 and to 1, respectively. Both claims hold also for uniform choice over isomorphism classes. In the induced example, “connected” refers to the host, not to the sampled graphs.

All densities below are \(e(F)/\binom{|V(F)|}{2}\). An embedding is injective. We count labelled graphs with vertex set \([n]\), without multiplicity of embeddings.

## 1. Ordinary subgraphs

Let \(\mathcal P\) be the finite ordinary-subgraph class of a fixed infinite \(G\). It is closed under discarding vertices or edges, and contains every finite edgeless graph. If \(\mathcal P\) is all graphs, the assertion follows by the usual binomial estimate. Otherwise fix an excluded \(H\) with \(\chi(H)=r+1\) minimal. For \(r=1\), Erdős–Stone–Simonovits gives \(e(F)=o(n^2)\) uniformly over all \(F\in\mathcal P_n\) since \(H\) is bipartite, and we are done.

Let \(r\ge2\) and \(\pi=1-1/r\). All \(r\)-partite graphs belong to \(\mathcal P\), by minimality of \(r+1\). Taking every spanning subgraph of a fixed balanced complete \(r\)-partite graph on \([n]\) gives
\[
|\mathcal P_n|\ge 2^{\pi\binom n2+O_r(n)}.
\]
All members are \(H\)-free. [Saxton–Thomason, Theorem 2.3 and the first paragraph of Section 2.3](https://arxiv.org/pdf/1204.6595#page=6), together with the usual Turán density of \(H\), put every \(H\)-free graph on \([n]\) inside one of \(2^{o(n^2)}\) containers, each of edge size at most \((\pi+o(1))\binom n2\). One may choose the \(o(1)\) by a diagonal choice in their fixed-error statement. Pad each individual container by genuine edges of \(\binom{[n]}2\) to this common integer edge bound. Within the padded container uniform subsets have a binomial edge count of mean \((\pi/2+o(1))\binom n2\). For every fixed \(\delta>0\), at most
\[
2^{\pi\binom n2+o(n^2)}\exp(-c_\delta n^2)
\]
subsets of that container have density differing from \(\pi/2\) by at least \(\delta\), by the binomial tail bound, with \(c_\delta>0\). Summing over the containers and dividing by the lower bound proves concentration, and boundedness implies convergence of the mean. The same proof works for unlabelled uniform sampling: divide the lower count by \(n!\), still negligible in the exponent, and use the labelled count as an upper bound for the exceptional unlabelled count. In the all-graphs case, the same factorial argument applies directly to the binomial bound.

## 2. Induced subgraphs: input and representation

Fix \(d=3\). There is a constant \(a>0\) such that for every fixed \(g\ge3\) and all sufficiently large even \(N\), the collection \(\mathcal R_{g,N}\) of labelled simple \(d\)-regular graphs \(R\) on \([N]\) with girth \(>g\) and
\[
|\partial_R S|\ge a\min(|S|,N-|S|)\qquad(S\subseteq[N])
\tag{1}
\]
has cardinality at least \(\exp((d/2)N\log N-C_g N)\), for some \(C_g<\infty\). Here \(\partial_R S\) is the edge boundary. For clarity, the ingredients concern the same uniform simple labelled model: [Bollobás (1980)](https://doi.org/10.1016/S0195-6698(80)80030-8) gives the total count \(\exp((d/2)N\log N+O_d(N))\), [Bollobás's isoperimetric result, as recalled and improved in Kolesnik–Wormald, Section 1 and Theorem 1](https://arxiv.org/pdf/1311.6555#page=3) gives (1) with probability tending to one, and [McKay–Wormald–Wysocka, Corollary 1](https://users.monash.edu/~nwormald/papers/girth.pdf#page=3) gives limiting positive probability of girth \(>g\) for fixed \(g\). Thus the intersection has probability bounded below. No uniformity in \(g\) is assumed. The number of unlabelled types represented is at least \(\exp((d/2-1)N\log N-C'_gN)\), by division by \(N!\).

Choose very rapidly growing even integers \(3\le N_0<N_1<N_2<\cdots\), with the rate picked below. At stage \(j\ge1\) take one disjoint copy of every unlabelled type represented by \(\mathcal R_{N_{j-1},N_j}\), keeping the graphs themselves when \(j\) is odd and taking their complements when \(j\) is even. Take the disjoint union of all stages and add a single new vertex adjacent to every old vertex; this is the connected countable host \(G\). Every induced graph in \(G\) is a disjoint union of nonempty *pieces*, each piece formed by selecting vertices inside one of the finite stage graphs (intersected with the selected subset), with the optional addition of the universal vertex. We need only that every induced graph has such a representation, not its uniqueness. A piece may be disconnected.

At \(n=N_j\) there are at least \(\exp((d/2)n\log n-C_j n)\) distinct labelled induced graphs and \(\exp((d/2-1)n\log n-C_j n)\) unlabelled ones (enlarge \(C_j\) if needed), by using the full graphs at stage \(j\). The constant \(C_j\) here can be taken to depend only on \(N_{j-1}\) and \(d\), before choosing \(N_j\).

## 3. Almost every graph has a giant current piece

First a counting bound. For \(b\in[1,d/2]\) the number of unlabelled \(s\)-vertex graphs of maximum degree at most \(d\), in which **each connected component** has at most \(b\) times its order edges, is at most
\[
C^s s^{(b-1)s}
\tag{2}
\]
for a constant \(C\) depending only on \(d\), uniformly in \(b\). To see this, a labelled connected candidate on \(k\) vertices with \(m\le bk\) edges is counted by \(\binom{\binom k2}{m}\le C_d^k k^m\), since \(m\log(k/m)=O_d(k)\) uniformly (treat \(m=0\) separately); summing over \(m\) costs another exponential factor. A connected graph of maximum degree \(d\) has at most \(k(d!)^k\) automorphisms: choose a root image and, in a fixed search order, at each vertex a permutation of its neighbors to specify the images of the newly reached vertices. Thus each unlabelled connected graph represents at least \(k!/[k(d!)^k]\) labelled graphs. By Stirling the unlabelled connected count is at most \(C_d^k k^{(b-1)k}\). Now sum over ordered compositions \(s=\sum k_i\) of the component sizes (using a possibly nonunique order). There are at most \(2^s\) compositions, and \(\prod_i k_i^{(b-1)k_i}\le s^{(b-1)s}\). This proves (2). The same count bounds complements of all these graphs since complement is a bijection on isomorphism classes.

Set \(\epsilon_j=1/(j+2)\), \(n=N_j\), and call a graph *bad* if there is no representation with a stage-\(j\) piece of size \(>(1-\epsilon_j)n\). Every bad graph has a representation with only the following pieces:

- **Earlier pieces** have order \(s\le N_{j-1}\). Their count by isomorphism type is at most \(2^{\binom s2}\le 2^{N_{j-1}s/2}\).
- **Later pieces** are bounded-degree forests or their complements. Indeed, their uncomplemented stage graphs have girth greater than the preceding stage size, at least \(n\). Here (2) with \(b=1\) bounds the count by \(2C^s\).
- **Current pieces** come from a vertex set \(S\) of size at most \((1-\epsilon_j)n\) in some uncomplemented \(R\in\mathcal R_{N_{j-1},n}\), with a common complement choice fixed by \(j\). For every subset \(U\subseteq S\), (1) and \(d\)-regularity imply
\[
e(R[U])=\tfrac12(d|U|-|\partial_R U|)
       \le (d/2-\kappa_j)|U|,\qquad
\kappa_j=\min\!\left(\frac{a\epsilon_j}{2(1-\epsilon_j)},\frac{d/2-1}{2}\right)>0.
\tag{3}
\]
Indeed \(\min(|U|,n-|U|)\ge \epsilon_j|U|/(1-\epsilon_j)\). Apply (3) to each component of \(R[S]\) and use (2) with \(b=d/2-\kappa_j\). The count of current pieces is at most \(C^s s^{(d/2-1-\kappa_j)s}\).

For each positive piece size \(s\le n\), summing the three upper bounds gives at most \(D_j^s n^{(d/2-1-\kappa_j)s}\) options, with \(D_j\) independent of \(N_j\) and future choices. For total size \(n\) or \(n-1\) (the possible universal vertex), sum over ordered compositions and take products. This overcounts but gives the upper bound \(\exp((d/2-1-\kappa_j)n\log n+C''_j n)\) for bad unlabelled graphs, increasing \(C''_j\) if necessary. Multiplication by \(n!\) gives an upper bound \(\exp((d/2-\kappa_j)n\log n+C''_j n)\) for bad labelled graphs. The denominator lower bounds of Section 2 therefore show a bad fraction at most \(\exp(-\kappa_j n\log n+(C_j+C''_j)n)\) in either count. At each stage choose \(N_j\) sufficiently large, knowing \(N_{j-1}\), so this is at most \(2^{-j}\). Our bounds depend on future stages only through the already specified girth requirement, so the choices are consistent.

A nonbad graph has a piece of order \(s>(1-\epsilon_j)n\) with at most \(ds/2\) internal edges (odd \(j\)), or at most \(ds/2\) internal nonedges (even \(j\)). All pairs not confined to the piece comprise at most \(\binom n2-\binom s2=o(n^2)\). Thus for odd \(j\) the whole edge density tends in probability to 0, while for even \(j\) it tends in probability to 1, for either sampling convention. The corresponding means have liminf 0 and limsup 1.

## 4. Priority boundary

The established related construction is the use of sparse high-girth bursts to oscillate the **number** of admissible graphs, e.g. Balogh–Bollobás–Weinreich's penultimate-speed series and the explicit [Balogh–Bollobás–Saks–Sós, Section 4.2](https://users.renyi.hu/~sos/2009_The_unlabelled_speed_of_a_hereditary_graph_property.pdf#page=17) construction. Their displayed monotone family cannot have our normalized edge-density oscillation, by Section 1; their use of high girth at widely separated scales is prior and credited. The extra step here is alternating complements while preserving a joint-embedding family, and a uniform counting loss for cropped expanding components, enough to dominate arbitrary other pieces in the single host even in the unlabelled model. [Hatami–Janson–Szegedy, Theorems 1.6 and 1.9](https://arxiv.org/abs/1312.5626) give convergence under uniqueness of the entropy maximizer, not general induced-age convergence (this example has \(\exp(O(n\log n))\) speed and multiple limiting deterministic graphons). Searches by exact BCC number, title, induced-age oscillation and the two comparison repositories did not locate the stated induced counterexample. The ordinary theorem is an application of the cited standard inputs; no claim of priority for those inputs or of Cameron's intended containment convention.
