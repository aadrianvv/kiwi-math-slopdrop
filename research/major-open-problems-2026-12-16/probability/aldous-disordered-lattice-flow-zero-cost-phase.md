# The exact zero-cost phase of Aldous's uncapped lattice flow

**Theorem.** Let \(\kappa\) be any law supported on \([0,b]\), and use the square-lattice all-pairs model of [Aldous 2007, §5.2 and Conjecture 23, printed pp. 435–436](https://www.stat.berkeley.edu/~aldous/Papers/me113.pdf#page=39). Write \(p=\kappa(\{0\})\).
* If \(p\ge1/2\), including equality, all three quantities in Conjecture 23 converge and equal zero.
* If \(p<1/2\), the uncapped finite-volume mean has a strictly positive normalized liminf. In particular \(\gamma(\kappa,\infty)>0\). This does **not** by itself prove convergence or its value in that class. The [companion theorem](./aldous-disordered-lattice-flow-uncapped-uniformly-positive-costs.md) proves Conjecture 23 when the costs are bounded below positively.
* The printed suggestion in §5.2 for **each fixed capacity \(B\)** is false: if \(c\in\{0,1\}\) with \(p\in(1/2,1)\) and \(1/4<B<1/(4p)\), then \(\gamma(\kappa,B)\ge 2(1/4-pB)^2/(1-p)>0\).

Thus the percolation criterion holds exactly for the limiting uncapped constant, but not in the stated form for a given capacity. The critical \(p=1/2\) upper bound will use planar conductivity duality rather than existence of an infinite zero cluster.

## 1. Positive binary proxy via planar duality

Let iid edge resistances \(r\) on the square lattice take values \(a,b\), \(0<a\le b\), with equal probabilities. On the *dual* face lattice view the resistance on the crossed primal edge as the dual conductance. These too are iid with law \(\frac12(\delta_a+\delta_b)\). Its stationary Dirichlet coefficient in either coordinate direction is \(\sqrt{ab}\), the classical [Keller–Dykhne value](https://jetp.ras.ru/cgi-bin/e/index/e/32/1/p63?a=list). We give the discrete stationary argument to specify the exact normalizations.

For any uniformly positive bounded stationary conductance field \(r\) on oriented positive coordinate edges, put \(D_i=T_i-I\) for the commuting shifts on \(L^2(\Omega)\) and \(G=\overline{\{(D_1\phi,D_2\phi):\phi\in L^2\}}\). Let the symmetric matrix \(A\) be given by
\[
 v^{\mathsf T}A v=\inf_{g\in G}\mathbb E\sum_i r_i(v_i+g_i)^2 .
\]
The minimizing field \(h=v+g\) is curl-free and the flux \(j_i=r_i h_i\) satisfies \(D_1^*j_1+D_2^*j_2=0\) by first variation. Its mean is \(Av\), as follows by polarized first variation in \(v\), or by orthogonality of \(j\) to \(G\). A zero-mean curl-free stationary field \(f\) lies in \(G\): setting \(\Lambda=\sum D_i^*D_i\),
\[
 D_j(\varepsilon+\Lambda)^{-1}\sum_i D_i^*f_i
   =(\varepsilon+\Lambda)^{-1}\Lambda f_j\ \longrightarrow\ f_j
\]
in \(L^2\) by ergodicity and the spectral theorem. Here \(D_j f_i=D_i f_j\) is precisely the curl-free identity; the kernel of \(\Lambda\) consists of the shift-invariant constants.

The shifted rotation \(R f=(-T_2^{-1}f_2,T_1^{-1}f_1)\) turns solenoidal fields into curl-free ones and curl-free fields into solenoidal ones, by \(D_i^*=-T_i^{-1}D_i\). Its action on expectations is the quarter-turn \(J\). For the reciprocal crossed field \(\hat r=(1/T_2^{-1}r_2,\,1/T_1^{-1}r_1)\), take \(\hat h=Rj\), \(\hat j=\hat r\hat h=Rh\). These satisfy the minimizing dual equations by the just-proved gradient closure and flux orthogonality. Therefore \(\hat AJA=J\). In the iid model \(A\) is scalar by the square-lattice rotation symmetry (the energy is invariant under rotating both the directed edge field, with reversal if necessary, and the environment). The crossed map is an invertible, shift-equivariant permutation and inversion of the unoriented edge coefficients. For the equiprobable binary law \(\hat r\) has the iid law of \(r/(ab)\), and scaling conductance scales \(A\). Thus \(A=\sqrt{ab}\,I\).

To transfer this scalar energy to the multicommodity model with *exact* boundary labels, take any bounded \(L^2\) test potential \(\phi\) with Dirichlet energy for slope \(e_2\) at most \(\sqrt{ab}+\eta\). Such potentials suffice by \(L^2\) truncation, boundedness of \(D_i\), and the definition of \(G\). Label the primal \(m\times m\) vertices by \(\{1,\ldots,m\}^2\). Index surrounding dual faces by their lower-left corners \((i,j)\in\{0,\ldots,m\}^2\). Put height \(j+\phi\circ T_{(i,j)}\) at inner dual faces \(1\le i,j<m\); pin height \(j\) on the outer face ring. On each primal eastward edge take the above-minus-below height difference as signed current, and on each northward edge take left-minus-right. The graph includes dangling ports, and the same formula uses the two adjoining outer faces for each port edge. The current is divergence-free at every primal interior vertex by telescoping the four face heights. Every left port injects exactly 1, every right port takes exactly 1, and other ports carry no current. This follows directly from the pinned outer heights. With the convention of the square problem (only bottom/left port edges paid), the expected energy of this current is at most
\[
 m^2(\sqrt{ab}+\eta)+O_{b,\phi}(m).
 \tag{1}
\]
Indeed all but \(O(m)\) crossed dual edges see the stationary test gradient, and the boundary error uses bounded \(\phi\) and \(r\). The environment can be sampled on the whole lattice; the marginal on the square is the required product law.

Orient the edges by the actual current sign, delete directed cycles, and decompose the remaining nonnegative edge current into source-to-sink path flows (extract positive-mass paths successively). This preserves the exact port injections and demands and does not increase absolute load or energy. It gives a possibly random matching of left and right ports. The resulting port matrix is compatible and has drift \(e_1\), regardless of that matching. Reversing and rotating the construction produces four path flows with drifts \(\pm e_i\) and bounds (1).

## 2. Removing the environment-dependent matching

For each \(u\) uniform on \([-1/2,1/2]^2\), combine the four path flows with weights \((u_i)^+,(-u_i)^+\). Each marked port matrix is compatible and has exact drift \(u\), so its mean is isotropic. The flow averaged over marks uses coefficient \(1/8\) on each directed unit flow. By the weighted Euclidean triangle inequality followed by the \(L^2\) triangle inequality in the environment, its expected cost divided by \(m^2\) is at most \((\sqrt{ab}+\eta)/4+o(1)\). Its port marginals are bounded by an absolute constant.

This random pairing is not a deterministic trial matrix for \(c_{m,\infty}\). Use precisely the bounded-cost smoothed-data concentration and mean-restoration argument of [the companion §§2,4](./aldous-disordered-lattice-flow-uncapped-uniformly-positive-costs.md), in the positive proxy law \(r\). Specifically embed this \(m\)-box in an \(M\)-box of extra thickness \(K=\lfloor\delta M\rfloor\) on each side, \(m=M-2K\), and uniformly redistribute each end of a pair over its parallel port block of width comparable to \(K\). The collar costs \(O_b(Km+m)\), by the bounded marginal and the explicit \(L^2\) strip routing. The larger environment can use actual values from the same full-lattice iid sample; no independence from the chosen flow is required. At fixed \(\delta\) the smoothed normalized block matrices concentrate simultaneously by the Wardrop shell/Efron–Stein estimate. Jensen on the good environment and restoration of the discarded mean matrix (whose port marginals are \(o(1)\) at fixed \(\delta\)) yield the deterministic full mean at the same energy up to \(o(M^2)\). The mean is compatible, and any marked drift change is corrected by straight flows with \(O(\delta)\) total extra edge load. Thus first \(M\to\infty\), next \(\delta\downarrow0\), then \(\eta\downarrow0\) give
\[
 \limsup_{M\to\infty}M^{-2}c_{M,\infty}(r)\le\sqrt{ab}/4 .
 \tag{2}
\]
Only the soft finite-volume inputs of the companion are used here; neither its global equality nor any unproved convergence for zero-containing laws is needed.

Now suppose \(p\ge1/2\) in the original cost law. Independently thin its zero-cost edges to density \(1/2\). Assign resistance \(a\) to those retained zeros and \(b\) to every other edge. This is the iid proxy, and the original costs are coordinatewise at most \(r\). Monotonicity transfers (2) to the original \(c_{M,\infty}\). Let \(a\downarrow0\). Nonnegativity, the fixed-box inequality \(\gamma_\infty\le c_{M,\infty}/M^2\) from Proposition 17 (companion §1), and the capped-theorem upper bound for the uncapped torus limsup prove that all three limits equal zero.

## 3. Subcritical zeros and the fixed-capacity obstruction

If \(p<1/2\), use first-passage edge lengths \(\sqrt{c_e}\). [Kesten, *On the time constant and path length of first-passage percolation* (1980)](https://doi.org/10.2307/1426744) gives an exponential lower tail for the least weight of a self-avoiding path of at least \(r\) steps from a given origin when the zero atom is subcritical (its expected-cluster-size threshold equals the percolation threshold by [Aizenman–Barsky](https://doi.org/10.1007/BF01212322)). In the torus a box of radius \(r=\lfloor N/8\rfloor\) embeds injectively. Every path from \(x\) to a vertex outside that box must first exit it, so its prefix costs at least the local exit passage time \(T_x(r)\), with \(\mathbb E T_x(r)\ge c r\). Each \(x\) has at least \(c'N^2\) outside destinations. Hence
\[
 \mathbb E\sum_e\sqrt{c_e} f_e\ \ge\
 N^{-3}\sum_x c'N^2 \mathbb E T_x(r)\ \ge\ c''N^2 .
\]
Cauchy–Schwarz over \(2N^2\) edges and Jensen show the normalized expected quadratic cost has positive liminf, regardless of capacity.

Finally suppose \(0\le c_e\le b\) and \(f_e\le B\). The total horizontal load is at least the prescribed mass times the sum over pairs of their cyclic horizontal coordinate distance. Normalized by \(N^2\) this lower bound tends to \(1/4\) (the distance between two uniform coordinates on an \(N\)-cycle, divided by \(N\), converges in mean to \(1/4\)). It applies independently to the vertical load. For \(p_\epsilon=\Pr(c_e<\epsilon)<1\), the expected load on cheap edges in each direction is at most \(Bp_\epsilon N^2\). Cauchy–Schwarz jointly over the expensive-edge indicators, the edges and the environment gives
\[
 \gamma(\kappa,B)\ \ge\
       2\epsilon\,\frac{(1/4-Bp_\epsilon)_+^2}{1-p_\epsilon}.
 \tag{3}
\]
In the binary case take \(\epsilon=1\). This contradicts the fixed-\(B\) supercritical-zero suggestion on precisely the stated parameter interval, even though its \(B\to\infty\) version is true.

**Prior and remaining scope.** The geometric-mean coefficient is classical planar conductivity duality, not a new scalar electric law. The older source explicitly separates §5.2 and the uncapped limit conjecture; no exact earlier multicommodity zero-cost criterion including \(p=1/2\), or correction (3) of the stated capped claim, turned up in targeted searches. The equality of the three uncapped limits for \(p<1/2\) when the costs approach or equal zero remains outside these two notes.