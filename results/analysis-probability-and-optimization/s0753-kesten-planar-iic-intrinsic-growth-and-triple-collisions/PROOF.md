# The planar incipient infinite cluster has superlinear intrinsic volume and finite triple collisions

**Research draft, 19 December 2026.** We consider critical nearest-neighbor bond percolation on the square lattice, and Kesten's incipient infinite cluster (IIC) rooted at the origin. There exist deterministic \(a,b,c,C>0\) such that, if \(B_G(o,R)\) is its **intrinsic** graph-distance ball, then for every \(R\ge2\),
\[
 \mathbf P_{\rm IIC}\{|B_G(o,R)|<cR^{1+a}\}\le CR^{-b}. \tag{1}
\]
In particular the lower intrinsic volume exponent is strictly larger than one, almost surely. The quenched even-time return probability satisfies \(p_{2n}^G(o,o)\le C(G)n^{-1/2-\epsilon}\) for some deterministic \(\epsilon>0\); the same estimate holds in rate-one continuous time. For three independent walks from the root, the number of simultaneous discrete collisions, and the number of continuous-time collision episodes, each have **finite annealed expectation**. The quenched finiteness statements also hold for any three fixed starting vertices of the realized cluster.

This gives particular IIC answers to the many-walker direction raised by [Barlow–Peres–Sousi, §6(1), p.945 (2012)](https://www.numdam.org/item/10.1214/12-AIHP481.pdf#page=24). For **two** walkers, the old [Krishnapur–Peres (2004)](https://arxiv.org/abs/math/0406487) conjecture was already refuted by [Hutchcroft–Peres (2015)](https://arxiv.org/abs/1505.02484): double collisions on this IIC occur infinitely often. There is no new claim about double collisions. The new return bound gives a strict lower bound on the lower spectral exponent, not the value or existence of the spectral dimension in the [Alexander–Orbach (1982)](https://doi.org/10.1051/jphyslet:019820043017062500) question. In particular it is not a two-sided heat-kernel theorem. The older spatial subdiffusion bounds of [Kesten, Theorem 1.27 (1986)](https://www.numdam.org/item/AIHPB_1986__22_4_425_0.pdf#page=10) and the [chemical subdiffusivity theorem of Ganguly–Lee](https://homes.cs.washington.edu/~jrl/papers/pdf/iic.pdf) concern upper displacement, not the requisite upper return bound. The [2023 scaling relations](https://link.springer.com/article/10.1007/s00039-023-00654-7) characterize exponent relations under additional hypotheses; we do not need to assume conclusive two-dimensional resistive or metric scaling. [Đanković–Markering–Miller–Yuan (2026), Corollaries 1.3–1.4 and their choice-of-lattice discussion](https://arxiv.org/pdf/2604.14122#page=7) establish the exponent and scaling relations for the triangular-lattice **site** model. The square-lattice **bond** IIC treated here does not assume that scaling limit.

## 1. Critical inputs and the two IIC conditioning estimates

Use integer-centered sup-norm boxes \(B_m(v)\). Write \(\alpha(m)=\mathbf P(0\leftrightarrow\partial B_m)\), \(\beta(m)=\pi_3(m)\) for the usual full-plane two-open, one-closed-dual arm probability, and \(V_m=m^2\alpha(m)\). Constants below accommodate bounded lattice shifts and absolute fixed ratios of radii. We use RSW and arm quasi-multiplicativity. In particular for some \(0<\kappa<1/5\) and uniform \(c,C>0\),
\[
 \alpha(m)\le Cm^{-\kappa},\qquad \frac{\alpha(m)}{\alpha(j)}\ge c\frac{j}{m}\quad(1\le j\le m),\qquad
 \beta(m)\le C\alpha(m)^3. \tag{2}
\]
The first bound uses independently placed closed dual circuits on disjoint geometric annuli. For the second, a macroscopic rectangle crossing, which has probability at least a constant, exits one of \(O(m/j)\) boxes of radius comparable to \(j\) covering a short side and supplies an annular open arm around that box to radius comparable to \(m\). A union bound and quasi-multiplicativity give the bound (with RSW directly when \(j\) is comparable to \(m\)). For the last bound, the three requisite arm paths have disjoint edge witnesses: the two primal arms are disjoint, and the dual arm uses only closed dual bonds, hence cannot cross an open primal bond along either witness. The [van den Berg–Kesten–Reimer inequality for arbitrary events](https://projecteuclid.org/journals/bernoulli/volume-24/issue-1/The-van-den-BergKestenReimer-operator-and-inequality-for-infinite-spaces/10.3150/16-BEJ883.full), iterated over the three witnesses, bounds their probability by the product of the one-arm probabilities. By self-duality and fixed-radius comparison they are each at most \(C\alpha(m)\).

For the radial minimum, [Damron–Hanson–Sosoe, *Chemical distance in percolation*, Theorem 1](https://arxiv.org/pdf/1601.03464#page=2) gives
\[
  \mathbf E[L(v,r)]\le C\alpha(r)r^2\beta(r), \tag{3}
\]
where \(L(v,r)\) is the smallest open path length to \(\partial B_r(v)\) inside \(B_r(v)\), set to zero when unavailable. Also the expected length of an innermost open circuit in the annulus from \(4m\) to \(5m\), set to zero when absent, is at most \(Cm^2\beta(m)\). Here is the boundary detail for this fixed thin ratio. The innermost-circuit characterization in [Damron–Hanson–Sosoe, *On the chemical distance in critical percolation*, §2.1, Eq. (12) and following discussion](https://arxiv.org/pdf/1506.03461#page=8) applies unchanged to these radii: by duality the inner face of every circuit edge has a closed dual path to the inner box, since otherwise the primal boundary of the closed-dual reachable set from the inner box gives an open circuit inside the selected one omitting that edge. The two sides of the circuit supply open arms to distance \(cm\): traverse the circuit in both directions up to the boundary of the box of radius \(cm\) about the given edge, which must be exited since the circuit surrounds \(B_{4m}\). Thus an edge at distance \(j\) from the inner box has the three arms to a fixed fraction of \(j\), with a trivial bound for \(j=O(1)\). There are \(O(m)\) edges per layer. By the strict three-arm lower ratio in [DHS, Lemma 4, Eq. (16)](https://arxiv.org/pdf/1506.03461#page=9) (also [Proposition 16, Eq. (21)](https://arxiv.org/pdf/1601.03464#page=14)), quasi-multiplicativity gives \(\beta(j)\le C(m/j)^{1-\xi}\beta(m)\) for some \(\xi>0\). Summing the layer bound now gives \(Cm^2\beta(m)\).

Consider any nonnegative random variable \(F\) determined by the finitely many bonds meeting the fixed annulus \(B_{Cm}\setminus B_{cm}\), where \(0<c<C\) are fixed; add a fixed lattice buffer to the two radii if needed. Then
\[
 \mathbf E_{\rm IIC}F\le C_{c,C}\mathbf EF. \tag{4}
\]
In fact the remote conditioning event \(A_N=\{0\leftrightarrow\partial B_N\}\) entails an inner arm to radius \(cm/2\) and an outer annular arm from \(2Cm\) to \(N\). These witnesses and the bonds supporting \(F\) are in three pairwise disjoint sets: for the outer witness use the last exit from the inner boundary of that outer annulus. Independence bounds \(\mathbf E[F;A_N]\) by \(\mathbf EF\) times the two arm probabilities. Their product is at most \(C_{c,C}\alpha(N)\) by quasi-multiplicativity and fixed-ratio RSW. Divide and let \(N\to\infty\) in the IIC cylinder definition. If \(F\) includes bonds near the root and is supported in \(B_{Cm}\), the same outer witness alone gives
\[
 \mathbf E_{\rm IIC}F\le C_C\,\frac{\mathbf EF}{\alpha(m)}. \tag{5}
\]
No monotonicity of \(F\) is required in either bound. Separately, the IIC dominates the critical law on increasing cylinder events by Harris's inequality applied before taking \(N\to\infty\).

## 2. A remote reservoir joined by two overlapping short circuits

At scale \(m\), set \(z=(6m,0)\), \(Q=B_{\lfloor m/4\rfloor}(z)\), and let \(Z_m\) count the vertices \(v\in Q\) with an open arm to \(\partial B_{\lceil 11m/2\rceil}(v)\). Under the critical law, \(\mathbf E Z_m\ge cV_m\) and \(\mathbf E Z_m^2\le CV_m^2\). For the second bound, given distinct \(u,v\) at sup distance \(j\), take their independent local arms to radius \(\lfloor j/4\rfloor\) and a single far arm in an annulus around \(u\) from radius \(2j\) to \(2m\), independent of both local arms. The joint probability is at most
\[
 C\alpha(j)^2\pi_1(j,m)\le C\alpha(j)\alpha(m).
\]
Here \(j\le m/2\); bounded \(j\) is covered by constants. This bound sums since \(\sum_{j\le m}j\alpha(j)\le Cm^2\alpha(m)\) by (2). The diagonal terms are \(O(V_m)\), which can be included because \(V_m\ge cm\).

Require an open circuit surrounding each of \(B_{4m}(0),B_{4m}(z)\), lying in the respective annulus out to radius \(5m\), and also \(Z_m\ge c_0 V_m\), for a small fixed \(c_0>0\). Let \(E_m\) be this event. Paley–Zygmund, RSW and Harris (all three requirements increasing) give \(\mathbf P(E_m)\ge c_1>0\). The supporting bonds lie in \(B_{12m}\setminus B_{m/5}\) for large \(m\); in particular the left edge of every arm box used for \(Z_m\) has first coordinate at least \(m/4-1\). Choose \(m_j=128^j\), so that the annuli for distinct \(j\) have disjoint bonds. For every fixed \(0<\delta<1\), the event that no \(E_{m_i}\) occurs among \(\lceil(1-\delta)j\rceil\le i\le j\) is decreasing. Its IIC probability is at most its critical probability and hence is at most \((1-c_1)^{\delta j-O(1)}\).

Shortness is controlled separately; it is not asserted to transfer by domination. Put \(D_m=m^{2+\eta}\beta(m)\), where \(\eta=\kappa/2\). The root radial arm to \(\partial B_{6m}\) exists almost surely under the IIC, and its length exceeds \(D_m\) with probability at most \(Cm^{-\eta}\) by (3), (5) and Markov. The corresponding bounds for either present innermost circuit follow from (4) and the expected-length estimate in §1. Finally, by (3) and (4), the IIC expected number of sites in \(Q\) with an arm of minimum length greater than \(D_m\) is at most \(CV_m m^{-\eta}\). Thus the probability that more than \(c_0V_m/2\) successful sites are discarded for length is at most \(Cm^{-\eta}\). Say scale \(m\) is short if none of these bad events occurs. We have
\[
 \mathbf P_{\rm IIC}\{\text{there is no short successful scale in the window}\}
 \le (1-c_1)^{\delta j-O(1)}+
    C\sum_{i\ge \lceil(1-\delta)j\rceil}m_i^{-\eta}
 \le Ce^{-c_2 j}. \tag{6}
\]

On a short successful scale, the two selected circuits intersect. Indeed, their filled interiors contain overlapping inner boxes, but neither can contain the other center, since that center is outside the containing circuit's allowed outer box of radius \(5m\). Disjoint planar simple circuits would instead have disjoint interiors or be nested. Intersections of primal bonds give shared vertices. The root arm to distance \(6m\) meets the root-centered circuit. Each retained site's radial path starts inside the other circuit and ends outside it: its endpoint's distance from \(z\) is at least \(11m/2-m/4>5m\). By following the two circuits between the relevant intersections one obtains an open route from the root to each retained site of length at most \(4D_m\). Consequently \(|B_G(o,4D_m)|\ge c_0 V_m/2\).

## 3. All radii and the power-probability bound

By (2) and \(V_m\le m^2\),
\[
  D_m \le C V_m m^{-(2\kappa-\eta)}
       \le C V_m^{1-\varepsilon},\qquad \varepsilon=(2\kappa-\eta)/2>0. \tag{7}
\]
Also, for \(i\le j\), \((m_i/m_j)^2 V_{m_j}\le V_{m_i}\le C V_{m_j}\): the first inequality is monotonicity of \(\alpha\), and the second uses its lower ratio in (2). Pick \(0<\delta<\varepsilon/2\), and let \(j\) be the largest index for which \(C_3 V_{m_j}^{1-\varepsilon}\le R\), with \(C_3\) large enough for (7) to fit every scale \(i\le j\) in the radius \(R\). This index exists for large \(R\) and is finite since \(V_m\ge cm\). As \(V_{m_{j+1}}\le128^2 V_{m_j}\), maximality gives \(V_{m_j}\ge cR^{1/(1-\varepsilon)}\). For a successful short scale in the window,
\[
  V_{m_i}\ge m_j^{-2\delta}V_{m_j}
             \ge c V_{m_j}^{1-2\delta}
             \ge cR^{(1-2\delta)/(1-\varepsilon)},
\]
where \(V_{m_j}\ge cm_j\) was used again. The last exponent is \(D:=1+a>1\). Finally \(R<C_3 V_{m_{j+1}}^{1-\varepsilon}\le C_4\,128^{2(1-\varepsilon)j}\); hence the exceptional probability in (6) is at most \(CR^{-b}\) for some \(b>0\), proving (1). Borel–Cantelli at dyadic \(R\) and monotonicity of graph balls give the all-large-radii almost sure bound (with a possibly smaller deterministic \(c\)). For each realized \(G\) in this event, the same eventual power bound holds about every vertex, by shifting the radius by its intrinsic distance from \(o\).

## 4. Heat kernel and the collision gap

For completeness the deterministic heat-kernel bound used here follows by a path estimate. Let \(P\) be simple random walk on an infinite connected graph of maximum degree \(\Delta<\infty\) with reversible measure \(w(x)=\deg(x)\). Write \(q_n(x,y)=P^n(x,y)/w(y)\). Set \(K=P^2\), \(f(y)=q_{2s}(x,y)\), and \(h=f(x)\). Spectral calculus for \(K\) and \((1-z)z^{2s}\le Cs^{-1}z^s\) on \(0\le z\le1\) give \(\mathcal E_K(f,f)\le Ch/s\). Along the even vertices of a shortest original path of length at most \(r\) there is a \(K\)-path each of whose edges has conductance bounded below in terms of \(\Delta\). Cauchy–Schwarz along it yields \(|f(y)-h|\le \sqrt{Crh/s}\). The even-distance vertices account for at least \((1+\Delta)^{-1}\) of the original ball's vertices, by mapping each odd-distance vertex to a predecessor along a geodesic. Because \(\sum_y f(y)w(y)=1\), averaging the path estimate over this set gives \(h\le C/|B_G(x,r)|+\sqrt{Crh/s}\). Solving it, and converting \(h\) to a transition probability, proves
\[
  P^{2s}(x,x)\le C_\Delta\bigl(|B_G(x,r)|^{-1}+r/s\bigr). \tag{8}
\]
The same argument for the rate-one semigroup uses the original paths and \(\lambda e^{-2s\lambda}\le Cs^{-1}e^{-s\lambda}\) for the nonnegative generator spectrum.

Every infinite connected graph has \(|B_G(x,r)|\ge r\), giving the deterministic bound \(C_\Delta s^{-1/2}\) uniformly in \(x\). With the \(R^D\) lower volume bound about a given vertex, take \(r=\lfloor s^{1/(1+D)}\rfloor\) to obtain the almost-sure improved return exponent \(A:=D/(1+D)>1/2\). In discrete time, at actual time \(n\), the Markov property and symmetry give
\[
 \sup_y P^n(x,y)\le C_\Delta
 \sqrt{P^{2\lfloor n/2\rfloor}(x,x)\ \sup_y P^{2\lceil n/2\rceil}(y,y)},\qquad
 \sum_y P^n(x,y)^2\le C_\Delta P^{2n}(x,x).
\]
The same inequalities with equal time splits hold continuously. Thus the probability of a triple collision from \(x\) at time \(n\) or \(s\) is bounded by the supremum transition probability times the squared row norm, at most \(C(G,x)n^{-3A/2-1/4}\) (respectively the continuous counterpart). It is summable because \(A>1/2\). For differing starts, apply Hölder to the three transition rows with exponent three; all vertices of the same realized graph have the same improved exponent, with start-dependent constants.

At the root, (1) gives a deterministic bound \(C n^{-A}\) on \(P^{2\lfloor n/2\rfloor}(o,o)\) outside an environment event of probability \(Cn^{-b/(1+D)}\). The return probability at \(2n\) is at most that at \(2\lfloor n/2\rfloor\) by spectral monotonicity. On the exceptional event use the universal \(C n^{-1/2}\) return bound, and therefore \(Cn^{-1}\) for triple collision. This gives summability after averaging over the environment as well, and similarly an integrable large-time continuous bound. In continuous time the number of exits from the triple diagonal has mean three times the expected time on it: every jump from the diagonal exits, and its conditional exit rate is exactly three. Every collision episode has such an exit almost surely, since the total clock is rate three. This proves the claimed finite annealed expected number of episodes and finishes the proof.