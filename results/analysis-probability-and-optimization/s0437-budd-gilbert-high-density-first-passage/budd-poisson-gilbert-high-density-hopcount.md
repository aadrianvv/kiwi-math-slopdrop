# The high-density passage time and hop count on a Poisson–Gilbert graph

Research draft, 18 December 2026. In [Budd's 2014 MathOverflow question 179717](https://mathoverflow.net/questions/179717/first-passage-percolation-on-a-random-geometric-graph-in-the-large-connectivity), the planar Poisson–Gilbert graph has unit connection radius and iid positive delays, and Question 2 asks if the high-density geodesic hop-rate is exactly \(2\). The high-density rate is instead \(2.172476\ldots\). The proof identifies the matching passage-time constant in every dimension \(d\ge2\).

The [Coletti–de Lima–Hinsen–Jahnel–Valesin shape theorem and finite-time branching limit](https://arxiv.org/pdf/2109.07813#page=2) are the closest direct prior. We use their Theorem 1.1. Their Theorem 1.2, for exponential delays, concerns bounded rescaled time, and does not exchange that limit with the large-distance limit. The finite exploration and oriented-percolation step below supplies a uniform forward-growth lower bound at fixed sufficiently high density. A related technique for a different regime/observable is [Penrose's high-dimension percolation comparison, §§6–8](https://doi.org/10.1214/aoap/1034968142). Searches for Budd's question, the hop constant, and a high-density time constant in the Poisson–Gilbert model found no prior matching statement.

## 1. Statement and upper-speed obstruction

Let \(d\ge2\), \(\Pi_\rho\) be a homogeneous Poisson process of intensity \(\rho\) in \(\mathbb R^d\), and join its vertices at distance less than one. Let the iid edge delay \(\tau\) be strictly positive, with a density continuous from the right at zero and \(a=f(0)>0\). Assume \(\mathbb E\tau^\eta<\infty\) for some \(\eta>2d+2\). The moment assumption is used only to import the shape theorem; it includes the exponential law in Budd's experiment. Let \(T_\rho\) be the passage metric, and define
\[
 M(\theta)=\int_{|z|<1}e^{\theta z_1}\,dz,\qquad
 \theta_*M'(\theta_*)=M(\theta_*),\qquad
 \beta=\frac{\theta_*}{M(\theta_*)}.
\]
The positive solution is unique: the derivative of \(\theta M'(\theta)-M(\theta)\) is \(\theta M''(\theta)>0\), its initial value is negative, and its limit is positive infinity by restricting to \(z_1>1/2\) (the integrand on its negative part is bounded in absolute value by \(1\)).

**Theorem.** For each sufficiently large \(\rho\), the shape theorem gives the deterministic limit
\[
 \kappa_\rho=\lim_{\substack{q\in\mathcal C_\rho\\ |q-p|\to\infty}}
 \frac{\rho a\,T_\rho(p,q)}{|q-p|},
 \qquad \lim_{\rho\to\infty}\kappa_\rho=\beta ,
\]
simultaneously for all starting vertices \(p\) in the infinite component \(\mathcal C_\rho\). For every \(\epsilon>0\) and each sufficiently large \(\rho\), almost surely for each such \(p\) and all sufficiently distant \(q\in\mathcal C_\rho\), every minimizing path has hop count \(H\) satisfying
\[
 (\theta_*-\epsilon)|q-p|\le H\le(\theta_*+\epsilon)|q-p|. \tag{1}
\]
The same conclusions hold from the Palm-added origin on the event it belongs to the infinite component. The order in this statement is distance tending to infinity at fixed sufficiently high density. It does not assert existence of a single hop limit at each fixed density. If those individual limits exist, their high-density limit is necessarily \(\theta_*\).

Write \(X=\rho a\tau\), and \(\phi_\rho(s)=\mathbb Ee^{-sX}\). For each \(s>0\),
\[
 \rho\phi_\rho(s)\longrightarrow s^{-1}.
 \tag{2}
\]
To see this, integrate using the density on a fixed small neighborhood of zero, change variables \(x=\rho a t\) there, use boundedness and continuity at zero, and bound the rest by \(\rho e^{-s\rho a \delta}\) for a small fixed \(\delta>0\).

For a Palm starting point \(p\), the expected number of self-avoiding \(k\)-edge paths with total \(X\)-weight at most \(t\) and endpoint \(q\) satisfying \((q-p)\cdot e\ge R\), for any unit vector \(e\), is at most
\[
 e^{-\theta R+st}\big[\rho M(\theta)\phi_\rho(s)\big]^k .
 \tag{3}
\]
Indeed the factorial moment formula for the independent Poisson vertices gives the \(k\)-fold volume integral in edge coordinates, and all \(k\) edge marks are independent on a simple path. In particular for every fixed \(\rho,t\), \(\theta=0\) and \(s\) sufficiently large show that the number of simple paths with weight at most \(t\) is finite almost surely. Thus a geodesic exists between connected vertices. Mecke over bounded boxes and a countable union allow any probability-one Palm starting-point conclusion to hold simultaneously for all Poisson vertices.

Fix \(\delta>0\) small, take \(\theta=\theta_*\), and take \(s>M(\theta_*)\) so close that \(s(\beta-\delta)<\theta_*\). By (2) the geometric factor in (3) is strictly below \(1\) at high density. Summing over \(k\) and over integer \(R\) shows that no far endpoint in the given direction is reached with \(X\)-weight \(\le(\beta-\delta)R\). Use a finite sufficiently fine net of directions, and bin the distance in \([R,R+1]\); every displacement in that bin has projection at least \((1-o_{\rm net}(1))R\) on one of the net directions. Taking arbitrarily small slack gives \(\liminf_{\rho\to\infty}\kappa_\rho\ge\beta\). This argument also prevents explosion without a tail-moment assumption.

For each large \(\rho\), the imported shape theorem gives the quoted uniform radial time limit from the infinite-component vertex nearest the origin: the theorem's filled ball uses nearest-component-vertex projection, which is the identity on those vertices. Its two inclusions give the upper and lower ratio bounds after rounding time to integers. The triangle inequality then changes the starting vertex to every other vertex of the same component at a bounded time cost each.

## 2. A near-optimal branching block with two exits

Fix a time-per-distance slack \(\varepsilon>0\). An auxiliary immortal branching random walk has births independently for each particle at intensity \(\lambda\,dz\,dt\) with displacement \(z\in B_r(0)\) and age \(t>0\), where \(\lambda<1,r<1\) will be chosen close to one. There are finitely many births in bounded time, dominated by a Yule process of per-particle rate \(\lambda|B_r|\). We use this process only for a finite block trial.

Write \(M_r(\theta)=r^d M(r\theta)\), \(\theta_r=\theta_*/r\), \(P=M_r(\theta_r)\), and \(m=M'_r(\theta_r)/P=1/\theta_r\). Take \(\gamma>0\) and an angle \(\varphi>0\) so small, and \(\lambda,r\) so close to one, that
\[
 \frac{1+\gamma}{\lambda Pm\cos\varphi}<\beta+\varepsilon/3 .
 \tag{4}
\]
The two directions used are \(e_+=(\cos\varphi,\sin\varphi,0,\ldots,0)\) and \(e_-=(\cos\varphi,-\sin\varphi,0,\ldots,0)\). Fix a small radius \(b>0\) with \(10b<r\).

Here is a supercritical reproduction stage in direction \(e\) from a particle in \(B(c,b)\). During one time unit seek its first child in \(B(c,b/2)\); absence gives zero offspring. The entire target ball is within range for every starting position, so the reset probability and the conditional uniform reset location are independent of that position. Starting from the reset child at time one, retain the generation-\(k\) descendants born by time \(t_k=(1+\gamma)k/(\lambda P)\) that lie in \(B(c+km e,b)\). Particles at generation \(k\) are retained as leaves, without expanding them in this stage; the artificial delay to the next stage boundary only increases elapsed time.

The expected number of such descendants, conditional on a reset location \(z_0\), is
\[
 \frac{(\lambda t_k)^k}{k!}
 \int_{B_r^k}\mathbf1\left\{z_0+\sum_{j=1}^k z_j\in B(c+km e,b)\right\}\,dz_1\cdots dz_k .
\]
Under the single-step tilt with density \(e^{\theta_r z\cdot e}/P\) on \(B_r\), the mean step is \(m e\), and the inverse tilt on the target event is \(P^k e^{-k+O(1)}\), uniformly for \(z_0\in B(c,b/2)\). The target event has probability at least \(c_1 k^{-d/2}\) uniformly in those \(z_0\). For completeness, the tilted step has bounded density and is nondegenerate. Its centered characteristic function is square integrable by Plancherel, has modulus strictly below one off zero, tends to zero at infinity, and equals \(1-\xi^\top\Sigma\xi/2+o(|\xi|^2)\) at zero with \(\Sigma>0\). Fourier inversion splitting into a neighborhood of zero and its complement (the latter bounded by an exponentially small factor times the \(L^2\) norm) gives the Gaussian local limit for the scaled density, uniformly at bounded unscaled offsets. This proves the target estimate.

By Stirling, the resulting unconditional expected offspring is at least \(c_2(1+\gamma)^k k^{-(d+1)/2}\). Fix \(k\) large enough for this to exceed one and for \((1+t_k)/(km\cos\varphi)<\beta+\varepsilon/2\). Offspring counts are identically distributed, independent of the parent location by the reset and independent across different retained leaves and stages. Each count is finite; repetition on successive deterministic port centers \(c+j km e\) gives a supercritical Galton–Watson process with survival probability \(p_0>0\). Every ancestry followed within a stage, and every source expanded for it, lies within \(k+2\) of that stage's starting center. Selection of leaves does not expose their own future descendants.

We spell out the resulting block trial with a uniform dependence range. Choose fixed \(B>k+10\). A block is in the slab \(0\le x_1<L\) with an input port \(B(-3b e_1,b)\) just to its left. From any input particle, a finite sequence of small balls centered along the horizontal axis, with gaps \(<r/2\), moves to a seed region within \(B(B e_1,b/2)\). The first ball can have center \(2b e_1\). Each birth into the next small ball occurs at a fixed positive rate independent of the current location in its designated ball; allocate a deterministic time to each step so the finite sequence succeeds with arbitrarily high probability. Now obtain \(2J\) children within \(B(B e_1,b)\) of the last seed using its birth process for a sufficiently long fixed time. This succeeds with arbitrarily high probability; the children have independent future subtrees. Use \(J\) in each of the two directions and run \(N\) successive stages. Each family survives \(N\) stages with probability at least \(1-(1-p_0)^J\); choose \(J\) first, with any prescribed failure tolerance. From one final leaf per direction use another bounded horizontal sequence of balls to reach the respective ideal exit port of radius \(b/2\), centered at
\[
 (L-3b)e_1\pm Y e_2,\qquad L=2B+Nkm\cos\varphi,\quad
 Y=Nkm\sin\varphi.
\]
The starting centers for the final horizontal sequences have first coordinate \(L-B\). The last expanded vertex may be taken in a small ball centered at \(L-7b\); it is at distance \(<r\) from the final port. All intermediate expansions other than the input stay at \(x_1\le L-5b\) and all births used stay inside the slab with strictly positive margin from its ends. Terminal port points are never expanded in this trial. The actual next-stage ports will be the balls of radius \(b\) at those same centers.

The time allowances \(A,A'\) before and after the \(N\) stages are fixed independently of \(N\). Thus, by taking \(N\) large, the whole trial deadline \(T=A+N(1+t_k)+A'\) satisfies \(T/L<\beta+\varepsilon\). We can also choose \(Y>4B\): all particles used lie within \(|x_2|<2Y\) with positive margin, and the other transverse coordinates have an \(O(B)\) bound. All ideal path searches can be restricted to this bounded spatial box and the just-specified safe first-coordinate regions. Finally impose a deterministic cap \(K\) on the number of retained particles and expanded sources in the whole trial. The uncapped procedure is a finite-time subtree (padding time or delaying a fresh leaf can only reduce its size relative to the unrestricted age process), so this loses arbitrarily small probability. Hence, for any chosen \(\delta>0\), there is such a finite, capped two-exit trial with failure probability at most \(\delta\), **uniformly over the input position**. While its sizes depend on \(\delta\), the transverse overlap in units of \(Y\) does not. All preliminary/final expansion clocks are attached to fresh individuals, and there is only one expansion per individual; assigning an expansion time no earlier than the time its label was reached always keeps the true path length below the scheduled time.

## 3. The branching blocks transfer at fixed large density

Place a block at each site \((i,j)\) of the oriented lattice \(i+j\) even, with displacement \(iL e_1+jY e_2\) and arrows to \((i+1,j\pm1)\). We work first in the forward cone from \((0,0)\). Test sites in increasing level, and within one level in a fixed order. Only test a site if some successful predecessor has supplied a root from its input port (choose one root), except for the initial site, for which use any Poisson point in its port if nonempty. Conditioning on all Poisson point locations is convenient.

Choose a fixed fine spatial cube mesh of side \(h\) within each translated block. Use only cells contained in its slab and transverse bounding box, chosen large enough in the remaining coordinates that the ideal trial has strictly positive margin. Take \(h\) so small that each ideal spatial region actually used is covered by these cubes, the input/output margins above are preserved under coordinate errors at most \(\sqrt d\,h\), and \(r+2\sqrt d\,h<1\). The density event \(G_{i,j}\) requires that every such mesh cube has at least \(\lambda'\rho h^d\) points, for some fixed \(\lambda<\lambda'<1\). Each event has probability tending to one, by a finite number of Poisson concentration bounds. These events may overlap within a level but depend on disjoint Poisson regions across levels, or across any within-level sets of sites more than five units apart in \(j\). In particular the field is finite-range dependent with a range independent of the trial failure tolerance.

Here is a uniform conditional transfer at a good site. A query is expansion from one actual source; seen marks are exposed only on edges incident to that source. Disallow all such sources from previous tests in the same slab when choosing vertices for this test, and disallow all current trial labels already retained/expanded. The previous blocks whose expanded vertices could lie in the present slab box are only a bounded number of near neighbors at the same level. They contribute at most \(O(K)\) excluded vertices. Sources in earlier levels never queried an edge into the present slab. The designated root lies in the preceding slab, is in a port disjoint from all other input ports at its level, and never served as an expansion source in the present slab. Thus the queried edges between the current source and the still eligible points have entirely fresh independent marks. This remains true if an eligible point earlier appeared merely as a target: the earlier exposures were incident to a now forbidden expansion source, not between two unexpanded labels. Previous tests that failed after a query likewise charge only their own expanded sources.

Keep an auxiliary ideal location within the actual point's mesh cube (initially the root itself). For each cube whose points all lie at distance less than one from the actual source, choose exactly \(\lfloor\lambda\rho h^d\rfloor\) eligible labels, possible for all large \(\rho\) on \(G_{i,j}\). Expose their \(X\)-marks in \([0,T]\) and independently jitter the present marks uniformly inside the cube. The resulting marks with auxiliary locations in each cube converge in total variation to a Poisson process of intensity \(\lambda\,dz\,dt\) there on ages \([0,T]\). Indeed the success probability for one mark is \((T+o(1))/\rho\) by continuity of \(f\) at zero, the conditional rescaled mark density converges uniformly to \(1/T\), and the binomial count converges in total variation to \(\operatorname{Pois}(\lambda h^d T)\). The choices of eligible labels are made before revealing their fresh marks, so the bound is uniform conditional on the entire past and the locations. Different cubes use disjoint edges. With the mesh slack, every ideal target within distance \(r\) and in the trial's allowed regions lies in a queried cube, regardless of the source's within-cube mismatch. Restrict the coupled Poisson births to those ideal-target conditions; exterior marks can be discarded. Matched marks identify distinct actual labels, since each query uses distinct labels and newly retained labels are subsequently removed from eligibility.

By sequential coupling over at most \(K\) expansions, the capped ideal trial can therefore be implemented with probability of disagreement \(o_\rho(1)\) uniformly at every good tested site. A matched ideal birth age gives that actual edge's \(X\)-weight; any artificial wait or unused time interval in the trial only makes the actual path faster. Exits lie in the true ports by the \(b/2\)-to-\(b\) slack, and no expansion of an actual vertex can take place in the terminal port band. The tested block succeeds with conditional probability at least \(1-\delta-o_\rho(1)\), irrespective of the previously chosen root or earlier explorations. It supplies paths to both child ports with \(X\)-cost at most \(T\).

To see the percolation comparison explicitly, for each attempted site let \(p\) be the conditional probability of the actual success given the past and all locations. With an independent new uniform \(U'\), assign \(U=pU'\) on success and \(U=p+(1-p)U'\) on failure. For sites not attempted assign an independent uniform directly, enumerating all sites in the cone. The \(U\)'s are iid uniform conditional on all locations, by induction in the test order. Consequently every reachable site with \(G_{i,j}=1\) and \(U_{i,j}\le1-2\delta\) succeeds for all large \(\rho\). The field of these two conditions is finite-range dependent and has marginals at least \(1-2\delta-o(1)\). Extend the unused indices by independent uniforms if needed. By [Liggett–Schonmann–Stacey, *Domination by product measures*](https://doi.org/10.1214/aop/1024404279), a fixed finite-range dependent field with marginals sufficiently near one dominates iid site percolation with parameter near one. Orienting the square lattice by the arrows above, such iid percolation has positive probability of an infinite open path from the initial site. The bound on the dependence range is fixed before choosing \(\delta\). The initial input port is independent of all density events and has positive probability of being nonempty. The uniforms are independent of the positions, including this port. On the resulting positive-probability event an infinite concatenation of successful trials exists in the real graph.

After \(i\) blocks the concatenated route has \(X\)-cost at most \(iT\) and endpoint first coordinate \(iL+O(1)\). Its root lies in the unique infinite component. The deterministic shape limit therefore implies \(\kappa_\rho\le T/L<\beta+\varepsilon\), on a positive probability event and hence deterministically, at each sufficiently large \(\rho\). Together with (3), this proves the time-constant claim. The argument does not infer a shape limit from finite-time weak convergence.

## 4. The hop constraint and the planar value

Fix \(\epsilon>0\) smaller than \(\theta_*\), and let \(b_-=\theta_*-\epsilon\), \(b_+=\theta_*+\epsilon\). In (3) take \(\theta=\theta_*\) and \(s_\pm=b_\pm/\beta\). At the limiting time \(t=\beta R\), for \(k=b_\pm R\), the per-\(R\) exponent as \(\rho\to\infty\) is
\[
 s_\pm\beta-\theta_*+b_\pm\log\!\left(M(\theta_*)/s_\pm\right)
 =b_\pm-\theta_*+b_\pm\log(\theta_*/b_\pm)<0 .
\]
For \(s_-\), the limiting geometric factor exceeds one, so the same upper exponential bound works for all \(k\le b_-R\) after summing \(O(R)\) terms. For \(s_+\) it is below one, so summing all \(k\ge b_+R\) costs a bounded geometric factor. Continuity and (2) retain strictly negative exponents at all sufficiently large \(\rho\), with time threshold \((\beta+\delta)(R+1)\) and projection threshold \((1-\delta)R\), for a small fixed \(\delta>0\) and a harmless \(O(1)\) rounding in the hop thresholds. A finite direction net and summation over the integer distance bins give the result by Borel–Cantelli and Mecke. The already proved high-density time constant and the uniform shape theorem ensure that each far geodesic lies below the time threshold. This proves (1).

For the added Palm root, its finitely many neighbors in the original infinite component provide all potential first steps of a simple route to that component. Other newly attached components are finite (there are only finitely many neighbors). The minimum of finitely many bounded-cost translates of the old rooted time limits gives the same time limit from the added root, and (3) applies to that root directly for the hop bounds.

Finally in \(d=2\), termwise integration yields
\[
 M(\theta)/\pi=\sum_{j\ge0}\frac{(\theta^2/4)^j}{j!(j+1)!}.
\]
At \(\theta=2\), \((2M'(2)-M(2))/\pi=-1+\sum_{j\ge1}(2j-1)/(j!(j+1)!)<0\): the \(j=1\) term is \(1/2\), the tail starts at \(1/4\), with successive ratios at most \(5/36\). Thus \(\theta_*>2\) rigorously. The series gives \(\theta_*\simeq2.17247615\) and \(\beta\simeq0.40249607\). In particular the literal exact-two prediction fails already for exponential edge delays; even the lower and upper large-distance hop rates both tend to this different constant.
