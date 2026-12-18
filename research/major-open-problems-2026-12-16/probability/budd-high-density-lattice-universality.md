# The Budd constants are the same on fine deterministic lattices

Research companion, December 18, 2026. Budd's September 2014 follow-up to [MathOverflow Q179717](https://mathoverflow.net/questions/179717/first-passage-percolation-on-a-random-geometric-graph-in-the-large-connectivity) asks whether the high-density answer depends on the Poisson locations, and specifically suggests a deterministic square grid. We prove that it does not for grids, after normalizing by actual point density. This is a companion to [the Poisson–Gilbert theorem](budd-poisson-gilbert-high-density-hopcount.md), not a claim for arbitrary point patterns with only a mean density. Penrose's [spread-out percolation comparison](https://doi.org/10.1214/aoap/1034968142) concerns bond criticality and is a relevant constructional precursor, not the weighted time and hop constants. Focused spread-out first-passage searches did not locate the following equivalence.

**Theorem.** Fix \(d\ge2\), place vertices on \(\delta\mathbb Z^d\), and connect pairs at Euclidean distance less than one. Give the edges independent positive times \(\tau\) with density continuous at zero, \(a=f(0)>0\), and \(\mathbb E\tau^p<\infty\) for some \(p>2d+2\). Put \(\rho=\delta^{-d}\) and write \(\mu_\delta\) for the time norm with **scaled** edge costs \(X=\rho a\tau\), measured in the physical Euclidean coordinates. With
\[
 M(\theta)=\int_{|z|<1}e^{\theta z_1}\,dz,\quad
 \theta_*M'(\theta_*)=M(\theta_*),\quad
 \beta=\theta_*/M(\theta_*),
\]
we have \(\sup_{|e|=1}|\mu_\delta(e)-\beta|\to0\) as \(\delta\downarrow0\). For each \(\varepsilon>0\), at every sufficiently small fixed \(\delta\), almost surely all sufficiently far geodesics from any fixed lattice vertex have hop count between \((\theta_*-\varepsilon)\) and \((\theta_*+\varepsilon)\) times their physical displacement. As in the Poisson case, a separate fixed-\(\delta\) hop limit is not asserted. In the plane the outer high-density hop limit is \(2.172476\ldots\), just as for Poisson sites.

## 1. Fixed-lattice time norm and the lower bound

For completeness the usual shape proof needs no isotropy here. At any fixed \(\delta<1\) the graph contains the nearest-neighbor lattice. Kingman's theorem along each rational ray gives the deterministic passage rate, since all nonzero lattice translations are ergodic on the iid edges and passage time is subadditive and integrable. The expectations have the same limits by \(L^1\) convergence. Symmetry of the undirected costs, subadditivity of expected times, and homogeneity extend this ray function to a symmetric subadditive positively homogeneous function on \(\mathbb R^d\), Lipschitz for each fixed \(\delta\) by the nearest-neighbor expected-cost bound. To check the uniform shape conclusion, work at dyadic \(R\) in lattice coordinates on \(\{R\le |x|\le2R\}\). Approximate \(x/R\) by a fixed finite rational \(\eta\)-net. For each net point use a nearby integer multiple of an integer ray vector as an anchor. Connect each \(x\) to its anchor along a deterministic coordinate path of \(O_d(\eta R+1)\) nearest-neighbor edges. With \(p>2d\), the \(p\)-th centered moment of the sum of those independent times is \(O_{\delta,p}((\eta R+1)^{p/2})\) by the usual moment inequality for independent centered sums. A union bound over \(O_d(R^d)\) paths shows that the probability some path exceeds its mean by \(\eta R\) is \(O_{\delta,\eta}(R^{d-p/2})\), summable over dyadic \(R\). Compare \(T(0,x)\) and its anchor by the triangle inequality and then let a countable \(\eta\downarrow0\). Rescale to physical coordinates. This proves the uniform shape statement once the rate is positive.

For any direction \(e\), the expected number of self-avoiding \(k\)-edge paths with endpoint projection at least \(R\) and total cost at most \(t\) is bounded by
\[
 e^{-\theta R+st}
   \left[\phi_\rho(s)
     \sum_{\substack{z\in\delta\mathbb Z^d\\0<|z|<1}}
          e^{\theta z\cdot e}\right]^k ,
 \qquad \phi_\rho(s)=\mathbb E e^{-sX}.
\]
This follows by counting displacement sequences and using independent weights on a simple path. Riemann sums with factor \(\rho^{-1}\) converge to \(M(\theta)\) uniformly over the compact set of directions, and \(\rho\phi_\rho(s)\to1/s\) by the argument in the Poisson theorem. At any fixed \(\delta\), taking \(s\) large makes the bracket at \(\theta=0\) smaller than one, showing finite numbers of paths of bounded cost and hence existence of geodesics. Taking \(\theta>0\) and sufficiently small \(t/R>0\) gives positivity of the rate. More precisely at \(\theta=\theta_*\), for \(t=(\beta-\eta)R\), choose \(s>M(\theta_*)\) close enough that \(st/R<\theta_*\), and take \(\delta\) small. A union bound over integer distance shells, summed path lengths, and a finite net of directions gives \(\liminf_{\delta\downarrow0}\inf_e\mu_\delta(e)\ge\beta\), in the same manner as §1 of the Poisson theorem.

## 2. Transfer the branching blocks and handle lattice anisotropy

We use the exact finite two-exit branching trial of §§2–3 of the Poisson proof. For any time slack \(\eta>0\), the block has physical longitudinal length \(L_b\), transverse shift \(Y_b\), and time budget \(T_b<(\beta+\eta)L_b\). Its wedge angle \(\varphi>0\) can be taken arbitrarily small independently of the slack; \(Y_b/L_b\le\tan\varphi\). By first choosing failure tolerance small and then the block parameters as in that proof, its capped trial succeeds with probability arbitrarily near one, uniformly in the input point of its port.

For a fixed fine cube mesh of side \(h\) in the rotated block, every cube contains \(\rho h^d+O_{h,d}(\delta^{1-d}+1)\) lattice vertices, uniformly under translations and rotations. To see the count, surround the selected points by their disjoint lattice unit cells of side \(\delta\) and bound both errors by the volume of a width \(O_d(\delta)\) neighborhood of the cube boundary. Thus at large \(\rho\) every mesh cube satisfies the occupancy inequality used in the Poisson proof, deterministically. Each query can still exclude the \(O(1)\) forbidden old expansion sources and all current trial labels, and select exactly \(\lfloor \lambda \rho h^d\rfloor\) eligible vertices. As before, only edges incident to the fresh source are observed, earlier slabs only queried their own targets, and preceding-port roots are never expanded in their earlier slabs. Fresh times in a cube and the uniform auxiliary jitters couple to the same Poisson births on space/age cubes in total variation, since this step depends only on the number of eligible edges and the small-time law. All errors are uniform in the rotated block locations and availability history. The conditional-uniform marking device of the Poisson proof now dominates an iid high-density oriented site process without any random lower-occupancy field. The initial port has a lattice vertex for sufficiently small \(\delta\). So with positive probability there is an infinite route of block cost at most \(T_b\) per step.

For a block aimed in direction \(e\), its endpoint \(q_i\) after \(i\) blocks satisfies
\[
 q_i/(iL_b)= e+v_i+o(1),\qquad v_i\perp e,\quad |v_i|\le \tan\varphi,
 \qquad T(\text{root},q_i)\le iT_b
\]
in the scaled times. The shape theorem from §1 and compactness give at least one vector \(z_e\) with \(|z_e-e|\le\tan\varphi\) and \(\mu_\delta(z_e)\le\beta+\eta\). The rate function is deterministic, so positive probability of an infinite route suffices for this deterministic implication. The block parameters and sufficient smallness threshold for \(\delta\) are independent of \(e\), by rotation of the ideal trials and the uniform cube count.

To convert this near-direction statement to the exact-direction statement without assuming uniform Lipschitz constants a priori, first run it for \(\{\pm e_j:1\le j\le d\}\). Their \(2d\) vectors \(z_{\pm e_j}\) have convex hull containing \((1/\sqrt d-\tan\varphi)B_2^d\): in each unit direction the support function is at least the largest absolute coordinate minus \(\tan\varphi\). By convexity and homogeneity of \(\mu_\delta\),
\[
 \sup_{|e|=1}\mu_\delta(e)\le
 C:=\frac{\beta+\eta}{1/\sqrt d-\tan\varphi}.
\]
For \(\varphi\) small this is bounded independently of \(\delta,\varphi\). Now for any target \(e\), \(\mu_\delta(e)\le\mu_\delta(z_e)+C|e-z_e|\le\beta+\eta+C\tan\varphi\). Send the freely chosen slack and angle to zero. This also explains why no exact lattice isotropy is required.

## 3. Hop counts

Apply the displaced-path first moment in §1 with \(\theta=\theta_*\) and \(s=(\theta_*\pm\varepsilon)/\beta\), using \(\varepsilon<\theta_*\). At hop count \(k=(\theta_*\pm\varepsilon)R\) and budget \(\beta R\), the limiting exponent divided by \(R\) is
\[
 b-\theta_*+b\log(\theta_*/b)<0,\qquad b=\theta_*\pm\varepsilon.
\]
At the lower cutoff the per-hop factor is \(>1\), so sum over all smaller hop counts; at the upper cutoff it is \(<1\), so sum the geometric tail. With small slack in both directions and sufficiently small \(\delta\), the exponent stays negative uniformly over direction and all the integer shells, exactly as in the Poisson proof. Then Borel–Cantelli excludes these extreme hop counts for every sufficiently distant endpoint with cost below \((\beta+\eta)|q|\). Uniform shape and the time-norm result place every geodesic within that budget. A countable union over lattice starting vertices gives the joint assertion.
