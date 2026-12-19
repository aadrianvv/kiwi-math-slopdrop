# Poisson–Voronoi cell diameters: the two-hole tail and a Gumbel limit

Let \(\Phi\) be a stationary unit-intensity Poisson process on \(\mathbb R^d\), \(d\ge2\) fixed. Write \(K_p=\operatorname{Vor}_{\Phi}(p)\), \(D_p=\operatorname{diam}K_p\), and let \(D_0\) have the typical-cell Palm law (an extra point at 0). Put \(p(r)=\Pr(D_0>2r)\). Then
\[
 p(r)\asymp_d r^{d(3d-2)/2}\exp(-2\kappa_dr^d),\qquad
 \frac{p((r^d+t/(2\kappa_d))^{1/d})}{p(r)}\longrightarrow e^{-t}
 \quad(t\in\mathbb R).
\]
For \(W_N=[0,N^{1/d}]^d\), if \(Np(r_N)\to\tau\in(0,\infty)\), then \(\sum_{p\in\Phi\cap W_N:\,D_p>2r_N}\delta_{p/N^{1/d}}\) converges to a **simple** Poisson process of intensity \(\tau\) on the unit cube. In particular with \(M_N=\max_{p\in\Phi\cap W_N}D_p\) and \(\beta_N=2\kappa_d r_N^d\) at \(Np(r_N)=1\),
\[
 \frac{\kappa_d}{2^{d-1}}M_N^d-\beta_N\ \Rightarrow\ {\rm Gumbel},
 \qquad
 \beta_N=\log N+\frac{3d-2}{2}\log\log N+O_d(1).
\]
This proof gives a bounded additive term; the [exact-tail companion](chenavier-poisson-voronoi-diameter-exact-tail-constant.md) identifies it explicitly. Conditional on \(D_0>2r\), the cell \(r^{-1}K_0\) is, in Hausdorff distance, close in probability to some segment \([-u,u]\), \(u\in S^{d-1}\), **with the nucleus near its midpoint**, not its tip.

**Scope and priority.** [Hug–Schneider 2007, Theorems 1–3 and examples (3) and (4)](https://home.mathematik.uni-freiburg.de/rschnei/Asymp.Shapes.pdf#page=11) give a general variational theory and treat the diameter for a stationary *hyperplane* zero cell, and the nucleus-centered outradius for the *Voronoi* typical cell. Their general principles already yield the logarithmic diameter tail/shape once the corresponding flower minimizer is identified. [Calka–Chenavier 2014, Theorem 1(2c) and Lemma 1](https://arxiv.org/pdf/1304.0170#page=3) give Gumbel for the nucleus-centered Voronoi outradius and use the elementary upper comparison of diameter by twice that radius for localization. [Calka–d’Errico–Enriquez, Theorems 1 and 3](https://arxiv.org/pdf/2511.11189#page=3) give the sharp outradius tail and its nontrivial extremal index. The present statistic is the actual supremum of distances between two cell points. The sharp polynomial scale, tail ratio and absence of clusters for this different statistic are the main claims; they are not consequences of the earlier outradius results. No fixed-\(N\) binomial claim.

## 1. The deterministic two-hole saddle

For the Palm cell around \(p\), a point \(x\) belongs to the cell exactly when the open ball \(B(x,|x-p|)\) contains no other points. For a pair \(x,y\), use
\[
 m=(x+y)/2-p,\qquad \ell=|x-y|/2,\qquad u=(x-y)/|x-y|.
\]
Write \(V_p(x,y)\) for the union volume of the two protecting balls. Project \(p\) onto the segment \([x,y]\): both radii weakly decrease, with at least one decreasing strictly unless \(p\) is already on that segment. The two shrunken balls have disjoint interiors and radii adding to \(2\ell\). By strict convexity of \(t^d\),
\(V_p(x,y)\ge2\kappa_d\ell^d\), with equality only if \(p=(x+y)/2\). For strictness when the projection changes \(p\), the larger ball adds positive volume outside the two shrunken balls: choose a boundary point of that shrunken ball away from the touching point and the other shrunken ball (if a shrunken radius is zero, use a small region on its side of the common tangent plane).

Uniformly for \(|m|\le\delta\ell\) and small fixed \(\delta>0\),
\[
 2\kappa_d\ell^d+c_d\ell^{d-2}|m|^2
  \le V_p(x,y)\le 2\kappa_d\ell^d+C_d\ell^{d-2}|m|^2 .              \tag{1}
\]
Indeed the total of the individual volumes has these bounds by the Hessian of \(|\cdot|^d\) at \(\pm\ell u\). Write \(m=m_\parallel u+m_\perp\). The excess of the two radii over \(2\ell\) is at most \(C|m_\perp|^2/\ell\), by the square-root inequality at \(\ell\pm m_\parallel\). Two balls of comparable radii \(r\) whose radii sum exceeds the center distance by \(h\) have intersection at most \(C_d r^{(d-1)/2}h^{(d+1)/2}\) when \(0<h\ll r\): their intersection lies in a spherical cap of height at most \(h\), as seen by projecting on their axis. Thus the loss in (1) is at most \(C|m_\perp|^{d+1}/\ell\), absorbed for small \(\delta\). Away from this small neighborhood of \(m=0\) but on bounded normalized pairs, strictness and compactness give a fixed positive gap in \(V_p/\ell^d\).

Set \(s=r^{1-d}\), \(a=r^{-(d-2)/2}\), and \(\gamma=d(3d-2)/2\). At the saddle, \(\ell-r\) has scale \(s\) and \(|m|\) has scale \(a\). On each fixed multiple of this window both \(\kappa_d(|x-p|^d+|y-p|^d)\) and \(V_p(x,y)\) differ from \(2\kappa_dr^d\) by \(O(1)\). Also \(|x-p|+|y-p|-|x-y|=O(a^2/r)=O(s)\).

## 2. A grid, sharp tail order, and two-candidate control

Use an absolute mesh \(s\) in each center coordinate. Rounding an actual witness requires only that the rounded open balls with radii decreased by a fixed \(C_ds\) be empty. On \(|x-p|,|y-p|\le C r\) this changes the void exponent by \(O(1)\). A bounded number of lattice directions controls witnesses outside this range: if the cell reaches distance \(Cr\), convexity gives an empty ball centered at distance \(Cr\), and a fixed directional net gives a detector ball of radius \(Cr/2\). Take \(C\) so large that these events have probability \(O(e^{-(2\kappa_d+c)r^d})\).

For the upper bound sum the rounded pair void probabilities over \(\ell\ge r-O(s)\). A grid sum is bounded by \(O(s^{-2d})\) times the corresponding integral over enlarged regions, since on bounded normalized pairs the union volume varies by \(O(r^{d-1}s)=O(1)\) within each grid box (each ball changes by at most a shell of thickness \(O(s)\)). In the coordinates \(m,\ell u\) the ordinary polar factor is \(\ell^{d-1}\). The \(\ell\)-integral of \(\ell^{d-1}e^{-2\kappa_d\ell^d}\) from \(r-O(s)\) is \(O(e^{-2\kappa_dr^d})\); the quadratic in (1) gives \(O(a^d)\). Thus the bound is \(O(s^{-2d}a^d e^{-2\kappa_dr^d})=O(r^\gamma e^{-2\kappa_dr^d})\). The fixed gap handles the rest of the bounded normalized domain. The same calculation gives, with a factor \(\epsilon_M\to0\), the upper bound for the event that there exists a diameter-exceeding witness with \(\ell-r>Ms\) or \(|m|>Ma\): the radial and Gaussian tail integrals give this uniformly as \(r\to\infty\).

We record a two-candidate bound also used for the spatial extremes. Suppose both pairs of grid centers lie in the \(M\)-saddle window (allow the \(O(s)\) rounding margins), relative to hosts \(p\) and \(p'\), and match in order with \(h=|x-x'|+|y-y'|\le\delta r\). Use either exact or rounded-down radii, consistently. Require both hosts to miss the other pair's open balls, as is necessary for actual witnesses. Write \(A,A'\) for the two unions of these balls. Then
\[
              |A'\setminus A|\ \ge\ c_d r^{d-1}h-C_{M,d}.              \tag{2}
\]
To see this, each matching pair of balls has symmetric difference at least \(c_dr^{d-1}\) times its center displacement: slice by lines parallel to that displacement in a common central transverse disk of radius \(c r\). The intervals overlap, and the measure of their symmetric difference is at least twice the displacement, even if the radii differ. The sum of the directed differences for matching pairs is half the sum of their symmetric differences plus half their change in summed individual volumes, the latter \(O_M(1)\). In passing to \(|A'\setminus A|\) subtract the two cross intersections and the overlap within \(A'\). Mutual host exclusion gives
\[
 \big|\,|x'-p'|-|x-p|\,\big|\le |x'-x|+O(s)
\]
and similarly for \(y\), since \(p\) misses the new and \(p'\) misses the old ball. Hence every cross excess of the radii sum over center distance is \(\le C h+O_M(s)\). By the cap bound in §1 their total cost is \(O(r^{(d-1)/2}(Ch+C_Ms)^{(d+1)/2})\), at most a small multiple of \(r^{d-1}h\) plus \(O_M(1)\) by choosing \(\delta\) sufficiently small. The within-pair overlap obeys the same bound at \(h=0\). This proves (2).

For the lower bound fix \(p=0\), restrict to one sufficiently narrow angular cap for \(u\), \(|m|\le a\), and \(r+c_1s\le\ell\le r+c_2s\) with \(c_2-c_1\) a sufficiently large dimensional constant. The number of grid pairs is \(\asymp r^\gamma\) if fixed constant margins are allotted to the boundaries. For example, round a smaller continuous saddle window contained in the stated one with each of its angular, midpoint and halfseparation margins larger than the rounding error, then compare its volume to a grid-box volume. Each true protecting union is empty with probability \(\asymp e^{-2\kappa_dr^d}\). All pairs within the narrow cap match with \(h\le\delta r\). By (2), given the emptiness for one pair, the sum of probabilities of the other grid-pair emptiness events is \(O(1)\), since \(\sum_{z\in\mathbb{Z}^{2d}}\exp(-c|z|)<\infty\). The second moment of the count is therefore \(O\) of its first moment; Cauchy–Schwarz gives the claimed matching lower bound.

## 3. Shape and the exact tail ratio

Scale the diameter threshold to 2, making the input intensity \(\lambda=r^d\). Conditional on diameter \(>2\), the scaled saddle bounds supply a witness pair close to \(u,-u\) for some \(u\), and any additional cell point outside a fixed neighborhood of \([-u,u]\) would cost a positive extra void volume. Here is the strictness in that assertion. If \(B(z,|z|)\subset\overline B(u,1)\cup\overline B(-u,1)\), its interior must be in just one of these two tangent balls (it is connected and does not contain 0). Containment there implies \(|z\mp u|+|z|\le1\), hence \(z\in[0,\pm u]\). On a bounded domain, compactness gives a uniform extra positive volume for any \(z\) a fixed distance from the segment and \(x,y\) sufficiently close to \(u,-u\). Round all three centers on the earlier mesh in original coordinates; the polynomial number of triples with cost at least \((2\kappa_d+c)\lambda\) is negligible compared with the lower bound in §2. The far-radius bound excludes unbounded normalized locations. This proves the claimed midpoint-segment shape convergence.

Once the cell is within \(\delta\) of this unit-radius segment, every pair witnessing diameter \(>2\) has its two points close to \(u,-u\), up to exchange: their transverse components are \(O(\delta)\), their projections lie within \([-1-\delta,1+\delta]\), and the projection difference must be at least \(2-O(\delta^2)\). Consequently **all** witness pairs' protecting unions contain \(B(u,1-C\delta)\cup B(-u,1-C\delta)\), and a fixed chosen witness pair's union is of volume at most \(2\kappa_d+O(\delta)\). Now superpose an independent process of intensity \(\Delta\ge0\) in the scaled coordinates. An old chosen pair survives if its protecting union gets no new atoms, and survival of any pair requires the common core to get no new atoms. These bounds on the conditional probability of preserving diameter \(>2\), followed by \(\delta\downarrow0\), give \(e^{-2\kappa_d\Delta}\), since adding atoms cannot make a former failure into a success. Apply this also at \(\lambda+\Delta\) and take a reciprocal for negative shifts. This gives the asserted tail ratio with \(\Delta=t/(2\kappa_d)\).

## 4. Host anti-clustering, Poisson convergence, and the maximum

Retain a nucleus if it has an actual witness in the \(M\)-saddle window and \(\ell>r\). The retained test is measurable locally in \(B(p,3r)\) for large \(r\), since all relevant protecting balls are inside it. For each fixed \(C_0,M<\infty\), under two planted hosts at 0 and \(p'\),
\[
 \int_{|p'|\le C_0r}
   \Pr^{0,p'}(\text{both hosts retained})\,dp'=o(p(r)).               \tag{3}
\]
To prove this use their rounded witness pairs. If they cannot be matched with total displacement at most \(\delta r\) even after a swap, the normalized union of the four balls costs at least \(2\kappa_d+c_\delta\). In the compact limiting configurations each pair is a pair of unit balls tangent at its own host. Equality of the union volume with \(2\kappa_d\) would make the two closed unions equal, and their two disjoint interior components would then make the unordered pairs of centers equal. The fixed gap and the polynomial number of grid pairs, including the \(O(r^d)\) host integration range, are negligible.

For matched pairs (2) applies, but we further gain a **host slab**. Mutual exclusion from the rounded balls gives \(\big||x-p'|-|x|\big|\le 2h+O(s)\), and likewise at \(y\). Taking square differences and subtracting these two bounds yields \(|p'\cdot u|\le C(h+s)\) because \(\ell\asymp r\). For fixed \(x',y'\) the \(p'\)-integration is also restricted to a ball of radius \(O_M(a)\) about their midpoint. Its available volume is at most \(C_M a^{d-1}(h+s)\). Summing grid extensions with the exponential penalty in (2) gives \(O_M(sa^{d-1})=o(1)\) times the single-host first grid moment. That moment is \(O_M(p(r))\) by the matching tail bounds, proving (3).

Partition \(W_N\) into cubes of side \(r=r_N\). Indicators of occupancy by a retained host have a dependency graph of bounded degree by locality. The summed products of nearby occupancy probabilities are \(O(Nr^d p(r)^2)=o(1)\) by Mecke and \(Np(r)\to\tau\). The sum of joint occupancies of nearby distinct cubes, and the expected excess from multiple retained hosts in a cube, are \(o(1)\) by the two-point Mecke formula and (3). Local-dependence Poisson approximation therefore gives the spatial Poisson law with its actual retained mean measure, up to \(o(1)\); for spatial categories use any fixed finite partition with null boundaries and approximate positions by their cube locations. By §2 the probability of any omitted host is at most \(O(\tau\epsilon_M)+o(1)\); send \(M\to\infty\) to obtain the simple Poisson process of all exceedances.

Finally \(p(r)\) is continuous. The cell is almost surely a finite polytope; for a specified pair of contact tuples each distinct-vertex distance has no positive atoms, by absolute continuity and the change to a common radial scale of the finitely many defining nuclei (the distance is homogeneous of degree one and scales nontrivially). Countably many tuple boxes cover all possible defining tuples. With \(p(r)>0\) and \(p(r)\to0\), a centering \(Np(r_N)=1\) exists. Its expansion follows from the sharp order in §2, because \(\gamma/d=(3d-2)/2\). Shift \(r^d\) by \(t/(2\kappa_d)\) and use §3 and the no-exceedance probability of the simple Poisson limit.