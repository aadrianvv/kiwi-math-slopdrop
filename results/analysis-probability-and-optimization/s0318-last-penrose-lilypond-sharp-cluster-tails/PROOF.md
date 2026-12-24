# Sharp tails for diameter, volume and grain count of a Poisson lilypond cluster

Research proof, 19 December 2026.

[Last–Penrose, *Percolation and limit theory for the Poisson lilypond model*, Random Structures Algorithms 42 (2013), Theorem 4.1, arXiv PDF p.13](https://arxiv.org/pdf/1008.0769#page=13) give nonmatching bounds for all three Palm cluster tails and explicitly ask to sharpen them: for diameter the old exponential powers were \(d/(d+1)\) and \(d\), for volume \(1/(d+1)\) and \(1\), and for grain count \(d/(d+1)\) and \(2\) as displayed (the published preprint proof gives the weaker upper exponent \(1/(d+1)\)). The theorem below gives matching logarithmic orders, with a non-power correction for diameter. It does not assert leading rate constants. The known one-dimensional count law is credited separately.

**Theorem.** For any fixed \(d\ge2\) take the homogeneous intensity-one Poisson lilypond model and adjoin a nucleus at \(0\) (Palm version). Let \(C'\) be its component in the union of closed grains and \(N\) the number of grains in that component. Then, with positive comparison constants depending only on \(d\),
\[
\begin{aligned}
 -\log\mathbb P(\operatorname{diam} C'\ge r)
    &\asymp r(\log r)^{(d-1)/d} && (r\to\infty),\\
 -\log\mathbb P(|C'|\ge t)&\asymp t &&(t\to\infty),\\
 -\log\mathbb P(N\ge n)&\asymp n &&(n\to\infty).
\end{aligned}
\]
Other fixed positive intensities follow by dilation. In \(d=1\) the proof also gives exponential orders for diameter and volume; the grain-count law is already known: [Daley–Mallows–Shepp (2000), Theorem 11](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Poisson-growth-model.pdf#page=12) gives \((k-1)/k!\) for a typical covered interval, hence \(1/[e(k-2)!]\) for the Palm grain's interval by count bias.

## 1. Directed chains give the diameter upper bound

We use the standard hard-core and smaller-neighbor characterization of the radii \(\rho(x)\). Almost surely each grain has exactly one touching grain of radius at most its own, including under the Palm law ([Last–Penrose, §§3–4](https://arxiv.org/pdf/1008.0769#page=12)). Orient an arrow from every center to this neighbor. Every contact is an arrow of at least one endpoint; if it is mutual, either direction is available. Along a directed simple path the radii are nonincreasing and the edge lengths \(\ell_i=\rho(x_{i-1})+\rho(x_i)\) decrease strictly, since all distinct interpoint distances in the Poisson configuration are unequal almost surely. Any simple undirected contact path splits into at most two monotone directed subpaths: the directions along the traversal can change from forward to backward but not from backward to forward, as the latter would force two distinct outgoing arrows at the same vertex. Equivalently, choose the directions along the path from the unique outgoing choices, orienting a mutual edge as needed.

For a proposed directed path \((x_0,\dots,x_m)\), let \(\ell_i=|x_i-x_{i-1}|\). Its occurrence forces the \(m\) open balls \(B(x_{i-1},\ell_i/2)\) to have disjoint interiors and contain no other centers, since each is contained in the corresponding grain. For paths having one specified endpoint in \(B(0,R)\), use the factorial Mecke formula for all path vertices if none is the fixed root, or for all but the root if that endpoint is \(0\). Here and below we only count paths whose interiors do not pass through the fixed root. In the first case ignoring the exclusion of the extra point \(0\) can only increase the conditional probability of an empty union. The disjointness implies the exact void exponent \(\kappa_d2^{-d}\sum_i\ell_i^d\), where \(\kappa_d\) is the unit-ball volume. Discarding all other restrictions, integrate from the anchoring endpoint in independent increments; anchoring the last instead of the first gives the same Jacobian \(1\). Polar integration of lengths gives, for total length at least \(L\), the bound
\[
  (1+\kappa_d R^d)\frac{C_d^m}{m!}
       \exp\left[-c_d L^d/m^{d-1}\right]. \tag{1}
\]
In fact \(\sum\ell_i^d\ge L^d/m^{d-1}\). Reserve half the void exponent to use this inequality, and integrate the remaining symmetric product weight over \(\ell_1>\cdots>\ell_m>0\), giving exactly \(1/m!\) times the unrestricted product integral. Apply the bound for either anchoring endpoint. Splitting the sum in \(m\) at \(\lfloor L/(\log L)^{1/d}\rfloor\) yields
\[
 \sum_{m\ge1}\frac{C_d^m}{m!}\exp[-c_d L^d/m^{d-1}]
       \le C_d'\exp[-c_d' L(\log L)^{(d-1)/d}]. \tag{2}
\]
Below the split the exponential factor itself gives this rate and the factorial series is summable; above the split use the factorial tail.

If \(\operatorname{diam} C'\ge r\), then either a grain centered in \(B(0,r/5)\) has radius at least \(r/5\), or a contact path from \(0\) first reaches a center of norm at least \(r/5\). Otherwise the whole union lies in \(B(0,2r/5)\). For the large-grain alternative, an empty \(B(x,r/5)\) around its center is necessary. A union bound by Mecke, including the fixed root case, gives \(O((1+r^d)e^{-c_d r^d})\). For the path alternative take a simple path and stop at its first such center. Its total edge length is at least \(r/5\), so one of its two directed subpaths has length at least \(r/10\). That subpath has an endpoint inside \(B(0,r/5)\) and any inclusion of the root is at an endpoint. Equations (1)–(2) apply. This proves the diameter upper probability bound.

## 2. A robust finite contact construction and the matching diameter lower bound

We will use finite templates with a rooted tree and one extra vertex, a doublet partner of the root. Give the root and partner the same radius, give every other vertex a larger radius than its parent, and place adjacent centers at distance equal to the sum of those two radii. All nonadjacent pairs will have distance strictly greater than their sum. Perturb the centers slightly, using the root fixed at \(0\). Define the proposed radii for the perturbed finite configuration to be half the new doublet distance at the doublet, and recursively the new parent-edge length minus the parent's proposed radius elsewhere. If the strict parent comparisons and nonedge gaps survive, these are exactly the lilypond radii of the finite configuration by the characterization and uniqueness.

If no other Poisson point is within \(2T\) of any of the perturbed centers and all their proposed radii are below \(T\), their radii in the full configuration agree as well. Indeed if any differs, choose among the finitely many discrepancies a vertex minimizing the smaller of its two radii, say \(s<T\), and take its smaller neighbor in the configuration where its radius is \(s\). The neighbor is at distance at most \(2s\), hence belongs to the finite configuration. If its radius there is below \(s\), it agrees in both configurations by minimality; if its radius there is \(s\), its radius in the other configuration is at least \(s\), again by minimality. In both cases hard core in the other configuration contradicts the strictly larger radius of the selected vertex.

For the diameter lower bound select \(s=(\log r)^{1/d}\), \(m=\lceil r/s\rceil\), and a collinear template \(p_0=0,p_1,\dots,p_m\) with target radii \(a_0=a_1=s\) and \(a_i=s+(i-1)s/m\) for \(i\ge2\). Consecutive centers have spacing \(a_{i-1}+a_i\), and \(p_m\) is at least \(2ms\) from \(0\). The nonconsecutive center distances exceed the respective radius sums by at least \(2s\). Require one Poisson point in each \(B(p_i,\delta)\) for \(1\le i\le m\), \(\delta=s/(100m^2)\), and no other Poisson point in \(\bigcup_{i=0}^m B(p_i,8s)\). A parent edge changes by at most \(2\delta\), and the accumulated error in every radius is at most \(2m\delta\). This is small enough both for the consecutive radius increment \(s/m\) and for the nonedge gaps. All radii are below \(3s\), so external points are too far to modify them by the preceding argument with \(T=3s\). The contact chain belongs to the Palm component and has diameter at least \(r\). The requirement has probability at least
\[
 \exp[-C_d(m+1)s^d]\,(\kappa_d\delta^d)^m
       \ge \exp[-C_d' r(\log r)^{(d-1)/d}].
\]
This completes the diameter estimate.

## 3. Local good blocks give exponential upper bounds for volume and count

Let \(G_b(x)\) be the local good event of [Last–Penrose Eq. (3.15)](https://arxiv.org/pdf/1008.0769#page=12). Their Lemma 3.7 gives \(\mathbb P(\Phi\notin G_b(x))\to0\) as \(b\to\infty\), uniformly in \(x\) by stationarity. By their Lemma 6.2 (its measurability proof) \(G_b(x)\) is determined inside \(B(x,9b)\). When \(G_b(x)\) holds, every unenhanced component intersecting \(B(x,b)\) is contained in \(B(x,6b)\): this is precisely the containment (6.2) in the proof of [Lemma 6.3](https://arxiv.org/pdf/1008.0769#page=21), before use of the additional positive-gap event needed for enhanced grains.

Tile space with closed cubes of side \(b/\sqrt d\) centered at lattice points (the cell containing \(0\) is centered at \(0\)). Join cells whose closures intersect. Call a cube bad if the good event fails in the Palm configuration, and also declare bad the bounded number of cubes whose center is within \(9b\) of \(0\). For all other cubes the event is exactly that for the ordinary Poisson process, determined by their \(9b\)-balls. These events are independent within each of the \(q^d\) lattice residue classes modulo a fixed \(q>18\sqrt d\); \(q\) and the number of forced bad cells depend only on \(d\).

The set of all cubes meeting the Palm component is finite and connected in the cube graph, and contains the central cube. Indeed the component is a finite connected union of contacting closed balls almost surely, and each connecting continuous path crosses adjacent closed cubes. If it meets a good cube, it lies inside a ball of radius \(6b\) and therefore meets at most a fixed \(A_d\) cubes. Otherwise every visited cube is bad. The number of connected sets of \(j\) cubes containing the central cube is at most \(B_d^j\): a rooted spanning tree can be encoded in a depth-first traversal of length \(2(j-1)\) in a bounded-degree graph. For a fixed set of \(j\) cubes, one residue class contains at least \(j/q^d-O_d(1)\) non-forced cubes, so the probability all cubes of the set are bad is at most \(p_b^{\,j/q^d-O_d(1)}\), where \(p_b=\mathbb P(\Phi\notin G_b(0))\). Choose \(b\) fixed large enough that \(B_d p_b^{1/q^d}<1\). Thus the number of visited cubes has an exponential tail, by extracting a connected \(j\)-cube subset if that number is at least \(j>A_d\).

Volume is bounded by the visited-cube count times the volume of one cube. For grain count, choose \(\eta=\eta(d,b)>0\) small. Either more than \(\eta n\) cubes are visited, which already costs exponentially in \(n\), or the \(n\) centers belong to a connected set of at most \(\lfloor\eta n\rfloor\) cubes including the central cube. For each fixed set the ordinary Poisson count has mean at most \(\eta n(b/\sqrt d)^d\), and the Palm point adds at most one. A union bound over the at most \(\sum_{j\le\eta n}B_d^j\) options and the Poisson Chernoff bound gives \(\exp(-c n)\) when \(\eta\) is sufficiently small. Boundaries here have zero Poisson probability. This proves both exponential upper bounds. The volume lower bound takes no Poisson point within \(2(t/\kappa_d)^{1/d}\) of \(0\), ensuring the root grain alone has volume at least \(t\), at cost \(\exp(-2^d t)\).

## 4. A branching planar template gives the exponential count lower bound

The template is planar and can be embedded in the first two coordinates of any \(d\ge2\). Set \(N_j=20\cdot3^j\) and \(e_j=1/(100N_j^2)\). A level-\(j\) node sprouts two opposite horizontal trunks of \(N_j\) edges each; at each outer junction of a trunk, two opposite vertical arms of \(N_j\) edges each terminate at child nodes. Attach a level-\((j-1)\) copy at each of these four children if \(j\ge1\). Start a level-\(k\) copy at the origin and add an extra partner at \((0,-2)\) to make the unit-radius doublet. Along every edge of a level-\(j\) arm or trunk, the child's target radius is its parent's radius plus \(e_j\). As one travels from the root to a leaf there are at most \(2N_j\) such edges at each level, so every target radius is between \(1\) and \(1.01\). Specify every edge length as the sum of its adjacent target radii. The prescribed axes and lengths recursively specify all center positions.

For clarity, all nonadjacent pairs are safely separated in this placement. Each level-\(j\) arm or trunk has total length in \([2N_j,2.02N_j]\), and a child copy fits in the coordinate square of half-side \(2.02\sum_{i<j}N_i<1.01N_j\) about its root. The four child squares are pairwise disjoint with gap exceeding \(N_j\), and separated from the parent's horizontal trunks and from the other vertical stems by at least \(0.99N_j\). An incoming vertical stem can approach its own child copy only on the child's first horizontal trunks: all remaining child parts have horizontal displacement at least \(2N_{j-1}-2.02\sum_{i<j-1}N_i>0.99N_{j-1}\) from the incoming stem. At a shared junction the incident rays are perpendicular or opposite, and any center off that junction lies at distance at least \(2\) along its ray. Nonadjacent centers on the same trunk or arm are at least \(4\) apart. These observations by recursive decomposition, also including the extra doublet partner at the root, give distance at least \(2\sqrt2\) for all nonadjacent centers.

Now assign to every nonroot center reached by an edge of level \(j\) a perturbation ball of radius \(\delta_j=10^{-6}N_j^{-3}\); for the doublet partner use \(\delta_k\). These balls are all disjoint. A junction or child root uses its incoming level's tolerance, no bigger than the tolerance on its outgoing edges. The perturbed radius recursion in §2 differs from its target by at most
\[
 \delta_k/2+4\sum_{i\ge j} N_i\delta_i
       \ \le\ 5\cdot10^{-6}N_j^{-2}
\]
at a vertex reached at level \(j\), using at most \(2N_i\) edges per level. Thus the radius increase \(e_j\) on each edge survives, and the large nonedge gap survives. Require one Poisson point in each perturbation ball, and no other Poisson points in the union of radius-8 balls about all template centers (the fixed root is not part of this count). Then the finite radii remain below \(2\), external points do not affect them by §2, and all prescribed contacts occur.

The template has \(M_k=2+\sum_{j=0}^k 6\cdot4^{k-j}N_j\asymp4^k\) points. The empty region has volume at most \(C_d M_k\), and the logarithmic occupancy cost of the perturbation balls is at most
\[
 C_d\left[1+k+\sum_{j=0}^k4^{k-j}N_j(1+\log N_j)\right]\le C_d' M_k,
\]
because \(\sum_{j\ge0}(3/4)^j(1+j)<\infty\). The event therefore has probability at least \(\exp(-C_d'' M_k)\). Taking the first \(k\) with \(M_k\ge n\) also gives \(M_k\le Cn\), proving the count lower bound for all large \(n\). \(\square\)
