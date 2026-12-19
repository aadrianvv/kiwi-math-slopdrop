# The infinite-time large deviation for the intersection of two Wiener sausages

For independent standard Brownian motions \(B,\widetilde B\) started at zero in \(\mathbb R^d\), write \(W_a[0,s]\) for the closed radius-\(a\) sausage of \(B\) and \(\widetilde W_a[0,s]\) for the other. Put \(V_s=W_a[0,s]\cap \widetilde W_a[0,s]\) and define \(V_\infty\) likewise. For every \(a>0\) and \(d\ge5\),
\[
 \lim_{t\to\infty}t^{-(d-2)/d}\log \mathbb P(|V_\infty|\ge t)
                       =-I_a,\qquad
 I_a=I_d^{\kappa_a}(c_*)=\frac{\eta_d}{\kappa_a}.                           \tag{1}
\]
Here \(|\cdot|\) is Lebesgue measure and \(\kappa_a,\eta_d,c_*\) have exactly the conventions in [van den Berg–Bolthausen–den Hollander, Annals of Mathematics 159 (2004), §1.5, (1.19)–(1.20), printed p. 747](https://pure.tue.nl/ws/portalfiles/portal/1819909/623720.pdf#page=8). This proves their literal continuum conjecture. Also, for each \(\epsilon>0\) there is a fixed \(L<\infty\) such that, conditionally on \(|V_\infty|\ge t\), with probability tending to one some ball of radius \(Lt^{1/d}\) contains at least \((1-\epsilon)t\) of the intersection.

The finite-time theorem and the plateau \(I_d^{\kappa_a}(c)=I_a\in(0,\infty)\) for \(c\ge c_*\) are [BBH Theorems 1 and 5](https://pure.tue.nl/ws/portalfiles/portal/1819909/623720.pdf#page=5). [Asselah–Schapira, *Large Deviations for Intersections of Random Walks*, CPAM 76 (2023), 1531–1553](https://math.univ-lyon1.fr/~schapira/articlespdf/cpam2range.pdf), proved the corresponding **discrete** infinite-horizon theorem and single-box result. We use their scale/occupation/excursion architecture and their deterministic capacity extraction theorem. The continuum gates are a Green comparison for the Brownian exit skeleton, density extraction for a volume rather than a lattice range, joint-visit summability without a fixed domain, and a Brownian sphere entrance/cut-and-paste argument that keeps the exact radius \(a\). No path-profile or microscopic Swiss-cheese assertion is made.

Write \(q=(d-2)/d\), \(R=t^{1/d}\), \(v=t^q=R^{d-2}\), and \(K(x)=(1+|x|)^{2-d}\).

## 1. Cutting the very late part and controlling a Brownian exit skeleton

The probability of hitting \(B(y,a)\) from \(x\) is at most \(C_a K(x-y)\). Since \(K*K(z)\le C(1+|z|)^{4-d}\) for \(d>4\), independence and the Markov property give
\[
 \mathbb E|W_a[T,\infty)\cap\widetilde W_a[0,\infty)|
 \le C_a\,\mathbb E[(1+|B_T|)^{4-d}]\le C_a T^{-(d-4)/2},\qquad T\ge1.
\]
The convolution bound follows by splitting at half the distance from each endpoint and then into dyadic shells; the last estimate follows by Gaussian scaling (the power \(4-d\) is locally integrable in \(d\) dimensions). The same holds for the other path. Thus for any prescribed error rate \(H<\infty\), take \(T=\exp(\beta v)\), \(\beta\) large in terms of \(H\), so that the probability that truncating both paths at \(T\) loses at least \(\epsilon t\) of intersection is \(O(e^{-Hv})\), for each fixed \(\epsilon>0\).

For the first Brownian path define \(\tau_0=0\), \(\tau_{j+1}=\inf\{s\ge\tau_j: |B_s-B_{\tau_j}|=1\}\), \(X_j=B_{\tau_j}\). Its increments are independent uniform spherical vectors, and successive durations are independent copies of the unit-ball exit time. The duration has positive mean \(m_d\); a lower-tail Chernoff bound gives \(\mathbb P(\tau_N\le T)\le e^{-cT}\) for \(N=\lceil C T\rceil\) with \(C\) large. By construction on the complement, \(W_a[0,T]\subset D_N:=\bigcup_{j=0}^N B(X_j,a+1)\), and \(|D_N|\le C_a(N+1)\), \(D_N\subset B(0,N+a+1)\) deterministically.

For any cube \(Q\), even when the skeleton starts at an arbitrary \(x\), the actual Brownian interval following a skeleton visit to \(Q\) stays in \(Q+B_1\) and its conditional mean duration is \(m_d\). Hence
\[
 m_d\,\mathbb E_x\sum_{j\ge0}\mathbf1_{\{X_j\in Q\}}
 \le \mathbb E_x\int_0^\infty \mathbf1_{\{B_s\in Q+B_1\}}\,ds
 =c_d\int_{Q+B_1}|x-y|^{2-d}\,dy.                                        \tag{2}
\]
No heat-kernel local limit theorem for the spherical walk is needed.

## 2. Density layers in the thick skeleton range

Use the notation \(Q(x,r)=x+[-r,r]^d\). There are constants depending only on \(a,d\) such that, for integer \(r\ge 1\) sufficiently large in terms of \(a\), if \(\rho r^{d-2}\ge C_0\log(N+2)\), then
\[
 \mathbb P\bigl(|\{x\in D_N:|D_N\cap Q(x,r)|\ge\rho r^d\}|>u\bigr)
                  \le C\exp(-c \rho^{2/d}u^q),\qquad u>0.                 \tag{3}
\]

First consider finitely many distinct grid points \(z\in r\mathbb Z^d\), separated by at least \(10r\) in max norm. If \(|D_N\cap(z+[-r,2r]^d)|\ge \rho r^d\), then the first \(N+1\) skeleton sites make at least \(c_a\rho r^d\) visits to an enlarged cube \(Q_z\) of side \(O(r)\) about \(z\): each radius-\((a+1)\) ball covers at most \(C_a\) volume, and any ball contributing there has its center in \(Q_z\). Let \(C\) be a prescribed family of such grid points. On the finite lattice set \(\mathcal B=\bigcup_{z\in C} B(z,r)\cap\mathbb Z^d\), use the ordinary lattice equilibrium measure \(e_{\mathcal B}\), and write \(\mu_z=e_{\mathcal B}(B(z,r))\). These balls are disjoint. The total mass of this measure is \(\operatorname{cap}(\mathcal B)\), and its lattice Green potential is at most 1 everywhere by last exit. By (2), the nonnegative skeleton weight \(\varphi=\sum_z\mu_z r^{-d}\mathbf1_{Q_z}\) has
\[
 \sup_x \mathbb E_x\sum_{j\ge0}\varphi(X_j)
 \le C\sup_x\sum_z\mu_z(r+|x-z|)^{2-d}\le C .
\]
For the last inequality, compare \((r+|x-z|)^{2-d}\) with the lattice Green function from a nearest grid **unit** lattice point to each site of \(B(z,r)\). More explicitly, \(|\lfloor x\rceil-b|+1\le C(r+|x-z|)\) for \(b\in B(z,r)\), and the usual Green bounds apply. The previous integral estimate uses the integral of the Newtonian singularity over a cube of side \(O(r)\) when \(x\) is near it, and the distance bound otherwise. Ordered moments for a Markov chain give \(\mathbb E_x(\sum_j\varphi(X_j))^s\le s! C^s\), by splitting into weak time orders and applying the Markov property iteratively. Thus when all the indicated cubes are dense, the sum is at least \(c_a\rho\operatorname{cap}(\mathcal B)\), and the probability is at most
\[
                         C\exp(-c \rho\operatorname{cap}(\mathcal B)).    \tag{4}
\]

For each \(r\), there are \(O_a((N+2)^d)\) candidate grid points with positive volume in \(z+[-r,2r]^d\), by the deterministic spatial bound for \(D_N\). If at least \(h\) cubes \(z+[-r,2r]^d\) have volume of \(D_N\) at least \(\rho r^d\), select a fixed residue class of their centers modulo a constant times \(r\) to obtain at least \(c_d h\) pairwise \(10r\)-separated points. Their disjoint lattice balls have capacity at least \(c r^{d-2} h^q\), by the lattice volume-capacity bound (test uniform mass and sum the Green kernel radially). Apply [Asselah–Schapira, *Extracting subsets maximizing capacity and folding of random walks*, Thm. 1.1](https://smf.emath.fr/sites/default/files/2024-02/ens_ann-sc_56_1565-1582__sample.pdf#page=4) to these centers. It yields a subfamily of \(h'\ge c h^q\) points whose union of lattice balls has capacity at least \(c r^{d-2}h'\). By (4) and the deterministic count of possible subfamilies, summing over \(h'\ge c h^q\) gives the bound
\[
               C\exp(-c\rho r^{d-2}h^q)                                  \tag{5}
\]
when \(\rho r^{d-2}\ge C_0\log(N+2)\). The extraction theorem is a statement about deterministic lattice sets; no transfer of the law of the simple random walk is being presumed.

To get (3), any \(x\in z+[0,r)^d\) with dense \(Q(x,r)\) has \(|D_N\cap(z+[-r,2r]^d)|\ge\rho r^d\). Let \(h_j\) be the number of grid cubes whose *actual* enlarged density is in \([2^j\rho,2^{j+1}\rho)\), \(j\ge0\). The volume in (3) is at most \(\sum_j 2^{j+1}\rho r^d h_j\). If this exceeds \(u\), for some \(j\) its corresponding term exceeds \(u_j=c_\theta u\,2^{-\theta j}\), with \(\theta>0\) small, \(\sum_j u_j=u\), and \(\theta q<2/d\). Apply (5) with density \(2^j\rho\) and count at least \(u_j/(2^{j+1}\rho r^d)\) (at least one if that threshold is below one). Its exponent is bounded below by \(c\rho^{2/d}u^q\,2^{j(2/d-\theta q)}\). Summing the resulting bounds proves (3), with the trivial probability bound when \(\rho^{2/d}u^q\) is small.

Next we prove that, outside a finite number of coarse density scales, the remainder has arbitrarily small Green potential. Let \(\rho_i=2^{-i}\) and \(r_i=\lceil(C_0\log(N+2)/\rho_i)^{1/(d-2)}\rceil\), \(i\ge0\), taking \(C_0\) as in (3). Write \(D_i=\{x\in D_N:|D_N\cap Q(x,r_i)|\ge \rho_i r_i^d\}\) and \(F_i=D_i\setminus\bigcup_{1\le j<i}D_j\) for \(i\ge1\). On an event of complement probability \(O(e^{-Hv})\),
\[
 |F_i|\le M \rho_i^{-2/(d-2)}t \quad (i\ge1),                              \tag{6}
\]
with \(M\) sufficiently large. Indeed (3) gives error \(\le C e^{-cM^q v}\) per level. There are only \(O(\log(N+2))\) nonempty levels, since \(\rho_i r_i^d\ge C_0 r_i^2\log(N+2)\) eventually exceeds \(|D_N|\).

For any \(\eta>0\), choose \(I\) large and \(\delta>0\) small, independent of \(t\), and set
\[
 E=D_N\setminus \bigcup_{0\le i\le I}
      \{x\in D_N: |D_N\cap Q(x,r_i)|\ge\delta\rho_i r_i^d\}.
\]
We claim that (6) implies
\[
                     \sup_x\int_E K(x-y)\,dy\le \eta t^{2/d}.             \tag{7}
\]
The details are included because the dilute layers are needed down to arbitrarily small density. If a subset \(F\) of \(D_N\) contains no points with the density test at \((r,\rho)\), then every cube of radius \(r/2\) meets \(F\) in volume \(<\rho r^d\): if it contains a point of \(F\), its whole cube lies in the radius-\(r\) cube about that point. Cover larger cubes by these small cubes. In particular any set with such density control satisfies
\[
 \int_{F\setminus Q(x,r)}K(x-y)\,dy\le C\rho^{1-2/d}|F|^{2/d}.             \tag{8}
\]
Indeed sum with density control up to scale \((|F|/\rho)^{1/d}\), obtaining \(C\rho(|F|/\rho)^{2/d}\), and bound the rest by total mass times the kernel at that radius. If the chosen radius is smaller than \(r\), just use total mass times \(Cr^{2-d}\).

Partition into \(Q(x,r_0)\) and shells from \(r_{j-1}\) to \(r_j\). On the central cube the density of \(E\) gives the bound \(C(\delta r_0^d)^{2/d}\) by radial rearrangement. On shells \(1\le j\le I\) the bound is \(C\delta\rho_j r_j^2\), since ratios of successive radii are bounded and \(E\) fails the \(\delta\rho_j\) test. On shells \(j>I\), points in \(D_N\) not yet classified by level \(j\) contribute at most \(C\rho_jr_j^2\); other points of \(E\) belong to \(F_i\) with \(I<i\le j\). The union of those shells for a given \(i\) lies outside \(Q(x,r_{i-1})\), and \(F_i\) fails the previous density test. Thus (8) and (6) bound this latter contribution by \(C M^{2/d}t^{2/d}\rho_i^{(d-4)/(d-2)}\). Also \(\rho_jr_j^2\le C t^{2/d}\rho_j^{(d-4)/(d-2)}\), since \(\log N=O(t^q)\). The tail series is summable because \(d>4\). Choose \(I\) and then \(\delta\) to prove (7).

## 3. Finitely many coarse boxes cover almost all the intersection

For a fixed measurable set \(E\) with \(U=\sup_x\int_E K(x-y)\,dy<\infty\), ordered first visits to balls \(B(y,a)\) and strong Markov give
\[
                     \mathbb E|\widetilde W_a[0,\infty)\cap E|^s
                                      \le s!(C_a U)^s .
\]
In each order use the first hit of the next ball after the preceding hit; the starting point lies within \(a\) of its previous center, so the subsequent hitting bound is \(C_a K\) of the difference of centers. Weak time ordering allows ties. Integration of the last target, then the previous ones, proves the formula. Thus the tail at \(\epsilon t\) is at most \(2\exp(-c_a\epsilon t/U)\). Apply this conditional on \(D_N\) and to (7), with \(\eta\) small enough in terms of the desired error rate \(H\). The intersection with the dilute remainder is at most \(\epsilon t\) except with error \(O(e^{-Hv})\).

At each scale \(r=r_i\), \(0\le i\le I\), the remaining dense points are covered by base cubes \(z+[0,r)^d\) such that \(|D_N\cap(z+[-r,2r]^d)|\ge \delta\rho_i r^d\). Only base cubes whose enlargement is visited by \(\widetilde B\) are relevant. The number of these jointly relevant cubes is bounded by a fixed constant with probability \(1-O(e^{-Hv})\), as follows. If there are many, select a residue class to obtain \(h\) centers separated by \(10r\), with \(h\) arbitrarily large but fixed. For any specified centers, the first-path density event \(A\) has probability at most \(C\exp(-c\delta\rho_i r^{d-2}h^q)\), by (4) and the lower bound on capacity of \(h\) disjoint balls. It implies a visit by the first Brownian path to each enclosing radius-\(C_a r\) ball. The second Brownian path must visit the same balls. Let \(P_{\rm vis}\) be the one-path probability of these visits. For \(0<\theta< (d-4)/(d-2)\), independence and \(\mathbb P(A)\le\mathbb P(A)^\theta P_{\rm vis}^{1-\theta}\) give the bound
\[
                  C e^{-c\theta\delta\rho_i r^{d-2}h^q}\,P_{\rm vis}^{2-\theta}.
\]
In this expression the second visit probability is unconditional. Write \(w_r(z)=(1+|z|/r)^{2-d}\). Summing over orders of first visits, \(P_{\rm vis}\) is at most \(C^h\) times the sum over permutations of \(\prod_{j=1}^h w_r(z_{\pi(j)}-z_{\pi(j-1)})\), with \(z_{\pi(0)}=0\). This estimate also holds for overlapping balls, by enlarging the constant at short distances. Since \((d-2)(2-\theta)>d\), the sum of the \(2-\theta\) powers over all ordered grid \(h\)-tuples is bounded independently of \(r,t\): use the convexity bound on a sum of \(h!\) terms and sum the product of powers of \(w_r\) iteratively. The factor depending on \(h\) is harmless with \(h\) fixed. As \(\rho_i r_i^{d-2}\ge C_0\log(N+2)\asymp v\), take \(h\) sufficiently large and sum over the finitely many \(i\).

Together with the time and skeleton cutoffs, we have proved: for each \(\epsilon>0,H<\infty\), there are fixed \(k_0,A_0,C\) such that except with probability \(O(e^{-Hv})\), all but \(2\epsilon t\) of \(V_\infty\) is contained in at most \(k_0\) balls of radius \(A_0 R\) with centers in \(B(0,CN)\). This part uses inflated balls only for localization, not to change the intersection event used to compute the rate.

## 4. Sphere surgery, with the original sausages

We first group the preceding balls into well-separated groups, of resulting target radii \(LR/2\). Choose a finite increasing list \(L_1,\ldots,L_J\), with \(L_1\) arbitrarily large, such that the intervals \((L_j/(4k_0),8L_j^2]\) are pairwise disjoint, and \(J>k_0(k_0-1)/2\). Some interval contains none of the intercenter distances divided by \(R\). For that \(L=L_j\), join original centers if their distance is at most \(LR/(4k_0)\). The grouped diameter is at most \(LR/4\) and distinct groups are farther than \(8L^2R\). Choose one center in each group and round it to the grid \(R\mathbb Z^d\), rather than a grid on the much larger separation scale. For \(L_1\) large relative to \(A_0,k_0,d\), the resulting targets \(B(x_i,LR/2)\) cover the original balls and their rounded centers have mutual distances greater than \(4L^2R\). Every such center lies in \(B(0,C'N)\) for large \(t\). We can drop boxes that will not be charged for a positive intersection volume.

Fix \(k\le k_0\), \(L\) in the list, and a separated tuple \(x_1,\ldots,x_k\). Write \(r=LR\), \(b=L^2R\); the inner balls have radius \(r\), the outer ones radius \(b\). For all large \(t\), each \(B(x_i,r/2)\) can only receive sausage volume from path pieces that visit its inner ball, since \(a+r/2<r\). Record excursions starting at entrance into the union of inner balls and ending at exit from the corresponding outer ball, recursively in chronological order. If 0 belongs to an outer ball, there is only one such ball. In that case reserve an initial special piece of each walk from the common start 0 until exit of that outer ball, recording it for that ball. It cannot contribute inside any other target. All later pieces are ordinary excursions as above. If no outer ball contains 0 there is no special piece. Boundary equality can be treated with no special piece (the starting distance is \(b\)). All entrance and exit times in this construction are stopping times; there is no conditioning at a last exit.

An entrance into inner ball \(i\) from a point at distance \(D\ge b\) from its center has subprobability density at most \(C(r/D)^{d-2}\) relative to uniform probability \(\sigma_i\) on its sphere. This is the exterior sphere Poisson kernel (conditioned on entrance its density is \(1+O(r/D)\)). Starting at the exit of outer ball \(j\), the bound can be written
\[
                 C L^{-(d-2)} w_b(x_i-x_j)\,\sigma_i(dz),                 \tag{9}
\]
including \(j=i\), with \(w_b(u)=(1+|u|/b)^{2-d}\). The separation guarantees distance comparable to center separation if \(j\ne i\). The estimate also holds for the first ordinary entry from 0 when there is no special piece, with parent center 0. For the actual first hit of a union of inner balls the subprobability of entering a specified ball is dominated by the single-ball measure. In particular after an exit the probability of any further ordinary excursion is at most \(Ck_0 L^{-(d-2)}\). For fixed centers the ordinary count therefore has a geometric tail (allow one initial ordinary attempt free of charge). The number of permitted rounded tuples of centers in \(B(0,C'N)\) is at most \(\exp(C_1 k_0\beta v)\). For \(L_1\) large, choose \(C_2\), depending on the error rate and \(k_0,\beta,d\) but not on \(L\), such that, except with total probability \(O(e^{-Hv})\) over all these tuples and the finite list, both paths have at most \(C_2 v/\log L\) ordinary excursions.

For an upper bound fix the two ordinary excursion label sequences. Every box of interest has a positive prescribed intersection mass, and hence is visited by each path, possibly via a special piece. At every first occurrence of a box along a given path retain the \(w_b\)-factor in (9), and on all other transitions drop that factor. In the case with a special piece, assign that box the separate weight \(\mathbf1_{\{|x_i|\le b\}}\) connecting its center to 0; ordinary first occurrences then have the previous label (ordinary or special) as parent. In both cases each path has a labeled rooted tree of spatial weights, denoted by \(A_1,A_2\). The two Markov decompositions give a bound for the joint event that each target has intersection mass at least \(s_i t>0\):
\[
 A_1 A_2 (C L^{-(d-2)})^{n+\widetilde n}
                        \prod_{i=1}^k P_i^{\mathrm{exc}}.                \tag{10}
\]
Here \(n,\widetilde n\) are the lengths of the ordinary sequences, and \(P_i^{\mathrm{exc}}\) is the corresponding two-sausage target probability for the lists in box \(i\) with **independent** ordinary pieces, each from its uniform entrance to first outer exit. If a special piece occurs in box \(i\), keep the independent initial Brownian motions from the common start 0 to its outer exit before their respective lists. To see the product domination, successively apply (9) to the entrance joint measure, and apply strong Markov at that entrance to its ensuing stopped piece. This removes entrance dependence on the previous exits after extracting the deterministic weights; omitting the event of no subsequent return only increases probability. After this operation the retained piece laws are products, so target events in separate boxes factor. Target volumes are computed from the exact radius-\(a\) sausages of these pieces.

Conversely, from any point on the radius-\(b\) sphere about \(x_i\), the subprobability entrance measure on the radius-\(r\) sphere before exit from radius \(2b\) has density at least \(c L^{-(d-2)}\) relative to \(\sigma_i\). To see this, subtract from the full exterior hitting measure the contribution after first exit of radius \(2b\). The full measure at radius \(b\) is \((r/b)^{d-2}(1+O(1/L))\sigma_i\), and the subtracted part is at most \((r/(2b))^{d-2}(1+O(1/L))\sigma_i\). The difference has the asserted lower bound for large \(L\).

Thus simulate the independent lists in each box using a new pair of Brownian paths stopped at radius \(2b\), each required to return to radius \(r\) before \(2b\) between its excursions. Start both replicas at the same fixed point of the radius-\(b\) sphere if there are no special pieces, or at the same point 0 if the box is special, preserving the special initial segment unaltered. Multiplying the lower entrance measures shows that their probability of intersection at least \(s_i t\), before the two outermost exits, is at least \((c L^{-(d-2)})^{n_i+\widetilde n_i}P_i^{\mathrm{exc}}\), with \(n_i,\widetilde n_i\) the ordinary counts in this box. The two paths need not finish their lists at the same time. The exit times of radius \(2b\) have tails bounded by \(C\exp(-c u/b^2)\), uniformly over these starts, by Brownian scaling and iterating the Markov property. At a fixed time \(B_L t\), with \(B_L\) sufficiently large in terms of \(L,H,I_a\), both tails are \(O(e^{-Hv})\). By translation the ordinary finite-time intersection law for these replica pairs is the same as for the original common start. For \(s_i\) in a fixed finite grid in \((0,1]\), choose \(B_L\ge c_*\). Now BBH Theorems 1 and 5 imply
\[
 \mathbb P(|V_{B_Lt}|\ge s_i t)=\exp[-(I_a+o(1))s_i^q v].
\]
This is uniform over the chosen finite set of \(s_i,L\). Taking \(H>2I_a+1\), the exit tail is absorbed by this probability. Consequently the factors \(L^{-(d-2)}\) **cancel** between (10) and the replica lower comparison, leaving only a constant to the power \(n+\widetilde n\):
\[
 \mathbb P(\text{the specified target masses and label sequences})
 \le C^k A_1 A_2\, C^{n+\widetilde n}\,
                                \exp[-(I_a-o(1))v\sum_i s_i^q].           \tag{11}
\]

For a fixed pair of spatial trees, sum \(A_1A_2\) over all rounded centers by Cauchy–Schwarz. For each of the squared tree weights, remove leaves successively. On the grid of step \(R\), \(\sup_y\sum_{z\in R\mathbb Z^d} w_b(z-y)^2\le C(b/R)^d=C L^{2d}\), because \(2(d-2)>d\); the special root indicator admits the same bound. The sum of \(A_1A_2\) is therefore bounded independently of \(t\). One may sum over all grid centers here, including illegal tuples, after the domination has been proved on the legal ones. The number of pairs of sequences of lengths at most \(C_2v/\log L\) is at most a polynomial in \(v\) times \(k_0^{2C_2v/\log L}\). The exponential loss in (11) upon summing is consequently at most
\[
                      \frac{C_3(1+\log(k_0+1))}{\log L}\,v+o(v),          \tag{12}
\]
where \(C_3\) is independent of \(L_1\). The spatial summability is why the exponential time cutoff does not introduce spatial entropy into the rate. Its crude location count was used only to discard excessively many excursions.

## 5. Conclusion and the single-box consequence

On the localization event of §3, if \(|V_\infty|\ge t\), the grouped disjoint targets have total intersection at least \((1-2\epsilon)t\). Cap each volume at \(t\) (the same lower bound on their capped sum remains), round it down to a multiple of \(1/m\) in units of \(t\), and discard zeros. For a fixed integer \(m\ge k_0/\epsilon\), the positive rounded values \(s_i\) lie on a fixed finite grid and sum to at least \(1-3\epsilon\). Since \(0<q<1\), \(\sum_i s_i^q\ge(\sum_i s_i)^q\ge(1-3\epsilon)^q\). Sum (11) over these finite choices and the finite list of \(L\)'s. After the localization parameters are fixed, take \(L_1\) as large as needed to make (12) less than \(\epsilon v+o(v)\). All discarded events are \(O(e^{-Hv})\) for \(H>I_a\). It follows that
\[
  \limsup_{t\to\infty}\frac1v\log\mathbb P(|V_\infty|\ge t)
                           \le -I_a(1-3\epsilon)^q+\epsilon .
\]
Let \(\epsilon\downarrow0\). The lower bound is the finite-time theorem at \(c=c_*\), since \(V_{c_*t}\subset V_\infty\). This proves (1).

For spatial localization, fix \(\epsilon_0>0\) and make the intermediate loss \(\epsilon\) small enough that \((1-\epsilon_0)^{q-1}(1-3\epsilon)>1\). If no ball of radius \((\max_j L_j)R\) contains \((1-\epsilon_0)t\), then all rounded masses above satisfy \(s_i\le1-\epsilon_0\), and
\[
                      \sum_i s_i^q\ge
                          (1-\epsilon_0)^{q-1}\sum_i s_i>1 .
\]
Make (12) smaller than half the resulting positive rate gap, and use (1) (and \(H>2I_a+1\)) to conclude that this event has vanishing conditional probability. The resulting radius constant is fixed for the given \(\epsilon_0\), not optimized.
