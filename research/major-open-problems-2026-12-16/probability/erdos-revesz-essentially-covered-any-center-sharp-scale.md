# Erdős–Révész Q18 with all centers: exact largest partially covered scale and its location

Research manuscript, 19 December 2026. The proof was independently checked within this campaign. Same planar Q18 package as the fixed-origin radial-process manuscript; this is its different, spatial-extremal regime.

[Erdős and Révész, *Problems and results on random walks*, 1987, printed p. 64, Question 18](https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6) ask for the analogues of Questions 15–17 when a fixed fraction \(p\) of the cube is covered. For planar simple symmetric walk and every \(0<p<1\), we determine the maximal scale and the location of every maximizing center, completing the planar free-center clause. The separately established fixed-origin law is not a special case of the spatial maximum. We do not treat \(p=1\), whose scale is different, or claim a higher-dimensional answer. [Dembo–Peres–Rosen (2007)](https://arxiv.org/pdf/math/0503139#page=2) give the \(p=1\) largest completely covered disk and its multiple-cover variant (every point is repeatedly visited); they do not treat fixed positive vacant fractions. The crucial input from [Dembo–Peres–Rosen–Zeitouni (2001), Theorem 1.2](https://cims.nyu.edu/~zeitouni/pdf/dprzplanarsent.pdf#page=3) is the Brownian maximal **occupation time** in a small disk. The new step is a spatially uniform conversion from this occupation field to discrete distinct-site coverage at the intermediate extremal scale.

## 1. Statements

Let \(Q_r=[-r,r]^2\cap\mathbb Z^2\), or alternatively \(Q_r=D_r=\{z\in\mathbb Z^2:|z|\le r\}\). For each \(a>0\), define
\[
  r_n(a)=\sqrt n\,e^{-a\sqrt{\log n}},\qquad
  P_n(a)=\max_{x\in\mathbb Z^2}
         \frac{|(x+Q_{\lfloor r_n(a)\rfloor})\cap \{S_0,\ldots,S_n\}|}
              {|Q_{\lfloor r_n(a)\rfloor}|}.
\]
Almost surely, locally uniformly for \(a\in(0,\infty)\),
\[
                         P_n(a)\longrightarrow 1-e^{-4a^2}.
\tag{1}
\]
If \(R_n^*(p)\) is the largest integer radius of such a square (or disk) with arbitrary lattice center and covered fraction at least \(p\), then
\[
     \boxed{\quad
     \frac{\log(\sqrt n/R_n^*(p))}{\sqrt{\log n}}
          \longrightarrow \frac{\sqrt{-\log(1-p)}}{2}
          \quad\text{a.s.}\quad}
\tag{2}
\]
In particular the maximal planar area has order \(n\exp[-\sqrt{-\log(1-p)}\sqrt{\log n}+o(\sqrt{\log n})]\), where the constant area factor makes no difference on this scale. Moreover every choice of a center \(x_n\) realizing the maximum radius satisfies
\[
                           |x_n|=n^{1/2+o(1)}\quad\text{a.s.}
\tag{3}
\]
The lower bound excludes all centers with \(|x|\le n^b\) for each fixed \(b<1/2\), not just any one tie-breaking rule.

## 2. Simultaneous occupation-to-coverage conversion

Write \(L=\log n\), fix \(A>0\), and consider radius and center meshes for
\[
             \sqrt n e^{-A\sqrt L}\le r\le\sqrt n L,
              \qquad |x|\le 4\sqrt n L.
\]
Use logarithmic radial step \(L^{-2}\), and at each radius a lattice grid of step \(\max(1,\lfloor r L^{-2}\rfloor)\), adding the center zero. Slight \(1+O(L^{-2})\) endpoint enlargements are harmless. At radius \(r\) there are at most \(\operatorname{poly}(L)\max(1,n/r^2)\) mesh centers, so the total number of pairs is at most \(\exp((2A+o(1))\sqrt L)\). Define
\[
 \Phi_n(x,r)=1-\frac{|(x+Q_r)\cap S[0,n]|}{|Q_r|},\qquad
 M_n(x,r)=\frac{\pi}{L|D_r|}\sum_{i=0}^n\mathbf1_{\{|S_i-x|\le r\}}.
\]
We prove simultaneously on this mesh
\[
                  \Phi_n(x,r)=e^{-M_n(x,r)}+o(1)
\tag{4}
\]
with a deterministic \(o(1)\) outside probabilities summable along \(n=2^j\). The demonstration below strengthens the one-center confinement-bridge lemma of the companion manuscript precisely where an exponential-sized mesh matters.

For a fixed pair center all auxiliary balls at \(x\), and use entrance radius \(U=r L^{10}\), exit radius \(V=U L^{10}\), outer stop radius \(R=\sqrt n L^{24}\). The global event \(\max_{i\le n}|S_i|\le\sqrt n L\) ensures no outer stop by time \(n\) for any mesh center; its complement is summable by maximal Azuma. If the walk starts inside \(D(x,U)\), set aside the first piece until exit from \(D(x,V)\); otherwise wait until first entrance at \(U\), without seeing any point in the target before then. The later interior pieces run from first entrance at \(U\) to first exit at \(V\), separated by exterior paths. From \(V\), the probability to exit \(R\) before next entering \(U\) is at least \(c_A\log L/\sqrt L\), by optional stopping of the log potential kernel in the annulus. Indeed \(\log(V/U)=10\log L\), while \(\log(R/U)\le A\sqrt L+O(\log L)\); boundary overshoots introduce only \(O(U^{-1})\) error. Thus more than \(\lceil L\rceil\) completed pieces before the outer exit has probability at most \(\exp(-c_A\sqrt L\log L)\), enough for the union over the mesh.

For the first \(\lceil L\rceil+2\) potential pieces reveal spatial entrance and exit sites and their exterior increment paths, but not lengths or the absolute observation times at the entrances. Conditional on that finite roster the pieces are independent bridges conditioned on their specified first exit point, by product factorization of the finite stopped paths. We will take the maximum over every prefix, and then plug in the actual count up to \(n\), whose dependence on the interior lengths causes no problem. The initial piece, if any, is kept out of the prefix and bounded separately, together with a possible unfinished last piece.

The potential kernel and interior harmonic gradient estimate [Lawler–Limic §§4.4, 4.6 and Theorems 6.3.8–9](https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=131) give uniform conditional first moments as follows. In coordinates relative to the center, for entrance \(|z|\in[U-1,U]\), any tested site \(|w|\le 2r\), and prescribed exit point \(y\), the probability the piece hits \(w\) equals
\[
       \frac{G_V(z,w)}{G_V(w,w)}
               \frac{h_y(w)}{h_y(z)}
       =\frac{\ell_r}{b_r}+O(L^{-8}),\quad
       \ell_r=\frac{2\log(V/U)}{L},\quad
       b_r=\frac{2\log V+\pi c_0}{L}.
\tag{5}
\]
Here \(h_y(\cdot)=P_\cdot(S_{\tau_V}=y)\), \(G_V\) is the killed Green kernel, and \(c_0\) is the additive constant in the simple walk potential asymptotic. The harmonic ratio is \(1+O(U/V)\) by summing the interior Harnack/difference estimate along paths of length \(O(U)\). The Green numerator is \((2/\pi)\log(V/U)+O(L^{-10})\), the diagonal is \((2/\pi)\log V+c_0+O(L^{-10})\), since \(|w|\le2r\) and overshoots are at most one. The conditional mean contribution to \(M_n(x,r)\) of the whole same interior piece is \(\ell_r+O(L^{-8})\) by averaging the visits \(G_V(z,w)h_y(w)/h_y(z)\) over the disk. Uniformly here \(b_r=1+O_A(L^{-1/2})\) and \(\ell_r=O(\log L/L)\). Therefore after \(k\le L+1\) full interior pieces the conditional vacancy mean is \(e^{-k\ell_r/b_r}+o(1)\): multiply the \(k\) independent misses for each site using (5), and then average. The product error is \(O(k(\ell_r^2+L^{-8}))=o(1)\).

For the concentration needed here the moment estimate is factorial with a constant uniform in the moment order. For any one piece, including the initial piece from an arbitrary point within entrance radius, let \(V_E\) be its proportion of visited target sites \(E=x+Q_r\), and let \(O\) be its normalized disk occupation contribution to \(M_n\). For all integers \(h\ge1\),
\[
                 \mathbb E[V_E^h]+\mathbb E[O^h]
                      \le h!\left(C\frac{\log L}{L}\right)^h
\tag{6}
\]
conditionally on its endpoints. To prove the first bound, sample \(h\) independent uniform sites of \(E\). Their being hit is bounded by the sum over their \(h!\) sequential hitting orders, using zero-delay hits for repetitions. Conditional on the specified exit point, each order has probability at most a constant times its unconditioned probability because the terminal ratio \(h_y(w_{\rm last})/h_y(z)\) is bounded. The Markov product averaged backward over the sampled sites now uses the uniform bound
\[
 \sup_{z\in D(x,U+1)}\frac1{|E|}\sum_{w\in E}
       P_z(T_w<\tau_V)\le C\frac{\log L}{L}.
\]
Indeed \(G_V(w,w)\ge cL\), and averaging
\(G_V(z,w)\le C[1+\log(V/(1\vee|z-w|))]\) over a disk or square of radius \(r\) gives \(O(1+\log(V/r))=O(\log L)\), since the average of \(\log(r/(1\vee|z-w|))_+\) is bounded by the lattice ball count. This avoids small exceptional sampled tuples and works with growing \(h\). For the occupation bound order the visit times with ties, average the killed Green factors backward over the disk with the same average \(O(\log L)\), apply the single terminal harmonic ratio, and multiply by \((\pi/L)^h\). This proves (6).

To see explicitly why (6) gives the needed uniform concentration, reveal independent pieces conditioned on their endpoints one at a time for the empirical vacancy after any fixed prefix. The \(j\)-th Doob difference is bounded in absolute value by the realized \(V_{E,j}\) plus its conditional mean, since replacing a piece changes the vacancy by at most the proportions of the old and new ranges of that piece. The conditional centered moments are bounded by \(h! b^h\), with \(b=C\log L/L\); the same is true of the centered occupation contributions. The exponential series gives each such centered difference conditional moment-generating function at most \(\exp(C\lambda^2 b^2)\) for \(|\lambda|\le c/b\). Hence the two-sided deviation at scale \(s\) for a prefix of length at most \(L+1\) has probability at most \(2\exp[-c\min(s^2/(Lb^2),s/b)]\). For \(s=L^{-1/20}\) this beats the \(\exp((2A+o(1))\sqrt L)\) mesh and the \(O(L)\) prefixes; (6) gives an even smaller single-piece exponential tail for the initial and the largest unfinished contribution. Thus the realized vacancy and realized occupation equal \(e^{-k\ell_r/b_r}+o(1)\) and \(k\ell_r+o(1)\), uniformly for the actual random prefix. Since \(k\ell_r=O(\log L)\), replacing \(b_r\) by one costs \(o(1)\). This proves (4).

Finally, rounding a center by at most \(O(rL^{-2})\) and a radius by relative \(O(L^{-2})\) changes the normalized covered fraction by \(o(1)\) uniformly for either lattice shape. The symmetric difference has at most \(C r^2 L^{-2}+C(r+1)\) sites, by the area of its bounded-width boundary strips. We only need (4) on the mesh; this geometric comparison transfers coverage itself to all centers and radii. Centers outside the stated spatial bound cannot see the path at the radii in question on the confinement event.

## 3. Sharp Brownian maximum, with summable errors

Use the diagonal-coordinate KMT coupling in §4 of the centered manuscript, with planar Brownian motion \(W\) of Cartesian variances \(t/2\). Almost surely along the dyadic sequence, the walk occupation at every mesh center/radius is sandwiched by the Brownian occupation with radius shifted by \(\pm L^2\), plus at most one endpoint at time \(n\). This is simultaneous, since the coupling controls the whole path and its unit intervals. In particular \(\pi/|D_r|=(1+o(1))/r^2\), and \(L^2/r\to0\) uniformly.

For an upper estimate, set \(a_r=\log(\sqrt n/r)/\sqrt L\) in this section only. Fix \(0<a_0<A\). Kill \(W\) at distance \(\sqrt n L^3\) from a mesh center. Except on a global Gaussian maximal event with summable probability, no such stop takes place by time \(n\). For \(\rho=r+L^2\), the supremum over starting points of the mean killed occupation of \(D(x,\rho)\) is at most
\[
                 2\rho^2\left(\log\frac{C\sqrt n L^3}{\rho}+\tfrac12\right).
\tag{7}
\]
This follows by integrating the potential upper bound \((2/\pi)\log(C\sqrt n L^3/|z-w|)\) for the killed Green density of generator \(\Delta/4\). The average positive log singularity inside radius \(\rho\) is at most \(1/2\), by radial integration of the full centered singular disk. In particular the mean is at most \((2\max(a_r,a_0)+o(1)) r^2\sqrt L\), uniformly. Ordered-time moments and the Markov property give the occupation's \(h\)-th moment bounded by \(h!\) times the mean bound to power \(h\). Consequently its chance to exceed \([4\max(a_r,a_0)^2+\eta]r^2 L\) is at most
\[
       C_\eta\exp\!\left[-(2\max(a_r,a_0)+c_{\eta,A})\sqrt L\right]
\tag{8}
\]
for each fixed \(\eta>0\) and all large \(n\). Use the exponential parameter \((1-\delta)\) divided by the mean bound in (7), with fixed sufficiently small \(\delta>0\) depending on \(\eta,A\). At each radius the mesh cardinality is at most \(\operatorname{poly}(L)\exp(2\max(a_r,0)\sqrt L)\). Thus the union in (8) is summable along \(n=2^j\), also for all mesh radii larger than \(r_n(a_0)\), whose upper profile is then \(4a_0^2+\eta\).

For the lower estimate, [Dembo–Peres–Rosen–Zeitouni, Theorem 1.2](https://projecteuclid.org/journals/acta-mathematica/volume-186/issue-2/Thick-points-for-planar-Brownian-motion-and-the-Erd%C5%91s-Taylor/10.1007/BF02401841.pdf#page=2) gives the limit 2 for the maximum small-disk occupation over standard covariance-\(I\) Brownian motion run for unit time, divided by \(\varepsilon^2(\log(1/\varepsilon))^2\). For covariance \(I/2\) the constant is 4 by a spatial rescaling. Fix small \(\delta>0\) with \(\delta<a_0\) and split \([0,n]\) into \(\lfloor e^{\delta\sqrt L}\rfloor\) blocks of equal length \(T\). The translated increment paths are independent. In each block, after scaling by \(\sqrt T\), the radius \(r(1-C L^{-2})\) becomes \(\exp[-(a_r-\delta/2)\sqrt L+o(1)]\). By the cited almost-sure limit, with probability tending to one on a canonical unit path it gives occupation at least
\[
            (4-o_\eta(1))\,r^2 (a_r-\delta/2)^2 L
\]
after scaling back, with an arbitrarily small fixed fractional loss and simultaneously for all \(a_r\in[a_0,A]\): all the scaled radii tend uniformly to zero. More explicitly for any fixed \(\zeta>0\) the lower coefficient \(4-\zeta\) works with probability at least \(1/2\) in a block for all these radii for sufficiently large \(n\). The probability no block succeeds is at most \(2^{-\lfloor e^{\delta\sqrt L}\rfloor}\). The successful Brownian disk centers can be rounded to the radius-specific lattice grids, and the walk–Brownian coupling error absorbed, by choosing the fixed \(C\) in \(1-C L^{-2}\) large enough. This transfers the disk occupation lower bound to the corresponding \(M_n\) on the mesh, regardless of which block succeeds or which center is used at each radius.

Combining the mesh-simultaneous summable upper and lower bounds, then letting rational \(\eta,\zeta,\delta\downarrow0\), gives almost surely along dyadic \(n\) the maximum of \(M_n(x,r)\) equal to \(4a_r^2+o(1)\) uniformly in every fixed compact subinterval of \(a_r>0\). By (4), the spatial coverage profile is \(1-e^{-4a_r^2}+o(1)\), including arbitrary intermediate radii and centers by the geometric interpolation in §2. For \(2^j\le n<2^{j+1}\) and fixed radius, coverage is nondecreasing in the time argument; the exponent parameter \(a_r\) at the two endpoint times differs by \(O((\log n)^{-1/2})\) on the compact band. The two endpoint profiles therefore squeeze the same uniform limit for all integer \(n\), proving (1).

## 4. Maximal radii and all maximizing locations

Let \(a_p=\sqrt{-\log(1-p)}/2>0\). Radii \(r_n(a)\) at any fixed \(a>a_p\) are feasible eventually by (1). For \(0<a<a_p\), all radii between \(r_n(a)\) and \(\sqrt n L\) are eventually infeasible: the uniform upper estimate (8) with \(a_0=a\), followed by (4) and interpolation, bounds their maximal covered fractions by \(1-e^{-4a^2}+o(1)<p\). Radii larger than \(\sqrt n L\) cannot qualify by the deterministic \(n+1\) bound on the number of visited sites. The same dyadic squeeze as in §3 transfers the upper-tail statement to all \(n\) (or use monotonicity of the maximal radius). Let \(a\) approach \(a_p\) on either side, proving (2).

To localize, fix any \(A>a_p\). At the single center zero the mean bound (7), with the same radius range as §2, is \(O_A(r^2\sqrt L)\). For any fixed \(\eta>0\), the exponential-moment upper estimate now bounds the probability that \(M_n(0,r)>\eta\) at any mesh radius \(r\ge r_n(A)\) by \(\operatorname{poly}(L)e^{-c_{\eta,A}\sqrt L}\); there is no exponentially-sized spatial union. Borel–Cantelli and (4) show the supremum of the centered covered fraction over those radii tends to zero almost surely. For all intermediate \(n\) use the upper dyadic time and a slightly larger \(A\) in this bound since \(a_r\) changes by \(O(L^{-1/2})\). By (2) all maximizing radii are at least \(r_n(A)\) eventually. If \(|x|\le n^b\) with any fixed \(b<1/2\), translating a square or disk of such radius by \(x\) changes its covered fraction by at most \(C(|x|+1)/r=o(1)\) uniformly, again by the boundary strip. Thus no maximizing center can lie at \(|x|\le n^b\) eventually. The matching upper exponent for every center follows from the path confinement and the radius upper bound, since the shape must meet the walk. Taking countably many \(b\uparrow1/2\) proves (3).