# Sharp Aizenman multiplicity in the joint mesoscopic regime

*Research draft. Independently checked; no external peer review.*

This extends the [sequential continuum-limit theorem](aizenman-critical-percolation-sharp-spanning-cluster-rate.md). Use critical triangular site percolation of mesh \(\eta\), free inside \([0,a]\times[0,1]\), with a fixed \(a>0\). Let \(C_\eta(a)\) count its distinct blue components crossing left to right. Then for **every** joint sequence \(k\to\infty\), \(\eta k\to0\),
\[
 \boxed{\quad-\log\mathbb P(C_\eta(a)\ge k)\sim (2\pi a/3)\,k^2.\quad}        \tag{1}
\]
The same equivalent holds for \(\mathbb P(C_\eta(a)=k)\). This does not cover \(k\) comparable to the inverse mesh, or square-lattice bond universality. It strengthens the order of limits in [Aizenman 1996 (3.13)](https://arxiv.org/pdf/cond-mat/9609240#page=16) in the conformally established model. The two ingredients are a boundary-error comparison with *independent* blocks for the transverse strip, and an all-blue max-flow gluing for the fixed-count longitudinal strip.

## 1. Uniform transverse cumulants

Let \(C_{\eta,H}\) count distinct blue clusters joining the vertical sides of \([0,1]\times[0,H]\). For every arbitrary joint \(\eta\downarrow0,\ H\to\infty\) and \(t\in\mathbb R\),
\[
 H^{-1}\log\mathbb E e^{t C_{\eta,H}}\longrightarrow
       \Lambda(t)=\pi q(t),\qquad \mathbb E e^{-q(t) Z}=e^{-t/2},          \tag{2}
\]
where \(Z\) is the same explicit Jiang–Yao decrement as in the continuum note. In particular the full speed-\(H\) LDP with the continuum rate \(J(u)=2u I_Z(\pi/(2u))\), \(J(0)=\pi/3\), transfers to the joint regime.

Here is a pathwise localization. Fix \(L\ge3\), split the strip transversely into disjoint bands of heights \(L\) except a last one of height in \([L,2L)\), and let \(C_i\) count distinct crossers in the individual bands. Rounded discrete boundary rows are assigned to just one band. With \(b\) bands, put \(S=\sum_i C_i\). Then
\[
             S-2b\ \le\ C_{\eta,H}\ \le\ S+\sum_{j=1}^{b-1} E_j.           \tag{3}
\]
For the lower inequality, discard the top and bottom blue spanning clusters in each band, if they exist. A remaining one has yellow spanning crosscuts between it and its two flanking blue crossers by the same planar separation as in (2) of the sequential note. Those yellow crosscuts meet both vertical sides of the *whole strip*. They prevent the remaining cluster from reaching either horizontal seam of its band, and hence from any new external connection. All these retained crossers are distinct globally.

For the upper inequality, for each global crossing cluster choose one simple blue crossing. If it stays in a band it is counted there and cannot be identified there with a path of another global cluster. Otherwise assign it to one seam that its path visits. At a path vertex within \(O(\eta)\) of the seam, one of the vertical-side endpoints is at horizontal distance at least \(1/2-O(\eta)\); its subpath up to first exit from a fixed small square about the vertex supplies a local blue arm. The paths used for distinct global clusters are vertex-disjoint. One can choose \(E_j\) with the following concrete deterministic domination: cover the seam by a fixed number of small squares of radius \(r=1/64\); for a path assigned to such a square (enlarge the cover by one mesh), take its first exit from the concentric square of radius \(4r\). According to the exit side, its last segment from the line on the corresponding side of the inner \(2r\) square is a full crossing of the fixed rectangle between that line and the outer side, restricted in the other coordinate to the outer square's width. Sum the maximal numbers of disjoint blue crossings of all these finitely many rectangles. This is \(E_j\). Small rounding of boundary lines is harmless by choosing the inner and outer margins strict and ordinary adjacent exterior rows for the crossing. Use independent original lattice colors outside the full strip if a cover box protrudes; this can only enlarge the dominating score. The \(E_j\)'s use disjoint windows \(|y-y_j|\le1/2\) at different seams, so are independent. Independence between an \(E_j\) and an adjacent \(C_i\) is neither true nor needed.

Uniformly in small mesh and any relative translations, the scores of every fixed-aspect source rectangle just used have Gaussian upper tails in the number of disjoint blue paths. Indeed an odd number \(2h-1\) of disjoint paths has the same tail probability as \(h\) distinct crossers by the sequential note's color switch. Apply [Aizenman, Theorem 3 and the strip proof (3.4)–(3.5)](https://arxiv.org/pdf/cond-mat/9609240#page=12) to these bounded-aspect rectangles: the RSW and disjoint-strip proof is uniform in mesh and such translations. If the bound is stated only up to a fixed small fraction of a side measured in lattice spacings, monotonicity of the tail and the deterministic \(O(1/\eta)\) bound on the number of crossing paths extend it to its full support with a weaker constant. Consequently \(\sup_{\eta,j}\mathbb E e^{w E_j}<\infty\) for every fixed \(w\ge0\), by a union bound over the fixed number of source rectangles. Similarly the \(C_i\) law for any fixed \(L\)-band has uniform exponential moments of every order, and the final height-\([L,2L)\) band contributes uniformly \(O_{t,L}(1)\) to the log moment. This uses only fixed-aspect uniform estimates, not the desired joint limit.

For each fixed \(L,t\), the log moment per complete band tends to \(\log\mathbb E e^{t C_L}\) from the continuum note. Uniformity over all microscopic phase shifts of the band follows by the same fixed-pattern marked domain limit along any such sequence, and the preceding uniform moments. Band counts are independent. Fix \(p>1\), write \(p'=p/(p-1)\), and \(E=\sum E_j\). For \(t\ge0\), the two sides of (3) give \(e^{-2tb}\mathbb E e^{tS}\) as a lower bound for \(\mathbb E e^{t C_{\eta,H}}\), and Hölder gives
\[
 \mathbb E e^{t C_{\eta,H}}\le
   (\mathbb E e^{pt S})^{1/p}(\mathbb E e^{p't E})^{1/p'}.
\]
At fixed \(p,t\) the last term costs \(O_{p,t}(b)\) in logarithms, independent of \(L\). For \(t<0\) the first inequality instead gives \(e^{-2tb}\mathbb E e^{tS}\) as an upper bound. For the lower bound use \(C_{\eta,H}\le S+E\) and, with \(h=1/p<1\), the inequality
\[
 \mathbb E e^{htS}\le(\mathbb E e^{t(S+E)})^h
       (\mathbb E e^{-ht E/(1-h)})^{1-h}.
\]
This is Hölder applied to the product with the positive seam transform, and once again that seam term costs \(O_{p,t}(b)\). Divide by \(H\), first take the joint limit at fixed \(L,p\), and then let \(L\to\infty\). The complete-band contribution tends to the continuum \(\Lambda\) from §2 of the sequential note, with upper/lower relaxed tilts \(\Lambda(pt)/p\) and \(\Lambda(ht)/h\) in the appropriate sign cases, and all seam and \(\pm2tb\) terms vanish. Let \(p\downarrow1\). This proves (2). The explicit \(\Lambda\) is finite and differentiable on the whole real axis, so the Gärtner–Ellis theorem gives the LDP (exponential tightness also follows from (2) at positive tilts). Its dual is \(J\), computed in the continuum note; for thresholds \(u>u_*=\sqrt3/4\) the upper-tail limit is \(J(u)\) by continuity and strict increase.

## 2. Uniform fixed-count longitudinal exponent

Let \(P_{\eta,r}(H)\) be the probability of \(r\) vertex-disjoint all-blue long-direction crossings of \([0,H]\times[0,1]\). For every fixed \(r\ge1\) and arbitrary joint \(\eta\downarrow0,\ H\to\infty\),
\[
          -\frac1H\log P_{\eta,r}(H)\longrightarrow
                         \frac{\pi r(r+1)}6 .                              \tag{4}
\]
The continuum fixed-aspect limit \(P_r(L)\) satisfies \(-L^{-1}\log P_r(L)\to\pi r(r+1)/6\), by the conformal map to half-plane arms and [Smirnov–Werner Theorem 3 and (3), (6), (7)](https://arxiv.org/pdf/math/0109120#page=4), as justified for fixed patterns in the sequential note. For one direction of (4), divide \([0,H]\) into disjoint length-\(L\) blocks and a remainder. A crossing family restricts to \(r\) disjoint paths in each complete block. Independence, the fixed-\(L\) limit (uniform over microscopic phase shifts), and then \(L\to\infty\) give the lower bound on the cost.

For the other direction, cover \([0,H]\) by \(m=\lceil(H-1)/(L-1)\rceil\) blocks of equal length \(L_H=1+(H-1)/m\to L\), with consecutive overlaps of width one. Require \(r\) disjoint blue long crossings of every block and \(r\) disjoint blue transverse crossings of every overlap, with the transverse crosscuts confined to the inner half of its width and meeting the same top and bottom boundary-cell arcs of the strip as the neighboring blocks. The overlap event has probability at least a constant \(c_r>0\) uniform in small mesh, by placing \(r\) disjoint narrow rectangles and using RSW. To see the required gluing rigorously, delete any set of at most \(r-1\) sites. In every required family one witness path survives; a chosen surviving transverse path in each overlap must intersect the surviving long paths in both neighboring blocks by the planar crossing intersection. All these surviving representatives therefore connect the two global end faces. The vertex version of Menger's theorem gives the full \(r\) disjoint long crossings before any deletion. The positive overlap margins guarantee the intersection with any standard mesh rounding. All constraints are increasing in blue, so Harris–FKG gives the product lower bound without independence of overlapping blocks. The upper bound on the cost is at most \([-\log P_r(L)-\log c_r]/(L-1)\); let \(L\to\infty\). This is an all-blue strip version of the short-collar gluing in Smirnov–Werner §3.2, not a simultaneous limit assumed from their continuum formula. The color-switch equality of their Remark 2 transfers (4) to any specified color pattern only **after** this all-blue gluing; no mixed-color FKG is being asserted.

## 3. Both bounds along every mesoscopic sequence

Repeat the two slicings from the sequential note. For the upper probability bound use \(m_k=\lfloor ak/u\rfloor\) independent narrow vertical rectangles at fixed \(u>u_*\). After rescaling their width to one, each is a transverse strip of height \(m_k/a\) and mesh \(\eta m_k/a=o(1)\), up to a one-row rounding adjustment. Every strip has at least \(k\) distinct crossers if the full rectangle does. By (2) and the upper-tail rate, each strip has cost asymptotic to \((m_k/a)J(u)\). This is uniform in the strip index: any sequence of selected phase shifts obeys the proved joint estimate. The resulting lower bound for the cost in (1), divided by \(k^2\), is \(aJ(u)/u^2\); now \(u\to\infty\).

For the lower probability bound use \(b_k=\lceil k/j\rceil\) independent horizontal bands at fixed \(j\ge1\), each with \(2j+1\) alternating long crossers starting and ending yellow. The guards make the \(j\) blue clusters from each band distinct globally. The rescaled mesh in each band is \(\eta b_k=o(1)\), and the aspect is \(a b_k\to\infty\). Equation (4) gives cost \(\big(\pi(2j+1)(2j+2)/6+o(1)\big)a b_k\) per band, uniformly in its phase. Divide the total by \(k^2\) and then let \(j\to\infty\). The two bounds agree, using \(J(u)/u^2\to2\pi/3\).

Finally the exact-count distinction costs only a bounded factor. By the color-switch identity, the \(k+1\) and \(k\) tails equal the respective probabilities of \(2k+1\) and \(2k-1\) disjoint yellow paths. The former gives a disjoint occurrence of the latter event and two additional one-crossing events; BK bounds its probability by the latter times the squared one-crossing probability. For this fixed aspect \(a\), that one-crossing probability stays strictly below one by RSW. Subtract the tails. This is the same exact-versus-tail issue already noted in Aizenman's Theorem 3 remark, and adds no separate novelty claim.

## 4. A one-rectangle continuum upper bound

There is a shorter upper proof after taking the continuum limit first (Stanley’s observation). Rotate and rescale the fixed rectangle to the transverse strip of height \(H=1/a\), so the sequential note's law (3) and the **upper** side of its Koebe sandwich (4) give \(K(a,k)\le\mathbb P(S_{2k-1}\le\pi/a)\). For \(n=2k-1\), Markov's inequality and \(\log M(-q)=-\pi\sqrt{2q/3}+O(1)\), at the optimizing \(q\asymp n^2\), yield
\[
             -\log K(a,k)\ \ge\ (\pi a/6)(2k-1)^2-O_a(k).
\]
Using only the upper side is essential: the opposite constant Koebe offset cannot be neglected in fixed aspect. This short continuum argument does not replace the joint strip estimate above.
