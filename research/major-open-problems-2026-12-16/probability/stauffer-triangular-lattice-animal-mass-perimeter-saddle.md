# Stauffer's two-sided near-critical lattice-animal saddle formula

Proposed proof, not externally refereed. The only near-critical mass input is the leading theorem of R404, as stated below.

## 1. Statements and scope

For triangular-lattice site percolation let \(V\) be the mass of the origin cluster and, on \(1\le V<\infty\), let \(B\) count all distinct outside sites adjacent to that cluster, including interior-hole neighbors. This is not a hull or a bond perimeter. Let \(g_{n,b}\) be the number of translation classes (rotations and reflections not identified) of \(n\)-site connected animals with \(b\) such perimeter sites. Put \(\sigma=36/91\), \(p_c=1/2\), and \(\lambda_n(p)=(p-1/2)n^\sigma\). We use [the R404 leading size theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/analysis-probability-and-optimization/r404-near-critical-cluster-profile/PROOF.md#1-statement) in the form
\[
 q_p(n):=\mathbb P_p(V=n)=n^{-96/91}\{F(\lambda_n(p))+o(1)\},                 \tag{1}
\]
uniformly on compact \(\lambda_n(p)\)-sets, with \(F\) continuous and strictly positive.

**Theorem.** Uniformly for \(p\) in any bounded two-sided critical scaling window, the perimeter conditional on \(V=n\) satisfies a span-one local central limit theorem:
\[
 \sup_{b\in\mathbb Z}\left|\sqrt n\,\mathbb P_p(B=b\mid V=n)
  -\frac1{\sqrt{4\pi}}\exp\left(-\frac{(b-n(1-p)/p)^2}{4n}\right)\right|\longrightarrow0.       \tag{2}
\]
In particular the conditional mean is \(n(1-p)/p+o(\sqrt n)\), variance is \((2+o(1))n\), and all centered scaled moments converge. For \(\widehat p=n/(n+b)\), uniformly on bounded \(\lambda_n(\widehat p)\)-sets the actual animal numbers obey the relative equivalent
\[
 g_{n,b}\sim
 \frac{F(\lambda_n(\widehat p))}{\sqrt{4\pi}}\,
 n^{-187/91-1/2}\,\widehat p^{-n}(1-\widehat p)^{-b}.                         \tag{3}
\]
Thus (3) covers perimeter shifts of order \(n^{1-\sigma}\) about \(b=n\), wider than the central \(\sqrt n\) scale. Moreover, conditional on \(V=n\), for \(\lambda_n(p)\) and \(\lambda_n(\widehat p)\) jointly bounded, the relative equivalent is
\[
 \mathbb P_p(B=b\mid V=n)\sim
 \frac{F(\lambda_n(\widehat p))}{\sqrt{4\pi n}\,F(\lambda_n(p))}
 \exp\big\{-(n+b)D(\widehat p\|p)\big\},                                     \tag{4}
\]
where \(D\) is the binary relative entropy.

Equation (3) establishes the two-sided triangular-lattice scaling ansatz [Stauffer (1979), §5.1, printed pp.53–54, (45a)–(45b)](https://courses.physics.ucsd.edu/2019/Spring/physics235/Stauffer.pdf#page=53): his \(A^n\) equals \(\widehat p^{-n}(1-\widehat p)^{-b}\) with \(A=(1+a)^{1+a}/a^a\), \(a=b/n\). His [§4.1 perimeter width](https://courses.physics.ucsd.edu/2019/Spring/physics235/Stauffer.pdf#page=36) and [Leath (1976)](https://doi.org/10.1103/PhysRevB.14.5046), [Leath–Reich (1978)](https://doi.org/10.1088/0022-3719/11/19/013) predict or numerically study Gaussian perimeter fluctuations. Their variance formula \(n(1-p)/p^2\) agrees with \(2n\) in the window. Fixed-perimeter-ratio exponential growth results, e.g. [Georgakopoulos–Panagiotis (2023)](https://doi.org/10.1017/S0963548323000214), do not give the present polynomial prefactor or local probability. The method of pattern insertion is related to [van der Hofstad–Kager (2007)](https://arxiv.org/abs/0705.4534); the key use here is an equal-mass, unit-perimeter switch. Focused searches located these priors, not the two-sided lattice equivalent. We do not assert Stauffer's broader proposed fixed-\(b/n\) formula away from the critical window, or a universality claim.

## 2. Real exponential tilting gives the central fluctuation

Each fixed animal weight is \(p^n(1-p)^b\), and a translation class of size \(n\) has exactly \(n\) translates containing zero. Thus
\(\mathbb P_p(V=n,B=b)=n g_{n,b}p^n(1-p)^b\).
For a fixed real \(t\), set \(1-p'=(1-p)e^{t/\sqrt n}\). For \(n\) large this defines \(p'\) in the interior, and exactly
\[
 \mathbb E_p[e^{tB/\sqrt n}\mid V=n]= (p/p')^n\,q_{p'}(n)/q_p(n).
\]
Since \(\sigma<1/2\), the two normalized parameters differ by \(o(1)\) uniformly over bounded windows, and (1) gives \(q_{p'}(n)/q_p(n)\to1\). Taylor expansion at fixed \(t\), uniformly with \(p\) near \(1/2\), gives
\[
 n\log(p/p')=\sqrt n\,\frac{1-p}{p}\,t+\frac{1-p}{2p^2}\,t^2+O_t(n^{-1/2}).
\]
The conditional moment-generating functions of \(Z=(B-n(1-p)/p)/\sqrt n\) therefore converge to \(e^{t^2}\). The moment-generating-function continuity theorem gives \(Z\Rightarrow N(0,2)\), and bounds at both \(t=\pm c\) for any fixed \(c>0\) give uniform integrability of every fixed power. This proves the claimed moment and ordinary Gaussian limits; no \(p\)-derivative convergence of (1) is required.

## 3. Equal-mass holes give uniform high-frequency smoothing

Use the fixed tiling of oblique \(\mathbb Z^2\) coordinates by integral squares of side \(21\), with a central footprint \(x+[-4,4]^2\) in each cell. Omit the cell containing zero. In either of the following patterns every footprint site is open except the seven indicated closed sites:
* Pattern \(P\): the site \(x\) and its six nearest neighbors.
* Pattern \(Q\): seven fixed points among the nine sites \(x+\{-3,0,3\}^2\).

In pattern \(P\) the center is not adjacent to any open site, and the other six closed sites are all adjacent to open sites. In \(Q\) every closed site is adjacent to an open site. The open part in either case is connected and includes the whole footprint boundary: in \(P\) the inner holes are in the central \(3\)-by-\(3\) and any remaining inner corner connects to the surrounding open frame; in \(Q\) the open full rows with second coordinate not in \(\{-3,0,3\}\), together with the open frame and one-step links from the remaining rows, suffice. Both patterns have the same number of open sites and change the perimeter by exactly one when the open core belongs to the root cluster. The variable sites have no neighbors outside the footprint.

Here is the finite-energy counting argument supplying linearly many attached occurrences in this *fixed* footprint family. A size-\(n\) cluster touches at least \(n/21^2\) cells, minus one for the omission. Color cells by their row and column modulo three, so cells of a common color have disjoint, nonadjacent one-neighbor collars. An occurrence for counting means pattern \(P\) at the central footprint and its open core belonging to the root cluster. If there are at most \(an\) such occurrences, with \(a>0\) small, at least \(\beta n\) touched nonoccurring cells of some common color are candidates, for an absolute \(\beta>0\) and large \(n\). Choose \(h=\lfloor\delta n\rfloor\) of those cells. In each chosen cell open all sites except the seven prescribed holes of \(P\) (thus the whole cell boundary is open) and close every collar site not in the original root cluster; keep the original cluster collar sites. The root cluster outside the chosen cells is unchanged: original paths through them reconnect along the opened cell boundaries, and every exterior site which can newly attach to a chosen cell is closed unless originally in the cluster. In particular every chosen core attaches, because the cell was touched by the old root cluster and does not contain zero. All other footprint patterns and core memberships stay unchanged (the collars do not touch central footprints of neighboring cells). Hence the output has at most \(\lfloor an\rfloor+h\) occurrences over this single fixed tiling and all chosen cells are recovered among them.

As in the standard insertion estimate, the input probability times \(\binom{\lfloor\beta n\rfloor}{h}\) is at most \(\binom{\lfloor an\rfloor+h}{h}C_0^h\), where \(C_0\) accounts for choosing the old bits in each modified footprint/collar and their bounded Bernoulli weight ratios, uniform for \(p\) in a fixed compact subset of \((0,1)\). More formally one sums product-measure change of variables over each finite flip and selected set of cells (these live within bounded distance of zero at fixed \(n\)); the displayed inverse multiplicity bounds that sum on each output. Choose \(\delta,a>0\) sufficiently small so that the ratio to the input binomial is exponentially small. This proves
\(\mathbb P_p(V=n,\ \text{at most }an\text{ attached occurrences})\le e^{-c n}\).
Divide by (1), which is at least \(c_M n^{-96/91}\) in each bounded window. The conditional exceptional probability remains exponentially small.

Now reveal all states outside the disjoint central footprints. In each footprint reveal its states fully unless they equal \(P\) or \(Q\); in that case reveal only membership in that two-element set. Product independence and equal open/closed counts make the hidden choices independent fair coins under this reveal. Each hidden footprint has the same open boundary and connected core under either choice; hence substitution leaves all exterior connectivity unchanged. It leaves whether this footprint is attached to the root cluster unchanged, and if attached it adds the same number of open sites. Since the cell of zero was omitted, the event \(V=n\) itself is measurable at reveal time. On that event the number \(s\) of hidden attached footprints is finite and measurable. Perimeter changes by exactly one for each attached \(Q\) switch, and by zero for unattached switches (which change only sites in their deep interior). Thus \(B=B_0+\operatorname{Bin}(s,1/2)\) conditional on the reveal, for visible \(B_0,s\). The previous pattern estimate implies \(\mathbb P_p(s<an\mid V=n)\le e^{-c'n}\); every actual attached occurrence of \(P\) is included among the hidden attached footprints.

Consequently, uniformly in the window and \(-\pi\le\theta\le\pi\),
\[
 \left|\mathbb E_p[e^{i\theta B}\mid V=n]\right|
 \le |\cos(\theta/2)|^{an}+e^{-c'n}
 \le e^{-c''n\theta^2}+e^{-c'n}.                                             \tag{5}
\]
This bound concerns the entire lattice frequency range, not just small frequencies.

## 4. Inversion and the saddle window

Fourier inversion on the integers, with \(u=\sqrt n\,\theta\), gives for each integer \(b\) the centered integrand \(e^{-iu(b-n(1-p)/p)/\sqrt n}\,\mathbb E_p[e^{iuZ}\mid V=n]\) on \([-\pi\sqrt n,\pi\sqrt n]\), with prefactor \((2\pi)^{-1}\) for \(\sqrt n\,\mathbb P_p(B=b\mid V=n)\). The characteristic functions converge pointwise to \(e^{-u^2}\) by §2. Estimate (5) gives Gaussian-integrable tails plus a term of total mass \(O(\sqrt n e^{-c'n})\). Thus the \(L^1\) difference from \(e^{-u^2}\) on the real line tends to zero (extend the integrand's characteristic-function factor by zero off its integration interval). This holds along every parameter sequence in a fixed bounded window, and hence uniformly there. Inverting \(e^{-u^2}\) gives (2) uniformly in \(b\).

At \(p=\widehat p=n/(n+b)\) the center is exactly \(b\), so (2) gives the relative equivalent \(\mathbb P_{\widehat p}(B=b\mid V=n)\sim(4\pi n)^{-1/2}\). Multiply by \(q_{\widehat p}(n)\) from (1) and divide by \(n\widehat p^n(1-\widehat p)^b\) to obtain the exact count (3). Finally the same count identity at \(p\), divided by \(q_p(n)\), gives (4): the ratio of the two per-animal weights is \(e^{-(n+b)D(\widehat p\|p)}\), since \(n/(n+b)=\widehat p\). All errors are relative on the stated compact windows by positivity of \(F\); there is no extrapolation to a fixed off-critical perimeter ratio.
