# A sharp shell-count criterion for Newtonian sphere barriers

**Research manuscript, 17 December 2026. Independent proof audit passed; literature priority remains provisional. Scope:** This gives infinitely many equilibria for arbitrary positive masses under convergence of the unrenormalized Newtonian potential and a counting condition. It gives a sharp converse for the sphere-barrier criterion, not a counterexample to equilibrium existence. The original force-only convergence question and the remaining unit-mass force-only conjecture are not claimed.

Let \(d\ge3\), let \(y_i\) be infinitely many distinct points with no finite accumulation in \(\mathbb R^d\), and let \(a_i>0\). Suppose
\[
  \sum_i a_i(1+|y_i|)^{-(d-2)}<\infty .
\tag{1}
\]
Set \(U(x)=\sum_i a_i |x-y_i|^{2-d}\), with \(U(y_i)=+\infty\), and let \(N_j,M_j\) be the number and total mass of sources in \(2^j\le |y_i|<2^{j+1}\), \(j\ge0\). Define
\[
 \Phi_d(N)=\begin{cases}
   \log(2+N),&d=3,\\
   (1+N)^{d-3},&d>3 .
 \end{cases}
\]
Then the following hold.

1. If \(\sum_{j\ge0}\Phi_d(N_j)^{-1}=\infty\), there are radii \(r_k\to\infty\) such that \(\max_{|x|=r_k}U(x)\to0\). Every positive superlevel component is bounded, and \(U\) has infinitely many critical points. In dimension three the hypothesis holds for any polynomial bound on \(N_j\) as a function of \(2^j\), with no lower bound on the masses and no spacing hypothesis on the sites.
2. More generally, the sphere conclusion holds whenever \(\liminf_j (2^{-j(d-2)} M_j)\Phi_d(N_j)=0\). In \(d=3\) one may replace \(\Phi_3(N_j)\) in this last criterion by \(1+H((a_i/M_j)_{2^j\le |y_i|<2^{j+1}})\), the Shannon entropy of the normalized shell masses plus one, interpreting the product as zero for an empty shell.
3. For prescribed counts \(N_j\) and prescribed shell masses \(M_j\) satisfying (1), the limit-inferior condition in part 2 is **necessary and sufficient** for vanishing spherical maxima for every arrangement with those counts and masses. More generally, fix any positive weights \(w_j\ge2^{-j(d-2)}\) and exact counts \(N_j\). Among all configurations of those counts with \(\sum_j w_jM_j<\infty\), vanishing spherical maxima are universal if and only if
\[
  \sum_{j\ge0}\frac{w_j\,2^{j(d-2)}}{\Phi_d(N_j)}=\infty .
\tag{3}
\]
In particular, \(w_j=2^{-j(d-2)}\) is the class in part 1, and \(w_j=1\) gives the exact threshold for finite total mass. When a criterion fails, the counterexample has \(U(re_1)\ge c>0\) on a whole axial tail, but still has infinitely many equilibria on the axis. Counts can be chosen to realize such a barrier even with finite total mass.

**Prior and exact distinction.** J. Clunie, A. Eremenko and J. Rossi, *On equilibrium points of logarithmic and Newtonian potentials*, JLMS (2) 47 (1993), 309–320, [author PDF](https://www.math.purdue.edu/~eremenko/dvi/cer.pdf), Section 2 (Thm 2.11, Conj 2.12) and Section 8 ((8.1), Lemma 8.1), used a spherical radial majorant and then proved infinitely many critical points assuming masses bounded below. J.K. Langley and J. Rossi, *Critical points of certain discrete potentials*, Complex Variables 49 (2004), 621–637, [author PDF](https://www.maths.nottingham.ac.uk/plp/pmzjkl/PAPERS/lr04.pdf), Thm 1.2 and §2, already removed that lower bound under a cumulative count condition, using Cartan's lemma and deletion of short radial intervals. Their d=3 condition includes polynomial count and even \(\log \bar n(r)=O(\phi(r))\) for suitable nondecreasing \(\phi\) with \(\int dr/[r\phi(r)]=\infty\); here \(\bar n\) is the cumulative count. R.V. Trickey's [thesis, Chapter 2](https://eprints.nottingham.ac.uk/14362/1/ThesisMain_Trickey.pdf#page=33), Prop. 2.1.2 and Thm 2.1.5, already allow finite lower growth order in d=3 with (1). Thus no novelty is claimed for arbitrary masses with global polynomial count, for the log factor itself, or for the use of deleted radii. What is new in this draft is the sharp **shell-local** equivalence (prescribed mass and weighted families), its entropy refinement, and the matching necessity. For example, take \(N_{2k}=\lceil\exp(2^{2k})\rceil\), \(N_{2k+1}=1\): the cumulative count has infinite lower order, while the shell criterion applies in every dimension regardless of the within-shell locations.

The original force-only question with arbitrary positive masses, \(\sum_i a_i(1+|y_i|)^{-(d-1)}<\infty\), is stated in [Eremenko's 2015 problem note](https://www.math.purdue.edu/~eremenko/dvi/equil.pdf), equation (1); the distinction from unrenormalized convergence is explicit in equation (2). Trickey's thesis Chapter 6 already treats some force-only renormalized subclasses by growth and gap hypotheses; those are not this criterion. Eremenko credits Rubel's 1989 problem in the introduction to [arXiv:2611.17218](https://arxiv.org/abs/2611.17218); that paper is about the logarithmic planar case, not these Newtonian dimensions. The finite-charge Maxwell extremal question is a distinct problem.

## 1. Retaining enough radii

Write \(s=d-2\). The sum defining \(U\), and its derivatives of every positive order, converge locally uniformly off the poles: for sufficiently distant sources and \(x\) in a fixed compact set, each derivative of order \(k\) is bounded by \(C_{d,k}a_i(1+|y_i|)^{-s-k}\). In particular \(\nabla U=(d-2)\sum_i a_i(y_i-x)/|x-y_i|^d\), and finite level bands in a compact ball stay a positive distance from its finitely many poles because \(U(x)\ge a_i/|x-y_i|^s\).

Fix \(R=2^j\) and \(I=[5R/4,7R/4]\). Contributions from outside the shell \(R\le |y_i|<2R\) to \(U(x)\) are \(o(1)\), uniformly on \(|x|\in I\). In fact the nearer ones are bounded by \(4^s R^{-s}\sum_{|y_i|<R} a_i=o(1)\) by (1): the fixed finite initial part tends to zero and the remaining tail is bounded by a constant times its summable weighted mass. The farther ones are bounded by \(8^s\sum_{|y_i|\ge2R}a_i/|y_i|^s=o(1)\). These statements do not use \(N_j\) or any mass lower bound.

From \(I\) remove \(\{r:|r-|y_i||<\delta\}\) for each in-shell source, where \(\delta=R/[100(1+N_j)]\). The good set has length at least \(R/2-2N_j\delta\ge .48R\). On it the radial majorant for the shell potential is
\[
  G(r)=\sum_{R\le |y_i|<2R}a_i|r-|y_i||^{-s}.
\]
For each source, the integral of its divided-out kernel over the good set is at most \(2\int_{\delta}^{R} t^{-s}\,dt\). For \(s=1\) this is at most \(C\log(2+N_j)\); for \(s>1\) it is at most \(C_d R^{1-s}(1+N_j)^{s-1}\). Averaging finds a radius with \(G(r)\le C_d (M_j/R^s)\Phi_d(N_j)\). The triangle inequality \(|x-y_i|\ge ||x|-|y_i||\) then yields
\[
  \inf_{r\in I}\max_{|x|=r}U(x)
     \le o(1)+C_d M_j R^{-s}\Phi_d(N_j).
\tag{2}
\]
The case \(N_j=0\) has \(G=0\). If the weighted shell sum in (1) is finite and \(\sum_j1/\Phi_d(N_j)=\infty\), its nonnegative terms \(M_j/R^s\) cannot be bounded below by \(c/\Phi_d(N_j)\) for any \(c>0\) eventually. Hence the right side of (2) tends to zero along a subsequence.

For the entropy variant in \(d=3\), instead remove widths \(\delta_i=R(a_i/M_j)/100\). The retained length is unchanged. The \(i\)-th kernel integral is then at most \(2(\log 100-\log(a_i/M_j))\), and summing with weights \(a_i\) gives \(C M_j(1+H)\). This proves the claimed replacement. The bound \(H\le\log N_j\) recovers the count-level criterion.

## 2. Compact split values give infinitely many critical points

The set \(\{U>c\}\), including the poles, is open for every \(c>0\). The spheres of part 1 imply its components are bounded: an open connected subset is path connected, and a path from any inside point to outside a sphere where \(U<c\) would have to meet that sphere. Fix one pole \(y_*\) and arbitrary \(c>0\). There is a second pole \(y\) outside its component in \(\{U>c\}\), since the configuration is locally finite and the component bounded.

Let \(\beta\) be the supremum of levels \(b>0\) at which \(y_*,y\) lie in the same component of \(\{U>b\}\). Then \(0<\beta\le c\): a compact path from one pole to the other has a positive uniform lower bound on its potential, even from the first pole's single term alone. Choose one large sphere enclosing both poles on which \(U<\beta/2\). For levels \(b>\beta/2\), paths joining the poles in a superlevel set must stay inside that sphere.

Suppose there were no critical point at level \(\beta\) in the enclosed ball. Its level band \(\beta/2\le U\le 3\beta/2\) is compact in the interior away from all poles. Therefore for some small \(\epsilon>0\), \(\nabla U\ne0\) on the portion \(|U-\beta|\le2\epsilon\) there. Inside the ball use the smooth vector field \(\chi(U)\nabla U/|\nabla U|^2\), with nonnegative smooth \(\chi\) supported in \((\beta-2\epsilon,\beta+2\epsilon)\) and equal to one on \([\beta-\epsilon,\beta+\epsilon]\), and set it to zero off that band (including poles and outside the large sphere). Its support is compact and contained in the nonvanishing band. Along its flow \(U\) is nondecreasing and rises at unit rate throughout the inner band; pole endpoints are fixed. Apply the time \(2\epsilon\) flow to a path joining the poles at level \(>\beta-\epsilon\). The new path lies entirely at level \(>\beta\), and its compact image has minimum potential strictly greater than \(\beta\) by lower semicontinuity. This contradicts the definition of \(\beta\). Thus some critical point has value \(0<\beta\le c\). Since \(c>0\) was arbitrary and each critical point has strictly positive value, there are infinitely many distinct ones. This argument does not assume critical point isolation or that precisely two components split at a critical value.

## 3. Sharpness for prescribed mass and weighted count tests

For prescribed counts and shell masses, (2) proves sufficiency. If the limit inferior in part 2 is positive (possibly \(+\infty\)), then \(N_j\ge1\) eventually. Put the \(N=N_j\) points at the centers of the \(N\) equal intervals partitioning \([R,2R]\) on the positive \(e_1\) axis, and give each mass \(M_j/N\). Write \(h=R/N\). For any \(r\in[R,2R]\) and \(N\ge2\), at least \(\lfloor N/2\rfloor\) consecutive points on one side of \(r\) have distances at most \(h,2h,\ldots,\lfloor N/2\rfloor h\) (if \(r\) is a pole the conclusion is immediate). Their total kernel contribution before the weight is applied is at least
\[
  h^{-s}\sum_{k\le\lfloor N/2\rfloor}k^{-s}
     \ge c_d R^{-s}N\Phi_d(N).
\]
For \(N=1\) the same lower bound up to the dimension constant follows from the sole center's distance at most \(R/2\). Hence \(U(re_1)\ge c_d (M_j/R^s)\Phi_d(N_j)\ge c>0\) throughout the axial tail. In particular its entire tail belongs to an unbounded strict superlevel component at any level below \(c\). The constructed configuration has the given strong convergence, since weight \((1+|y_i|)^{-s}\) within a shell is uniformly comparable to \(R^{-s}\).

For the weighted-family criterion, our assumption \(w_j\ge R^{-s}\) guarantees (1). If (3) diverges and \((M_j/R^s)\Phi_d(N_j)\) were eventually at least \(\eta>0\), then \(\sum_jw_jM_j\ge\eta\sum_{j\ \mathrm{large}} w_jR^s/\Phi_d(N_j)=\infty\), contradiction. If (3) converges, its summands dominate \(1/\Phi_d(N_j)\), so \(N_j\ge1\) eventually. Set \(M_j=R^s/\Phi_d(N_j)\) for all large \(j\) and fill earlier nonempty shells arbitrarily. This makes the product in part 2 identically one and gives finite weighted sum by (3). The preceding construction supplies the obstruction. For example, with \(N_j=\lceil\exp(2^{jd})\rceil\), even \(\sum_j M_j<\infty\).
The examples do not refute equilibrium existence: on every gap between consecutive axial poles, the force points along the axis, varies continuously, and has opposite signs near the two endpoints because each endpoint singularity dominates its locally bounded other terms. There is at least one equilibrium in each gap. This explicitly separates failure of the sphere-barrier method from failure of the original conjecture.

## Priority and remaining gates

The targeted search found the 1993 and 2004 sphere arguments and Trickey's refinements, but not the exact shell-local criterion, entropy variant, or necessity for the prescribed mass classes. The primary-source comparison above is essential: the compact split argument and logarithmic/power shape of the older cumulative count estimates are not new. The major unspecified class remains configurations with only force convergence, and even with (1) the method does not handle arbitrary explosive counts. No journal publication or Lean verification is claimed.
