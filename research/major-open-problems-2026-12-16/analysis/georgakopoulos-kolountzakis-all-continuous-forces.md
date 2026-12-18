# One-dimensional equilibrium rigidity for every continuous integrable repulsive force

Research draft, 18 December 2026. Proposed proof, not externally refereed.

**Theorem.** Let \(F:(0,\infty)\to(0,\infty)\) be continuous and strictly decreasing with \(\int_1^\infty F(r)\,dr<\infty\). A locally finite set \(X\subset\mathbb R\) with at least two points, with finite and equal one-sided total forces \(\sum_{y\in X:y<x}F(x-y)\) and \(\sum_{y\in X:y>x}F(y-x)\) at each \(x\in X\), is an arithmetic progression. Conversely such progressions are equilibria. No derivative, small-distance or a priori gap control is assumed.

This is the continuous-force case of [Georgakopoulos–Kolountzakis, Proc. AMS 145 (2017), 3501–3511, Problem 1, pp. 3501–3502](https://wrap.warwick.ac.uk/id/eprint/86750/7/WRAP-particles-equilibrium-real-line-Georgakopoulos-2017.pdf#page=3). Their progression-force integrability assumption is equivalent to the integral here by monotonicity. The question also permits discontinuous strictly decreasing forces; this note makes no claim about them. Their Theorem 1 handles an attained extremal gap. [Ferudun, arXiv:2610.06944v1, Theorem 1.2](https://arxiv.org/pdf/2610.06944#page=2) proves the pure-power case \(F(r)=r^{-s}\) for \(1<s\le2\), including Benjamini's inverse-square question; the [November 2026 trureturing proof](https://the-omega-institute.github.io/trureturing-mdbook/Problems/op-ferudun2610s2.html) completes the pure-power range \(s>2\). We use the shifted equilibrium comparison and reciprocal gap coordinates from that line, but bound force *fluxes*, not derivative-weighted conductances. A targeted search found no earlier all-continuous-force theorem.

## 1. Shifted flux and cut bound

Local finiteness and equilibrium let us enumerate the points increasingly as \(a_i\), \(i\in\mathbb Z\): any finite endpoint would feel a nonzero force. Set \(g_i=a_{i+1}-a_i\), \(u_i=1/g_i\). For \(i<j\) let \(D=a_j-a_i,\ D'=a_{j+1}-a_{i+1}\) and
\[
 A_{ij}=F(D)-F(D'),\qquad A_{ji}=-A_{ij},\quad A_{ii}=0.
\]
Then \(A_{ij}\) has the sign of \(u_i-u_j\), because \(D'-D=g_j-g_i\). Subtract the net forces at \(a_i\) and \(a_{i+1}\), matching the particle with index \(j\) in the first to \(j+1\) in the second. This gives \(\sum_j A_{ij}=0\), with absolute convergence by the one-sided assumptions. If \(u\) is nonconstant, choose \(b>0\) so \(U=\{i:u_i<b\}\) is nonempty and proper, take an anchor \(i_0\in U\), and put \(\epsilon=1/b\). For every \(i\in U\), \(s_i:=\sum_{j\in U}A_{ij}>0\), since it equals \(-\sum_{j\notin U}A_{ij}\) and each latter summand is strictly negative. A finite \(U\) is already impossible by antisymmetry.

Let \(\mu\) be the positive Stieltjes measure for \(-dF\). For each cut between induced consecutive indices in \(U\), take corresponding physical position \(c=a_{k+1}\) where \(k\) is the last selected left index. In the orientation \(D<D'\), the event \(D\le R<D'\) says \(a_j-R\le a_i<a_{i+1}<a_{j+1}-R\) with possible equality on the first boundary. For each left \(i\) there is at most one \(j\) since \(a_i+R\in[a_j,a_{j+1})\). Also \(a_i\in[c-R,c]\) and the selected left endpoints are \(\epsilon\)-separated. So there are at most \(1+R/\epsilon\) such pairs. For the other orientation reflect the configuration (mapping gap \(i\) to gap \(-i-1\)) and exchange the roles of \(D,D'\); the same estimate holds. No pair contributes at \(R<\epsilon\). As \(\int_{\epsilon}^\infty R\,\mu(dR)<\infty\) by integration by parts, the total absolute flux across every selected cut is bounded by \(C_b=2\int_{\epsilon}^\infty(1+R/\epsilon)\,\mu(dR)\). The flux mediated by radii \(R>L\) is uniformly \(o(1)\) as \(L\to\infty\). The estimate also holds with an additional nonnegative measurable weight of \(R\) in the integral.

We will need a more precise consequence of continuity:
\[
 \sup_{\rm cuts}\sum_{\substack{i\text{ left},\,j\text{ right}\\i,j\in U,\ |u_i-u_j|\le\eta}} |A_{ij}|
 \ \longrightarrow 0\qquad(\eta\downarrow0).                       \tag{1}
\]
First discard \(R>L\) at arbitrarily small uniform cost. For \(D<D'\) with \(D\le L\), \(g_i\le L\) and therefore when \(\eta<1/(2L)\), \(g_j\le2L\) and \(|D'-D|=|g_j-g_i|\le 2L^2\eta\). Both endpoints lie within \(L\) of the cut in the original configuration, so there are at most \((1+2L/\epsilon)^2\) pairs. Their total is at most this fixed number times the modulus of continuity of \(F\) on \([\epsilon,2L]\) at \(2L^2\eta\), after decreasing \(\eta\) if necessary. The reflected case is identical. Let \(\eta\) go to zero first, then \(L\) to infinity.

## 2. Test the strictly positive divergence

Write \(\kappa(i)\) for induced integer rank on \(U\), anchored at \(\kappa(i_0)=0\). Put \(f_i=(1-|\kappa(i)|/N)_+\), \(w_i=b-u_i\), \(\psi_i=f_i^2 w_i\). The cutoff has total variation at most 2 and finite support. Also
\[
 |f_i-f_j|\le \min(1,\min(D,D')/(\epsilon N)),
\]
because the physical distances \(D,D'\) each include at least \(|\kappa(i)-\kappa(j)|\) selected gaps, using the left and right half-open index intervals, respectively. Thus
\[
 s_{i_0}w_{i_0}\le \sum_{i\in U} \psi_i s_i
   =\sum_{i<j;\ i,j\in U} A_{ij}(\psi_i-\psi_j).                  \tag{2}
\]
For an unordered pair, relabel its ends in the next calculation so \(u_i\ge u_j\), \(\delta=u_i-u_j\ge0\), \(w_j=w_i+\delta\). With \(d=f_i-f_j\), its contribution equals \(|A_{ij}|(2w_i f_jd+w_i d^2-\delta f_j^2)\). If \(\delta\ge\eta>0\), complete the square to bound it from above by \(|A_{ij}|(b+b^2/\eta)d^2\). By the cutoff bound, \(d^2\) is at most \(\min(1,R/(\epsilon N))\) times the sum of absolute cutoff increments across intervening selected cuts, for each contributing \(R\) between \(D,D'\). The cut estimate and total variation bound give \(o_N(1)\) for these pairs at any fixed \(\eta\), by dominated convergence of \((1+R/\epsilon)\min(1,R/(\epsilon N))\) with respect to \(\mu\). If \(\delta<\eta\), the same contribution is at most \(2b|A_{ij}||d|\) by discarding the negative term in \(w_i(f_i^2-f_j^2)-\delta f_j^2\); (1) and the total variation bound make the sum uniformly \(o_\eta(1)\). The right side of (2) thus has nonpositive upper limit, upon taking \(N\to\infty\) then \(\eta\downarrow0\), contradicting the fixed positive lower bound. The gaps are all equal, and the converse follows by monotonicity and left-right symmetry.
