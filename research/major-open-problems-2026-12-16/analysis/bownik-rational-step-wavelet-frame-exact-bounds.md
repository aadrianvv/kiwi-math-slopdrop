# Exact wavelet frame bounds for rational polyhedral Fourier step masks

Let \(q\ge2\) be an integer and \(d\ge1\). Take finitely many generators \(\psi_\nu\) on \(\mathbb R^d\), whose Fourier transforms \(a_\nu\) are compactly supported step functions, constant on the chambers of finite rational affine hyperplane arrangements. Their step values may be arbitrary complex numbers. Use the Fourier convention \(e^{-2\pi i x\cdot \xi}\), the scalar dilation \(qI_d\), and translations by \(\mathbb Z^d\). We give a finite Bessel test and, in the Bessel case, **a finite exact calculation of both sharp frame bounds**, allowing a zero lower bound. If any generator fails to vanish in a neighborhood of zero, the system is not Bessel; we make no lower-bound assertion in that case. Otherwise there are finitely many types \(i\), explicit Hermitian matrices \(A_i\), and fixed matrices \(W_{i,c}\) to child types \(j(i,c)\), all of a common finite channel dimension, such that the sharp bounds \(L,U\) are
\[
\begin{aligned}
 L&=\sup\Big\{\lambda:\exists R_i\succ0,\quad
    R_i+\sum_c W_{i,c}R_{j(i,c)}^{-1}W_{i,c}^*
       \preceq A_i-\lambda I\ \text{for all }i\Big\},\\
 U&=\inf\Big\{\Lambda:\exists R_i\succ0,\quad
    R_i+\sum_c W_{i,c}R_{j(i,c)}^{-1}W_{i,c}^*
       \preceq \Lambda I-A_i\ \text{for all }i\Big\}.
\end{aligned}\tag{1}
\]
Every \(\lambda<L\) and \(\Lambda>U\) is feasible; we do not require feasibility at equality. These are linear matrix inequalities by Schur complementation, so for algebraic step values this gives an exact semialgebraic decision procedure and real algebraic sharp bounds. No polynomial bit-complexity is claimed.

In dimension one the hypotheses include **all** compactly supported Fourier step masks with rational breakpoints, with no restriction on the support width. In higher dimensions \(qI_d\) is a scalar integer dilation, not an arbitrary expansive matrix.

## 1. Fourier aliases, native bands, and residue blocks

Put \(h=\widehat f\). Fourier-series Parseval gives the affine coefficient energy
\[
 \mathcal E(h)=\sum_{\nu,j}
   \int_{[0,q^j)^d}
       \left|\sum_{k\in\mathbb Z^d}
          \overline{a_\nu(q^{-j}x+k)}h(x+q^j k)\right|^2\,dx .\tag{2}
\]
Indeed the scale-\(j\) coefficients of generator \(\nu\) are the Fourier-series coefficients of the periodicization of \(q^{jd/2}h(q^j t)\overline{a_\nu(t)}\) on the unit cube. In (2) we have changed variables \(x=q^j t\). If a nonzero mask chamber accumulates at zero, it contains \(q^{-j}E\) for all sufficiently large \(j\), with \(E\) some bounded positive-measure open set: at the hyperplanes through zero choose a strict direction toward the chamber, and the other hyperplanes impose just a small-distance condition. Set \(h=\mathbf1_E\). For all large \(j\) no two frequencies in \(E\) can be aliases modulo \(q^j\mathbb Z^d\), so the terms for that generator alone are bounded below independently of \(j\), proving the non-Bessel assertion.

Henceforth choose \(0<\delta<M\) such that every nonzero mask value is supported where \(\delta\le\|\xi\|_\infty\le M\). This gives a finite upper bound in (2): each alias sum has uniformly bounded length, each frequency participates in uniformly many scales, and each mask is bounded. In particular we may expand (2) as a diagonal and a sum over alias pairs. When distinct \(x,y\) contribute to a common alias term at scale \(j\), they satisfy
\[
 x-y\in q^j\mathbb Z^d,\qquad
 \delta q^j\le \|x\|_\infty,\|y\|_\infty\le Mq^j .
 \tag{3}
\]
Let \(J(x)\) be the native index \(q^{J(x)-1}<\|x\|_\infty<q^{J(x)}\), ignoring the null boundaries. Fix integers \(\ell\ge1\) and \(R\ge1\) with \(M\le q^\ell\) and \(R\ge 1+\log_q(M/\delta)\). By (3), a contributing pair has \(|J(x)-J(y)|\le R\) and \(j\ge \max(J(x),J(y))-\ell\). The latter follows since \(q^{J(x)-1}<Mq^j\le q^{\ell+j}\), and likewise for \(y\). Thus the pair agrees modulo both native lattices \(q^{J(x)-\ell}\mathbb Z^d\) and \(q^{J(y)-\ell}\mathbb Z^d\).

Group \(R\) consecutive native levels into block level \(b\in\mathbb Z\), containing \(J=Rb,\ldots,Rb+R-1\). Write \(L_b=q^{Rb-\ell}\), and for each block level group frequencies by their vector remainder \(r\in[0,L_b)^d\) modulo \(L_b\mathbb Z^d\). For \(u=r/L_b\in(0,1)^d\), the finitely many channels in the block \((b,r)\) have frequencies
\[
  \xi=L_b(p+u),\qquad
  p=q^k n+s,\quad 0\le k<R,\quad
  s\in\{0,\ldots,q^k-1\}^d,
 \tag{4}
\]
where \(n\in\mathbb Z^d\) ranges over the fixed cube shell for which
\(q^{\ell-1}<\|n+u'\|_\infty<q^\ell\) for \(u'\in(0,1)^d\). This condition on \(n\) is independent of \(u'\), because both cube boundaries have integral coordinates. Indeed at native index \(Rb+k\), the finer remainder for the lattice \(L_bq^k\mathbb Z^d\) is \(r+L_bs\), so that \(u'=(u+s)/q^k\). Conversely (4) gives exactly the channels in all those native bands, disjointly. Denote the vector of their \(h\) values by \(H_b(r)\). Thus
\(\|h\|_2^2=\sum_b\int_{[0,L_b)^d}\|H_b(r)\|^2\,dr\).

Every off-diagonal interaction lies within a block or between a block \((b,r)\) and one of its \(q^{Rd}\) possible children
\[
   (b+1,\ r+L_b c),\qquad c\in\{0,\ldots,q^R-1\}^d .\tag{5}
\]
Indeed (3) and \(|J(x)-J(y)|\le R\) force the two block levels to agree or differ by one, and their remainders agree modulo the smaller base lattice. Every child has exactly one such parent, whether or not its cross-interaction matrix is zero. In particular the sum of all child integrals in \(dr\), at fixed \(b\), is the integral in the remainder variable of level \(b+1\), with Jacobian \(1\) on each child translate. No choice of a measurable root or graph-orbit section is used.

## 2. Finite rational types and the energy matrices

Expand (2) and collect all contributions internal to a block in its Hermitian matrix \(A(u)\), and those from the block to its child \(c\) in \(W_c(u)\), with quadratic energy
\[
\mathcal E(h)=\sum_b\int_{[0,L_b)^d}
\left[
  H_b(r)^* A(u) H_b(r)
  +2\operatorname{Re}\sum_c H_b(r)^*W_c(u)H_{b+1}(r+L_b c)
\right]\,dr .\tag{6}
\]
The diagonals of \(A(u)\) include the squared contributions from **all** scales for each channel, including alias tests involving other blocks. There is no diagonal adjustment when restricting (6) to supported blocks. To compute each entry, sum over all generator/scales for which the two channels are in the same alias term, including all possible repeated contributions. The two frequencies are \(L_b(p+u)\), \(L_b(p'+u)\) within a block, or \(L_b(p+u)\), \(L_b(c+q^Rp'+u)\) across blocks. For these channel pairs the congruence in (3) depends only on the integer channels and \(j-(Rb-\ell)\), not on \(u\). By the support annulus, only finitely many relative scales \(j-(Rb-\ell)\) can contribute, uniformly in \(b,u\). Each mask is evaluated at a rational affine rescaling of \(u\) at such a relative scale. Thus \(A(u),W_c(u)\) are explicit step matrices with rational hyperplane breakpoints, independent of \(b\). The translations used in (6) and the uniform boundedness from (2) justify the expansion by absolute integrable estimates for the pair terms.

Form a finite arrangement on the unit cube, using the hyperplanes cutting these step matrices and closing their intercepts as follows. Write each normal as an integral vector \(p_0\ne0\). For each such normal, include all intercepts in the range of \(p_0\cdot u\) on the cube whose fractional parts are forward iterates, under multiplication by \(q\) modulo \(1\), of the original rational intercepts of this normal. This is finite. A type is a full-dimensional open chamber of the resulting arrangement in \((0,1)^d\). A child map
\[
 u\longmapsto (u+c)/q^R
\]
sends an entire open chamber into a single open chamber: the preimage of a cut \(p_0\cdot v=s_0\) is \(p_0\cdot u=q^R s_0-p_0\cdot c\), and this is already a cut if it meets the interior. This defines the child type \(j(i,c)\); matrices are constant \(A_i,W_{i,c}\) on type \(i\). Boundaries and their preimages may be discarded, since at each block level there are finitely many cuts and only countably many levels and addressed maps. Every full-dimensional type is realized on sets of positive measure at every block level.

## 3. Exact lower and upper matrix inequalities

For a child edge at type \(i\) into type \(j\), completing the square with \(R_j\succ0\) gives
\[
 2|\langle v,W_{i,c}w\rangle|
 \le \langle v,W_{i,c}R_j^{-1}W_{i,c}^*v\rangle+\langle w,R_jw\rangle .
\]
In (6) every child has just one parent; the remainder-variable translations in (5) preserve measure. Sum these estimates, charging each type-\(i\) block its own \(R_i\) from its parent and its outgoing terms. The inequalities in (1) now give respectively \(\mathcal E(h)\ge\lambda\|h\|_2^2\) and \(\mathcal E(h)\le\Lambda\|h\|_2^2\).

Conversely, fix a type \(i\) and a positive-measure open set of root remainders \(I\) lying in that type in a fixed block level \(b\). Keep all descendant blocks down to a fixed depth \(n\); for every descendant address take an arbitrary constant vector of \(h\) values on the corresponding translated remainder set, and set \(h=0\) on all other blocks. At a given depth \(m\), the remainder sets have the form \(I+L_b e\) for different integer vectors \(e\in\{0,\ldots,q^{Rm}-1\}^d\), and are disjoint since \(I\subset(0,L_b)^d\). Levels differ in their native bands, and within a block the channel frequencies (4) partition their bands. No unintended interblock edge can join these sets, by the parent rule (5). All matrices on the descendant sets have the prescribed types. Consequently, dividing by \(|I|\), the norm and energy are exactly the norm and quadratic form of the finite tree-of-blocks matrix \(K_i^{(n)}\) with diagonal blocks \(A\) and edge blocks \(W\). The full \(A\)'s occur even at the root and leaves because crossing contributions to the original diagonal persist when other blocks are set to zero.

For \(\lambda<L\), all the matrices \(K_i^{(n)}-\lambda I\) are bounded below by \((L-\lambda)I\). Successive leaf elimination gives their root Schur complements
\[
 R_i^{(0)}=A_i-\lambda I,\qquad
 R_i^{(n+1)}=A_i-\lambda I-\sum_c W_{i,c}
                    \big(R_{j(i,c)}^{(n)}\big)^{-1}W_{i,c}^* .
 \tag{7}
\]
A root Schur complement has lower bound \((L-\lambda)I\), by minimizing the finite quadratic form at a fixed root vector. Since inversion reverses positive-definite order, (7) is decreasing in Loewner order starting at \(R_i^{(0)}\). Its finite-dimensional limits are positive definite, and (7) at the limit gives the first inequalities in (1) with equality. For \(\Lambda>U\) the same argument applies to \(\Lambda I-K_i^{(n)}\) (the edge matrices change sign, which has no effect on (7)). This proves (1).

For explicit linear matrix inequalities, replace the condition \(R_i+\sum_c W_{i,c}R_{j(i,c)}^{-1}W_{i,c}^*\preceq B_i\) by positivity of the block arrowhead with first diagonal \(B_i-R_i\), other diagonals \(R_{j(i,c)}\) repeated once per child, and first off-diagonal blocks \(W_{i,c}\). Take \(B_i=A_i-\lambda I\) or \(\Lambda I-A_i\) respectively. With algebraic mask values the feasible extremal parameters form semialgebraic subsets of the real line over the real algebraic numbers. Their finite endpoints are algebraic by real quantifier elimination. To decide frame existence, ask whether the lower inequalities hold for some \(\lambda>0\).

## 4. An explicit asymmetric cutoff consequence for all real cutoffs in the small-band regime

For \(d=1\), \(q=2\), and \(0<b_+,b_-\le1/4\), let \(a\) be the indicator of \((-1,-b_-)\cup(b_+,1)\). It is a frame wavelet exactly when
\[
 \min(b_+,b_-)<1/6
 \qquad\text{or}\qquad b_+=b_-=1/6.\tag{8}
\]
This particular formula does not require rational cutoffs. Multiplying the mask by a nonzero constant on each of its two sides leaves frame existence unchanged, by rescaling \(h\) on each half-line in (2).

To prove (8), each alias test in (2) has at most two frequencies, one of each sign. Orient its edge toward the larger magnitude. At frequency of sign \(s\) and native normalized magnitude \(t\in(1/2,1)\), the native contribution is a parent edge or a unit diagonal at a parentless vertex. At relative scale \(m\ge1\), there is a child exactly when \(t>2^m b_s\), with normalized magnitude \(1-2^{-m}t\) and sign reversed. Thus every vertex has at least one child, and has at least two exactly when \(t>4b_s\). In the one-child case its child's normalized magnitude is \(P(t)=1-t/2\). Under (8) one-child chains have uniformly bounded length \(M_0\), up to a null set. Indeed if one \(4b_s<2/3\), the iterates of \(P\) converge uniformly to \(2/3\), so a visit to that sign after sufficiently many consecutive one-child moves must branch. If both equal \(2/3\), \(P\) reverses the side of \(2/3\) at every step except the null equality case.

For a frequency \(x\), let \(q_0(x)\le M_0\) be the distance down its one-child chain to the first branching vertex, and put \(v(x)=1-q_0(x)/(3(M_0+1))\). Then \(v>2/3\) and \(\sum_{\text{children }y}v(y)-v(x)\ge c>0\) uniformly: on a one-child edge it is \(1/(3(M_0+1))\), while at a branching vertex it exceeds \(1/3\). Use \(r(x)=1+\epsilon v(x)\) in the edge inequality of §3 with scalar edge weight \(1\). If \(d(x)\) is the child count, then the total diagonal is \(D(x)=d(x)+1\). Since \(1/(1+\epsilon v)\le1-\epsilon v+\epsilon^2v^2\), the uniform degree bound gives
\[
 r(x)+\sum_{\text{children }y}1/r(y)
     \le D(x)-\epsilon c+\epsilon^2\sup d.
\]
Small fixed \(\epsilon>0\) proves a positive lower bound. This direct edge estimate requires no finite partition; each parent-child map is a frequency translation on its native band and sign, and the parent is unique.

If (8) fails, both \(4b_s\ge2/3\) and at least one is strictly greater. If both are strict, a small open interval about \(2/3\) gives arbitrarily long one-child chains, since \(P\) contracts toward \(2/3\). If one is equal, start on that sign with \(t<2/3\) close enough: at its later visits the iterates stay below \(2/3\), and at the other sign they are just above \(2/3\) but below its strictly greater threshold. Such a chain persists indefinitely. Start from any positive-measure frequency interval in one native band of this form. Use the first \(n\) successive frequency intervals of its one-child chain, disjoint by their native bands, and let \(h=+1\) on their positive frequencies and \(-1\) on their negative frequencies, zero elsewhere. All internal pairs in (2) cancel. Only the incoming edge or root diagonal at the first interval and the last outgoing edge contribute, so \(\mathcal E(h)\le2|I|\) and \(\|h\|_2^2=n|I|\). This excludes a frame.

**Source and prior.** The motivating exact symmetric question is [Bownik–Weber, *Affine frames, GMRA's, and the canonical dual*, Studia Math. 159 (2003), Example 2, printed pp. 473–474](https://pages.uoregon.edu/mbownik/papers/16.pdf#page=21), restated in [Bownik, *Open Problems in Wavelet Theory*, Problem 2.7](https://par.nsf.gov/servlets/purl/10095657#page=7). [Alper Ferudun, October 2026](https://doi.org/10.5281/zenodo.23452011) already proves the missing symmetric range \(1/8<b\le1/6\) using a forest and an isoperimetric argument; this note does not claim that answer as new. [Ferudun's Remark 6.1](https://eulersolve.org/papers/amr-155-0008/paper.pdf#page=7) also uses scalar leaf-pivot recursion on a conservative finite partition to certify a uniform lower bound, but not exact sharp bounds or the invariant rational block types used here. Formula (7) is the matrix forward-tree Schur/Green-function recursion, analogous to the standard one for trees of finite cone type in [Keller–Lenz–Warzel](https://arxiv.org/abs/1001.3600). Periodization (2) is classical (the one-dimensional version appears explicitly in the cited Bownik–Weber example). The distinct result here is the residue-block reduction for arbitrary rational polyhedral step masks, including nonsymmetric, non-indicator masks of any compact support width, and the exact finite sharp-bound certificates and explicit asymmetric phase. We do not claim a criterion for arbitrary expansive matrix dilations, non-step frequency masks or wavelet duals.
