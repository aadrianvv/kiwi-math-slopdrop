# Local extension conflicts improve the maximum-coincidence upper constant

Research manuscript. In the iid two-order model of [Aldous–Brightwell (2001)](https://www.stat.berkeley.edu/~aldous/Research/OP/substructures_posets.pdf#page=5), let \(Z_n\) be the maximum simultaneous antichain and \(X_n\) the maximum coincidence. Let \(r\in(0,1)\) be the positive solution of \(-\log(1-r)=3r\), and let
\[
                   c_*=\exp(r)\,r^{-2/3}=2.668162\ldots.
\]
This is the optimized collision-first-moment upper constant in the 2001 notes, conditional there on the now computed factorial collision scale. There is an absolute \(c_{\rm up}<c_*\) with \(\limsup n^{-1/3}\mathbb E Z_n\le c_{\rm up}\). The same bound holds for \(X_n\) by [the quantitative equivalence](EQUIVALENCE.md). More precisely the upper tail for \(Z_n\) at the demonstrated smaller constant is exponentially small in \(n^{1/3}\). The improvement is strict, not numerically optimized, and does not assert existence of either limiting constant.

The core point is that at the optimizing fraction \(r\), the number of labels needed to extend a subwitness to a full witness is asymptotically equal to the mean number of individually insertable labels. A positive density of unavoidable **local** conflicts among the latter yields an exponential extension penalty. Large gaps are treated by their total axis lengths, not their total areas: a single gap with two atypically large sides would otherwise invalidate exponential concentration of raw area.

## 1. Extension, regular spacings, and clipping

Flip one coordinate in each pair, so a simultaneous antichain is a chain in both coordinate pairs. Fix integers \(m<k\) with \(m\asymp n^{1/3}\), and a predetermined \(m\)-label subset \(S\). Conditional on it being a chain in both pairs, the four sorted coordinate arrays of \(S\) are independent uniform order statistics. This follows by the independence of each coordinate's sorted values from the labelling permutation defining the chain event. In one projection \((x,y)\), adjoin both artificial endpoints \((0,0),(1,1)\), and let \(D_j\) be the open rectangle between consecutive points of \(S\) and these endpoints. There are \(m+1\) rectangles with widths \(\Delta x_j,\Delta y_j\). Apart from boundaries of zero conditional probability, a label can be added to \(S\) in this pair if and only if its point lies in some \(D_j\). This holds separately on the other projection.

Use the independent exponential representations \(\Delta x_j=E_j/\sum E_i\), \(\Delta y_j=F_j/\sum F_i\), with independent unit-mean exponentials for all coordinates and both projections. Call a gap regular if both its exponential spacings lie in \([1,2]\). For any fixed \(s\in(0,1/2)\), except on a conditional event of probability \(C_s e^{-c_s m}\), each of the four denominators lies in \([(1-s)m,(1+s)m]\) and each projection has at least \(a_0 m\) regular gaps. For example use any \(a_0\in(0,(e^{-1}-e^{-2})^2/2)\); these assertions follow from gamma and binomial Chernoff bounds. Each regular gap has area at least \(1/(4 m^2)\) and both widths at most \(4/m\) on this event. The exponential representation is used only for probability estimates; all the rectangle geometry below is in the actual normalized coordinates.

For a fixed \(H\ge4\), call a gap small if both its normalized widths are at most \(H/m\); write \(W_i\) for the union area of small rectangles in projection \(i=1,2\). For any fixed \(\epsilon>0\) and \(\eta>0\), take \(s\) small and then \(H\) sufficiently large. With probability at least \(1-Ce^{-c m}\), under this same conditional law,
\[
      \frac{a_0}{4m}\le W_i\le\frac{1+\epsilon}{m},
        \qquad
      \sum_{{\rm nonsmall}\ j}\Delta x_j\le\eta,\quad
      \sum_{{\rm nonsmall}\ j}\Delta y_j\le\eta
             \quad(i=1,2). \tag{1}
\]
For the lower bound all regular gaps are small. For the upper bound, on the denominator event,
\[
 W_i\le \frac{1}{(1-s)^2m^2}
       \sum_j E_j F_j\,1_{\{\max(E_j,F_j)\le(1+s)H\}} .
\]
The summands are iid bounded with mean at most one, so Hoeffding gives (1) for this upper bound when \(s\) is small in terms of \(\epsilon\), despite the \(m+1\) instead of \(m\) summands. For nonsmall gaps, the denominator event implies \(\max(E_j,F_j)>H/2\). The sum of their first-coordinate lengths is at most \((2/m)\sum_j E_j1_{\{\max(E_j,F_j)>H/2\}}\), and similarly for the other coordinate. For fixed \(t_0\in(0,1)\), the exponential moment of \(E_j1_{\{\max(E_j,F_j)>H/2\}}\) at \(t_0\) tends to one as \(H\to\infty\) by domination by \(e^{t_0E_j}\). This gives the two exponential Chernoff bounds for large fixed \(H\). All constants in this step may depend on fixed \(\eta,\epsilon,H\).

## 2. A uniform exponential penalty for extensions

Fix constants \(0<b_-<b_+<\infty\) and restrict to \(b_-\le n/m^3\le b_+\). All constants through this section can be chosen uniformly in this range. Condition now on the configuration of \(S\) satisfying the denominator, regular gap and area bounds from §1; the \(n-m\) outside labels remain independent uniform points. A **small candidate** is an outside label whose projection lies in a small rectangle in both pairs. Their total count is binomial with mean \((n-m)W_1W_2\le (1+\epsilon)^2n/m^2\).

In every regular gap in projection 1, take two disjoint subrectangles, an upper-left quadrant shrunk to the outer thirds on both axes and its lower-right counterpart. They have area exactly one ninth of that gap. Two points in opposite subrectangles are incomparable in the first projection and cannot both be used in an extension. Combine each subrectangle with all the small rectangles in projection 2. The resulting four-dimensional sets, over both subrectangles and all regular gaps, are disjoint, and each has volume at least \(c_0/m^3\), where \(c_0>0\) is independent of \(H,\epsilon,\eta\). Both points, if present, are small candidates.

To count occupied pairs of these subrectangles, temporarily Poissonize the outside cloud with intensity \(n-m\) on \([0,1]^4\). The two members of each pair and the distinct pairs have independent counts. Each subrectangle pair is jointly nonempty with probability at least
\[
                         h_0=(1-e^{-b_-c_0/2})^2>0
\]
for all large \(n\). There are at least \(a_0m\) such pairs. Thus for some \(d>0\) depending only on \(a_0,b_-,c_0\), except on an event \(C e^{-c m}\), at least \(d m\) distinct first-projection gaps have such a conflict. Condition back on the Poisson cloud having exactly \(n-m\) labels; its probability is of order \(n^{-1/2}\), so the failure probability remains exponentially small in \(m\). A usable extension must lose at least one small candidate in every such gap, with no point counted twice.

Choose \(\epsilon>0\) so small that \(((1+\epsilon)^2-1)b_+\le d/8\). A binomial Chernoff bound conditional on \(S\) then puts the total small-candidate count at most \(n/m^2+(d/4)m\) except with exponential probability. This bound and the conflict bound do not need to be independent.

To control nonsmall gaps, for each projection form the product of the union of its nonsmall \(x\)-intervals and the union of its nonsmall \(y\)-intervals, times the full square in the other projection. It has volume at most \(\eta^2\) by (1), and it contains all addable labels in nonsmall gaps in that projection. For any \(j\) prescribed outside labels, the probability that all are in that region and form a simultaneous chain is at most \((\eta^2)^j/(j!)^2\); condition on membership and compress the increasing coordinate ranks. By the first moment,
\[
    \Pr\{\text{this region contains a simultaneous chain of size }j\mid S\}
          \le\frac{\binom{n-m}j\,\eta^{2j}}{(j!)^2}
          \le\left(\frac{e^3 n\eta^2}{j^3}\right)^j .
\]
Take \(j=\lceil d m/8\rceil\) and fix \(\eta>0\) sufficiently small to make the last base below \(1/2\), uniformly in \(n/m^3\le b_+\). Then both nonsmall categories together contribute at most \((d/4)m+2\) labels to any simultaneous chain extension, outside another event of exponentially small probability. Here \(d\) was chosen independently of the clipping threshold, and \(H\) can finally be chosen large for this \(\eta\) as in §1.

Combining the three counts and the \(S\)-configuration exception in §1 shows that, conditional on \(S\) being a simultaneous chain, with probability \(1-C e^{-\kappa m}\) every possible extension uses at most
\[
        \frac{n}{m^2}+\frac d4m-dm+\frac d4m+2
                     =\frac{n}{m^2}-\frac d2 m+2 \tag{2}
\]
outside labels. In particular if \(k-m\ge n/m^2-(d/4)m\), the conditional probability of extension to size \(k\) is at most \(C e^{-\kappa m}\), with \(\kappa>0\) fixed throughout that range for large \(m\).

## 3. Beat the optimized subwitness upper bound

Fix \(r\) as above and put \(k=\lceil c n^{1/3}\rceil\), \(m=\lfloor r k\rfloor\), for \(c\) in a fixed small neighbourhood of \(c_*\). Then \(n/m^3\) lies in a fixed compact positive interval; choose \(b_-,b_+\) once for this neighbourhood. At \(c=c_*\), \(k-m-n/m^2=o(m)\), because
\[
          (1-r)c_*^3 r^2=(1-r)e^{3r}=1.
\]
By continuity the hypothesis \(k-m\ge n/m^2-(d/4)m\) therefore holds for all \(c\) sufficiently close to \(c_*\), including from below. A fixed \(m\)-set is a simultaneous chain with probability \(1/(m!)^2\). If there is a \(k\)-witness, each of its \(\binom{k}{m}\) subwitnesses is extendable to size \(k\). By (2) and first moment counting,
\[
              \Pr(Z_n\ge k)
               \le C e^{-\kappa m}
                      \frac{\binom nm}{(m!)^2\binom{k}{m}} . \tag{3}
\]
Stirling gives the logarithm of the last ratio divided by \(k\) as
\[
             -3r\log c-2r\log r+(1-r)\log(1-r)+3r+o(1).
\]
At \(c=c_*\) this tends to zero (use \(\log(1-r)=-3r\)). Choose \(c_{\rm up}<c_*\) sufficiently close that both the extension hypothesis holds and the displayed limiting expression is below \(\kappa r/2\). Then (3) decays \(\exp(-\Omega(n^{1/3}))\). Since \(Z_n\le n\), this proves the asserted strict upper bound in expectation. Equation (1) of EQUIVALENCE.md transfers the limsup bound to \(X_n\).

No mean-field relaxation is used: the two-point conflict removes a label from an actual simultaneous chain. The argument does not determine the size of the deficit beyond some positive constant, and does not establish the normalized limit.
