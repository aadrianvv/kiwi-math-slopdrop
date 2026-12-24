# Nonuniform line lengths in Stanley's pure-O conjecture: guarded stripe criterion and collinear deletions

Research companion to [the all-Steiner result](stanley-pure-o-dual-steiner-line-matroids.md); the arbitrary-corank-three conjecture is not asserted. All coefficient fields are allowed. A line is a rank-two flat in a simple rank-three matroid. As in that note, its dual independence \(h\)-vector in degree \(r-k\), with \(r=n-3\) and \(n\) the ground-set size, is the full ternary count less
\[
             \sum_{\text{lines }A}\binom{|A|-1-k}{2}_{+}.                  \tag{1}
\]
Here \(\binom{x}{2}_{+}=x(x-1)/2\) for integers \(x\ge2\) and zero otherwise. To prove purity it suffices to realize (1) as the \(k\)th erosion count of a deleted set of degree-\(r\) monomials, with erosion by all steps \((x,y)\ge0\), \(x+y\le k\) in the two displayed exponents. The other exponent accounts for unused degree.

**Consequences.** (a) Suppose all lines have size \(q\) or \(q+1\), where \(q\ge2\), \(n=sq+1\), and the total line count \(B\) is at most \(s^2\). Then the dual independence \(h\)-vector is pure O. Equivalently, writing \(B_q\) for the number of \(q\)-point lines, the count restriction is \(B_q\le s(s-1)/2\).

(b) Start from any nontrivial Steiner \(2-(sq+1,q+1,1)\) design. Delete \(d\) points on one line in its rank-three matroid, with \(1\le d\le\lfloor(q+2)/2\rfloor\), or with **any** \(1\le d\le q+1\) if \(s\ge2q+3\). The dual of the resulting rank-three matroid has a pure O-sequence as its independence \(h\)-vector. In particular this covers deletion of any one point or any two points in all parameters.

We give a common sufficient allocation criterion in the proof. Neither conclusion treats arbitrary collections of line sizes or arbitrary point deletions. The prior works and the exact Stanley 1977 source are distinguished in the all-Steiner note; the extra nonuniform regimes here arise by clipping and correcting the stripe construction. The \(q=2\) neighboring-length case is already paving for the dual, so it is included only for uniformity of the proof.

## 1. Mixed full stripes with one exceptional line

Take \(n=sq+1-d\), \(0\le d\le q+1\), and \(s\ge3\). Allow one distinguished line of size \(q+1-d\) (omit it if this size is zero or one). Suppose the remaining lines have sizes \(q\) and \(q+1\); let \(B'\) count these remaining lines and \(B_q\) the size-\(q\) lines among them. Set
\[
 I=B'-(s-1),\qquad U=\lfloor I/2\rfloor,\qquad
 \rho=I-2U\in\{0,1\}.
\]
The following allocation suffices. For each regular stripe \(j=0,\dots,s-2\), let \(m_j=s-1-j\). Choose \(u_j\in[0,m_j]\cap\mathbb Z\) with sum \(U\).
* If \(d\ge2\), assign each stripe with \(u_j=m_j\) a **distinct** stripe with \((m_i-u_i)q\ge2d-2\).
* If \(\rho=1\), choose one further, previously unassigned stripe with \((m_i-u_i)q\ge d+(q-3)/2\).

To prove the criterion, use the stripe \(jq\le b\le jq+q-2\) in the top degree's exponent triangle \(a,b\ge0,\ a+b\le r\). Use local height \(y=b-jq\) and diagonal \(a+y\le R_j=(m_j+1)q-2-d\). Delete the first \(u_j\) nominal rectangles with width and height \(q-1\), whose left edges have \(a=0,q,\ldots,(u_j-1)q\), followed by the diagonal tail \(a\ge u_jq\). Clip everything by the ambient triangle. The last stripe \(j=s-1\) has just the entire available tail and contributes \(\binom{q-k-d}{2}_{+}\), as needed for the distinguished line. The one-row and one-column gaps prevent mixed erosions: any proposed triangle (all positive coordinate increments with total at most \(k\)) crossing a gap already hits that gap by a pure increment in its direction. For \(k\ge q-1\) all erosion counts vanish.

Put \(L=q-1-k\) and \(C=\binom{q-k}{2}\) for \(0\le k\le q-2\). If \(u_j<m_j\), every nominal rectangle fits, and the erosions of the \(u_j\) rectangles contribute \(u_j L^2\). In the tail a base of height \(y\in[0,L-1]\) has \((m_j-u_j)q-d+L-y\) available horizontal positions; these lengths are nonnegative even for \(d=q+1\). Hence the regular stripe contributes
\[
          (2u_j+1)C + L\,[q m_j-d-(q+1)u_j].                             \tag{2}
\]
For \(u_j=m_j\) the same formal contribution must be corrected. Only the last rectangle can be cut. In its \(L\times L\) erosion square, the diagonally clipped corner subtracts \(\binom{d-1-k}{2}_{+}\), by reflection into a triangle of side \(d-3-k\); if this side is nonnegative it is at most \(L-1\) since \(d\le q+1\). The short tail contributes \(\binom{q-k-d}{2}_{+}\), in place of its formal \(C-dL\). Thus the extra count over (2) is
\[
 \binom d2-\binom{d-L}{2}_{+}-\binom{d-1-k}{2}_{+}.
\tag{3}
\]
For \(d=0,1\) this is zero. For \(d\ge2\) it counts the sites of
\[
     0\le v\le k,\qquad 0\le y\le L-1,\qquad v+y\le d-2.                 \tag{4}
\]
Indeed the unrestricted triangle has \(\binom d2\) sites, then remove the tails \(y\ge L\) and \(v\ge k+1\). Their intersection is empty since \(L+k+1=q>d-2\).

## 2. The assigned slits and total counts

In an unsaturated stripe with \((m_j-u_j)q\ge d+c\) and \(c\ge0\), restore the top sites \(a=R_j-c,\ 0\le y\le\min(c,q-2)\) in its deleted tail. This removes exactly the eroded bases counted by \(0\le v\le k,\ 0\le y\le L-1,\ v+y\le c\). Indeed the base must satisfy \(a\in[R_j-c-k,R_j-c]\) and its triangle hits the slit if and only if the pure horizontal increment to the slit does so; the slit contains all the smaller heights as well. Put \(v=a-(R_j-c-k)\). The ambient bound becomes \(v+y\le c\), and the base lies in the tail since \(R_j-c-k\ge u_jq\). No other component can be affected, by the gaps. Therefore an assigned slit with \(c=d-2\) cancels (3) exactly. Distinct assigned stripes prevent double correction.

Pair counting in the design gives
\[
 q(q+1)B'-2qB_q+(q+1-d)(q-d)=n(n-1).
\]
Using \(n=sq+1-d\), this says
\[
 (q+1)I=q s(s-1)-2d(s-1)+2B_q.
\]
In particular if \(\rho=1\), \(q\) must be odd. Now sum (2), after the saturated corrections. The coefficient of \(C\) is \(B'-\rho\) and that of \(L\) is \(-B_q+\rho(q+1)/2\). The required regular-line count is \(B'C-B_qL\), since a size-\(q\) line contributes \(C-L\). For \(\rho=1\) the excess is \(L(k+1)/2\); use the further assigned stripe with \(c=(q-3)/2\). Central reflection in the rectangle \([0,k]\times[0,L-1]\) exchanges sums at most \(c\) with sums greater than \(c\), since its maximum sum is \(q-2=2c+1\). This last half-slit removes exactly the excess. The last stripe gives the exceptional contribution, proving (1) and the criterion.

For consequence (a), use \(s\) stripes exactly as above with \(d=0\), including the last stripe as an ordinary tail and without designating any exceptional line. Every available length size is \(q\) or \(q+1\), so \((q+1)B-2B_q=s(sq+1)\). Choose \(\sum u_j=\lfloor(B-s)/2\rfloor\) within the capacities \(\sum m_j=s(s-1)/2\). The upper bound follows from \(B\le s^2\); the lower bound \(B\ge s\) follows since each point sees \(sq\) other points with at most \(q\) per line through it. The excess and the parity are exactly as in §2. There are no saturated corrections for \(d=0\), and in the odd case there is some stripe with positive unused capacity since \(B-s\le s(s-1)\) and the latter is even. This provides the half-slit. Solving the pair-count identity for \(B\) gives the stated equivalent bound on \(B_q\).

## 3. Allocations for arbitrary choices of collinear deletions in the indicated ranges

Write \(H=s(s-1)/(q+1)\) for the original Steiner parameters and \(B=(sq+1)s/(q+1)\) for its line count. The line from which the points are deleted is the exceptional line, and every other line loses at most one point. The remaining matroid still has rank three: at least \(q(s-1)>q+1\) points lie outside the exceptional line, while all original lines have size \(q+1\). In the criterion \(B'=B-1\), \(I=B-s=qH\), and the total unused capacity to allocate among the \(s-1\) regular stripes is
\[
               K=\sum_{j=0}^{s-2}(m_j-u_j)=\lceil H/2\rceil .
\]
Indeed \(H\) is an integer as in the uniform note; if \(q\) is even then \(H\) is even. A point outside any original line has \(q+1\) distinct lines joining it to points on that line; consequently \(s\ge q+1\) and \(H\ge s-1\).

If \(d\le\lfloor(q+2)/2\rfloor\), both types of required slit can use a stripe with unused capacity at least one: \(2d-2\le q\), and \(d+(q-3)/2\le q\) in the odd case. Choose exactly \(\min(K,s-1)\) stripes with unused capacity at least one; if \(K>s-1\), give each one unit then distribute the rest within their remaining capacities. There are at least as many unsaturated as saturated stripes, and at least one more when \(\rho=1\), since \(K\ge(s-1)/2\) and in that case \(K=(H+1)/2\). This supplies all assigned stripes.

If \(s\ge2q+3\), then \(K\ge s\). Give every regular stripe one unit of unused capacity and give the stripe with \(m_j=2\) a second; distribute any remaining unused capacity arbitrarily within the individual bounds. This leaves no saturated stripe. The designated extra-slack stripe can take a half-slit for any \(d\le q+1\), since \(d+(q-3)/2\le2q\). This gives the full collinear-deletion range in these large designs. Neither argument uses the particular positions of the deleted points along the line.