# Complete-block extremizers near multiples in Wanless’s four-cycle problem

Let \(G\) be a simple \(k\)-regular bipartite graph on two parts of size \(n=qk+r\), with \(q\ge2\), \(0\le r<k\) and \(r\le10^{-5}k^{2/3}\), maximizing the number of \(4\)-cycles. Then:

\(G\) has \(q-1\) copies of \(K_{k,k}\) and one \(k\)-regular component on side size \(k+r\). If \(r=0\) all \(q\) components are complete. On the last block, the complement is an \(r\)-regular \(4\)-cycle maximizer on side size \(k+r\), and all choices of such a complementary maximizer give extremizers.

This is uniform in the quotient \(q\), including \(q=2\), with unbounded remainders as \(k\to\infty\). It does not settle the conjecture for all \(n,k\).

**Source and priority.** [Ian Wanless, BCC16.5 / DM318, 16th BCC (1997), printed pp.31–32](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=31) asks whether a maximizer for \(n\ge2k\) always has a complete \(K_{k,k}\) component and explicitly lists disconnectedness as a weaker conjecture. [Wanless, *Maximising the permanent and complementary permanent of (0,1)-matrices with constant line sum*, Discrete Math. 205 (1999), §3 Conjectures 1–3](https://users.monash.edu.au/~iwanless/papers/complementDM.pdf#page=10) gives the same complete-component conjecture and its Euclidean recursion, with the divisibility and fixed-\(k\) large-\(n\) antecedents; §4 discusses small fixed degrees. His [author problem list](https://users.monash.edu.au/~iwanless/) still includes the question. Searches on that named problem, complementary permanents, and maximal square counts did not find the spectral stability ranges above. The elementary complement identity used at the end is Wanless's Lemma 4 in this paper; the proof below is in singular-value form.

## 1. The spectral deficit

For a bipartite incidence matrix \(A\), put \(\mathcal T(A)=\sum_i\sigma_i(A)^4=\|AA^\top\|_F^2\). For a \(k\)-regular graph this is \(4C_4(G)+nk(2k-1)\): the diagonal codegrees are \(k\), and the sum of off-diagonal codegrees is \(nk(k-1)\), while each \(4\)-cycle is counted by one unordered row pair with \(\binom{\mathrm{codeg}}2\). A competitor with \(q-1\) complete blocks and any \(k\)-regular balanced block of side \(k+r\) has \(\mathcal T\ge q k^4\), since each of its \(q\) blocks has a singular value \(k\). Consequently, writing \(\epsilon=r/k\) and \(\lambda_i=\sigma_i(A)^2/k^2\), we have \(0\le\lambda_i\le1\), \(\sum_i\lambda_i=q+\epsilon\), and \(\sum_i\lambda_i^2\ge q\). Here \(\|A\|\le k\) follows from its row and column sums, and \(\|A\|_F^2=nk\). If \(r=0\), all \(\lambda_i\) are zero or one, so every connected component has rank one: on each connected component the row overlap matrix is irreducible, and its Perron eigenvalue \(k^2\) is simple. A rank-one nonzero binary matrix with no zero rows or columns is all ones. This proves the known divisible case.

From now on assume \(r>0\) and \(\epsilon\le10^{-6}\). The spectral loss \(\sum_i\lambda_i(1-\lambda_i)\le\epsilon\) bounds the sum of the deficits \(1-\lambda_i\) on the indices with \(\lambda_i\ge1/2\) plus the mass \(\lambda_i\) on the remaining indices by \(2\epsilon\). The number of the former indices thus differs from \(q\) by at most \(3\epsilon\), and equals \(q\). Put \(D=\sum_{i\le q}(1-\lambda_i)\le2\epsilon\); the remaining mass is \(\epsilon+D\). The squared mass bound then gives \(2D\le D^2+(\epsilon+D)^2\le6\epsilon D+\epsilon^2\), so \(D\le\epsilon^2\).

Choose paired orthonormal singular vectors \(U_i,V_i\) for \(i\le q\). To a left vertex \(x\) assign \(p_x=(\sqrt{k}\,U_i(x))_{i\le q}\) and to a right vertex \(y\) similarly assign \(p_y=(\sqrt{k}\,V_i(y))_{i\le q}\). On either side, the sum of \(p_zp_z^\top\) is \(kI_q\), and
\[
 \sum_{i\le q}\lambda_i p_{z,i}^2\le1,\qquad
 \sum_{z\ \mathrm{on\ one\ side}}\Bigl(1-\sum_{i\le q}\lambda_i p_{z,i}^2\Bigr)=r+kD.
\tag{1}
\]
The inequality is Bessel applied to the corresponding row or column of \(A\), since \(\lambda_i p_{x,i}^2=(A V_i)_x^2/k\). In particular, \(\|p_z\|\le(1-D)^{-1/2}<1.001\). Directly from the singular vector equations,
\[
 \sum_{xy\in E(G)}\|p_x-p_y\|^2=2k^2\sum_{i\le q}(1-\sqrt{\lambda_i})\le 2k^2D.
\tag{2}
\]
Call an edge short if its feature-distance is at most \(\eta=1/20\). Let \(B\) be the count of nonshort edges. Then \(B\le800 k^2D\le800r^2\).

## 2. Clustering even in the presence of the exceptional vertices

Temporarily exclude every vertex incident to more than \(k/100\) nonshort edges. The set \(W\) excluded on both sides has \(|W|\le200B/k\le0.001k\). Every other vertex is called good. By (1), a good vertex has norm at least \(0.9\): otherwise its \(\ge0.99k\) short neighbors would have norm \(<0.95\), and their contribution to the nonnegative defect sum in (1) would exceed \(0.99k(1-0.95^2)>r+kD\). The short neighbors in this argument need not themselves be good.

If two good vertices \(x,x'\) on the same side have feature-distance \(>2\eta\), their short neighbor sets are disjoint. The short neighbors of \(x\) consume at least \(0.99k(0.9-\eta)^2\) of the total \(k\) squared projection on the unit vector \(p_x/\|p_x\|\) in the other side's tight frame. Applying the remainder to the \(\ge0.99k\) short neighbors of \(x'\), each within \(\eta\) of \(p_{x'}\), gives
\[
 \left|\left\langle p_x/\|p_x\|,p_{x'}\right\rangle\right|
 \le\eta+\sqrt{[1-0.99(0.9-\eta)^2]/0.99}<0.59 .
\]
Using both norms \(\ge0.9\) and the upper bound \(1.001\) shows that the distance is \(>0.6\). Thus same-side feature-distance at most \(2\eta\) is an equivalence relation on good vertices (two such steps span distance at most \(4\eta<0.6\)). Every good vertex has short good neighbors. For two good vertices in the same class, any two of their short good neighbors have distance at most \(4\eta\) and therefore are in one class on the other side. This couples the classes bijectively between sides, by applying the same reasoning with the sides reversed.

Write \(x_i,y_i\) for the paired good class sizes, \(i=1,\dots,j\). At least \(0.99k-|W|\ge0.989k\) short good neighbors of each vertex are in its paired class. Also each class has size at most \(k/(0.9-2\eta)^2=1.5625k\) by projecting its members on the direction of a representative. All edges between different paired good classes are nonshort. Let \(A^{(0)}\) keep only the edges internal to the paired good classes, with zeros at the excluded vertices. The number of removed entries is at most \(F=B+k|W|\le201B\). Thus \(\|A-A^{(0)}\|\le\sqrt F<401r\). Each rectangular block has top singular value \(\ge0.989k\) by testing constant unit vectors on its sides; the number of its edges is \(\ge0.989k\max(x_i,y_i)\). Its difference from the all-ones rectangle has row and column sums at most \(1.5625k-0.989k=0.5735k\), so its second singular value is at most \(0.5735k\), by the rank-one approximation. As \(401r\le0.000401k\), the singular-value perturbation bound shows that the number \(\ge k/\sqrt2\) for \(A\) equals \(j\). From §1 it is \(q\).

The balanced versions of these \(q\) groups can be chosen with side sizes \(s_i\ge k\), \(\sum s_i=n\), while assigning at most \(O(B/k)\) good vertices to groups other than their original paired group. Explicitly, the deficits \(d_i^L=kx_i-E_i,d_i^R=ky_i-E_i\) of the internal edge counts \(E_i\) each sum to at most \(F\) across \(i\). Thus \(\sum |x_i-y_i|\le2F/k\). Furthermore, on the larger side of each group, at least \(0.989k\) vertices each miss at least \((k-\min(x_i,y_i))_+\) of their needed internal edges, so \(\sum_i(k-\min(x_i,y_i))_+\le3F/k\). Start with target sizes \(t_i=\max(k,x_i,y_i)\), whose sum is at most \(n+5F/k\). If necessary shrink them to a total of \(n\), never below \(k\), evicting at most \(10F/k\) good vertices from their former places on the two sides combined. If the sum is less than \(n\), enlarge arbitrarily. All unassigned vertices, including \(W\), fill the remaining slots independently on the two sides. The original edges now crossing the balanced groups number at most \(F+k(10F/k)=11F\).

The following elementary degree repair will also be used below. In an equal-sided bipartite block on \(s\ge k\) vertices per side with degrees at most \(k\), one can reach \(k\)-regularity by one augmentation per unit of left deficit, each using either one addition, or one deletion and two additions. Choose a row \(u\) of maximum positive deficit \(a\) and any positive-deficit column \(v\). If \(uv\) is absent, add it. Otherwise let \(Y_0\) be the right nonneighbors of \(u\), of size \(s-k+a\), and \(X_0\) the left nonneighbors of \(v\), nonempty. If \(X_0\times Y_0\) had no edge, any row in \(X_0\) would miss all of \(Y_0\) and also \(v\notin Y_0\), contradicting maximality of \(a\). Take an edge \(u'v'\) there, delete it, and add \(uv',u'v\). This decreases both target deficits, changes no other final degrees, and never exceeds degree \(k\) even at intermediate steps.

Delete the crossing edges of the balanced groups and perform this degree repair inside each block. A crossing edge is one unit of total left deficit; thus the new block-diagonal \(k\)-regular matrix \(A^\star\) differs in at most four entries per original crossing edge. We obtain \(\|A-A^\star\|\le\sqrt{44F}<2660r\). Each block has size \(k+r_i\) with \(r_i\ge0\), \(\sum r_i=r\). Its nonleading singular values are at most \(r_i\): bipartite complementation is the negative on the perpendicular-to-constant spaces, and the complement is \(r_i\)-regular. Hence \(\sigma_{q+1}(A)\le2661r\). Returning to the spectral deficit, the mass \(\epsilon+D\le2\epsilon\) of the tail now has each \(\lambda_i\le2661^2\epsilon^2\), and
\[
 (2-D)D\le\sum_{i>q}\lambda_i^2\le 2\cdot2661^2\epsilon^3,
 \qquad D\le1.5\cdot10^7\epsilon^3.
\tag{3}
\]
For the first inequality use \(\sum_{i\le q}\lambda_i^2\le q-2D+D^2\) and \(\sum_i\lambda_i^2\ge q\).

## 3. Exact disconnection, rather than an edit-distance approximation

In either stated range with \(r>0\), necessarily \(k\ge100\), \(\epsilon\le10^{-6}\), and \(B\le0.001k\). For the square-root range use \(B\le800 r^2\); for the \(k^{2/3}\) range use (3) to get \(B\le1.2\cdot10^{10}r^3/k\). Now all vertices are good, \(W=\varnothing\). The coupled classes above already have equal sizes: if their counts are \(x_i,y_i\), then the degree of each side forces \(k|x_i-y_i|\le B<k\). Each equal size is at least \(k-B\) because all short neighbors lie in the paired class. If some equal size \(s_i<k\), at least \(s_i(k-s_i)\ge k-B>B\) crossing edges would leave its left side, impossible. Thus these classes, without moving any vertices, are balanced with \(s_i=k+r_i\), \(\sum r_i=r\).

Let \(m\le B\) be the number of edges crossing these blocks. Every 4-cycle with a crossing edge has at least two crossing edges. For two specified crossing edges there are at most \(k\) cycles containing both: if disjoint there is at most one completion, and if they share one endpoint the remaining opposite vertex has at most \(k\) choices. Deleting all crossings therefore destroys at most \(m^2 k\le0.001m k^2\) cycles. Restore regularity inside each block by the preceding degree repair. It uses \(m+d\) additions and \(d\le m\) deletions in all. Every internal deletion costs at most \(k^2\) cycles. Each internal addition creates at least
\[
 (k-m-1)^2-\bigl[(k+r_i)r_i+m+1\bigr]\ \ge\ 0.95\,k^2
\]
cycles. Indeed, before the addition both its endpoint degrees are at least \(k-m-1\): the left total deficit in that block is at most \(m+1\), including the temporary deletion. From the product of the two neighbor sets, subtract a bound on all absent edges in the block, at most \(s_ir_i+m+1\). The numerical inequality follows from \(m\le0.001k\), \(r_i\le r\le0.01k\) and \(k\ge100\). Count changes chronologically, so any newly created cycle containing two added edges is counted at the step creating it. The net gain is at least \(0.95(m+d)k^2-d k^2-0.001m k^2>0\) if \(m>0\), contrary to maximality. Thus \(m=0\). A \(k\)-regular block of side \(k+r_i<2k\) is connected, since each component of a nonempty regular bipartite graph has at least \(k\) vertices on each side. This proves the larger-range disconnection theorem.

## 4. Concentrating the remainder throughout the stated range

By the disconnection theorem, write the component sizes as \(k+r_i\) with \(\sum r_i=r\); let \(C_i\) be the \(r_i\)-regular complement of the \(i\)-th component. Write \(\mathcal T(M)=\sum \sigma_j(M)^4\), equivalently the number of (ordered-side) closed walks of length four in its bipartite graph. For the \(i\)-th original block, \(\mathcal T=k^4+\mathcal T(C_i)-r_i^4\le k^4+k r_i^3\). The inequality is \(\mathcal T(C_i)\le r_i^2\|C_i\|_F^2\). Each \(C_i\) individually maximizes \(\mathcal T\) of its degree and size, since otherwise its complementary original block could be replaced to improve the whole graph.

A competitor lumping all of the remainder \(r>0\) into one block gives \(\mathcal T\ge qk^4+kr^3-r^4\): write \(k=dr+h\), \(0\le h<r\), and take that block's complement to be \(d\) copies of \(J_r\) and any \(r\)-regular block of size \(r+h\), whose total fourth power is at least \((d+1)r^4\). With \(b=\max_i r_i\), if more than one remainder is positive we must therefore have
\[
 k\bigl(r^3-\textstyle\sum_i r_i^3\bigr)\le r^4,\qquad
 k(r-b)r^2\le r^4,\qquad r-b\le r^2/k.
\tag{1}
\]
Here \(\sum_i r_i^3\le b^2r\) was used. Choose a block of degree \(b\) and another of degree \(a>0\) with \(a\le r-b\le r^2/k\).

We first record a near-complete square in a complement block. Let \(C\) be a \(d\)-regular extremizer on side \(k+d\), \(d>0\). At least \(\lfloor(k+d)/d\rfloor\) singular values \(d\) are attainable by a competitor of complete blocks and one residual regular block, so its \(\mathcal T(C)\ge(k+d)d^3-d^4\). In a row \(x\) of \(C\), let \(c_y\) be its codegree with row \(y\), including itself. We have \(\sum_y c_y=d^2\), and the sum over rows of \(\sum_y c_y(d-c_y)\) is \((k+d)d^3-\mathcal T(C)\le d^4\). Choose \(x\) with row loss at most \(d^4/(k+d)\). Using the \(d\) columns adjacent to \(x\) and the \(d\) rows of greatest codegree with \(x\) gives a \(d\)-square missing at most
\[
 m_d\le \frac{2d^3}{k+d}.
\tag{2}
\]
Indeed, for \(c_y\le d/2\) the loss bounds \(d c_y/2\), and for \(c_y\ge d/2\) it bounds \(d(d-c_y)/2\). If at least \(d\) codegrees are \(\ge d/2\), the top \(d\) have total deficit at most twice the row loss divided by \(d\). If fewer, the mass of the excluded codegrees is at most the same bound. This excluded mass equals the missing count because the sum of all codegrees is \(d^2\).

Apply (2) to the two chosen complement matrices \(C_A,C_B\). The \(a\)-square is all ones, since \(m_a\le2a^3/k\le2r^6/k^4\le2\cdot10^{-30}<1\). By regularity it has no edges to its \(k\)-by-\(k\) remainder. The \(b\)-square has \(m\le2b^3/k\le2\cdot10^{-15} k\) missing entries. Use these two squares as the respective private sets of \(a\) and \(b\) rows and columns, and identify their two remaining \(k\)-sets of rows and columns. We may permute the shared rows of \(C_A\) so the two shared \(k\)-squares have disjoint supports. To prove this, minimize the number of overlaps over row permutations. A row with a conflict could swap its \(C_A\)-entries with some other row: at most \(ab\) possible swap rows are forbidden by intersections of their \(C_A\) neighbors with its \(C_B\) neighbors, and at most \(ab\) by intersections of their \(C_B\) neighbors with its \(C_A\) neighbors. This uses the degree bounds \(a,b\) on both sides. Since \(2ab\le2r^3/k<k\), some swap clears all overlaps in both rows, a contradiction.

On side \(k+a+b\), form \(C\) by taking the union of the two identified supports and adding all edges from the private \(a\) rows to the private \(b\) columns and from the private \(b\) rows to the private \(a\) columns. Every shared row or column now has degree \(a+b\) because its two supports are disjoint, and every private row or column gained the other private side's size. Thus \(C\) is simple and \((a+b)\)-regular. We claim the strict inequality
\[
 \mathcal T(C)-(a+b)^4>
 [\mathcal T(C_A)-a^4]+[\mathcal T(C_B)-b^4].
\tag{3}
\]
The original closed walks of the two factors embed disjointly (their edge supports are disjoint). Count two disjoint groups of additional ordered closed walks. On the union of the private sets, if both private squares were complete, the extra count would be \((a+b)^4-a^4-b^4\). With the \(m\) missing entries in the private \(b\)-square, each possible missing edge can kill at most \(4[(a+b)^2-b^2]\) of these extra walks: specify one of its four positions in the ordered two-row/two-column walk, and at least one of the remaining row or column positions must be private to \(A\). This is a union bound and is valid even if a walk repeats vertices or edges. Thus their number is at least \((a+b)^4-a^4-b^4-12abm\), since \(a\le b\).

For extra walks wholly on the shared sets, count just those with a repeated row or repeated column and using both supports. The \(C_A\) shared block is \(a\)-regular. For a shared row of \(C_B\)-degree \(e_x\), the repeated-row mixed count is \(2ae_x\), choosing one column from each support in either order. The analogous repeated-column count is disjoint, since a walk with both repeated uses only one edge. Their sum is \(4a(kb-m)\): the shared \(C_B\) square has \(kb-m\) edges, obtained by subtracting its private \(b^2-m\) edges and the two \(m\) crossing sets from its total \(b(k+b)\). The added walks counted on the private sets do not meet this shared family. As \(b\ge1\) and \(m\ll k\),
\[
 4a(kb-m)-12abm\ \ge\ 4ab(k-4m)>0.
\]
This proves (3).

Replace the original two components by one complete \(K_{k,k}\) and one block that is the bipartite complement of \(C\) on sides of size \(k+a+b\). The order and degree constraints are unchanged, and (3), through the exact complement identity for \(\mathcal T\), strictly increases the total count. Contradiction. Thus only one remainder is positive, proving the theorem and the final exact complementary optimization claim.