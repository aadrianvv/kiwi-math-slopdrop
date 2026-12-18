# Two-square odd area: exact rational–irrational dichotomy and no universal convergence rate

For a bounded measurable set \(T\), write
\[
 o_m(T)=\inf_{t_1,\ldots,t_m}\left|\bigtriangleup_{j=1}^m(T+t_j)\right|,\qquad
 o(T)=\inf_{m\ \mathrm{odd}}o_m(T)
\]
for odd \(m\); translates may repeat. Here the multiple symmetric difference keeps points of odd multiplicity. Put \(I=[0,1)\), \(U_L=I\cup(I+L)\) for \(L>1\), and \(S_L=U_L\times I\), the two axis-aligned unit squares with gap \(L-1\).

**Theorem.** For every \(L>1\) and odd \(m\), \(o_m(S_L)=o_m(U_L)\). If \(L=a/q\) is rational in lowest terms, \(o(U_L)=2/q\). If \(L\) is irrational, \(o(U_L)=0\). On the irrational side there is a quantitative bound via circular orbit gaps below, giving \(o_m=O_L(m^{-1/2})\) along a subsequence for every irrational \(L\), and for all odd \(m\) when \(L\) has bounded partial quotients. But for every positive rate \(r_m\to0\) on odd integers, some irrational \(L\in(1,3/2)\) has \(o_m(S_L)/r_m\) unbounded along an odd subsequence.

[Oren–Pak–Pinchasi, *On the Odd Area of Planar Sets*, DCG 55 (2016), 715–724](https://www.math.ucla.edu/~pak/papers/odd_area.pdf) already prove the rational value in Corollary 2 and zero for a specific rapidly approximable positive irrational gap in Theorem 4. Their §3, second bullet, asks how fast \(o_m\) decays when \(o=0\). We prove zero for **all** irrational gaps and show no general rate even in that family. This does not decide positive odd area for the disk, or whether a convex example of zero odd area exists. [Steinerberger (2026)](https://arxiv.org/abs/2606.08337) disproves the separate stronger disk bound \(o(D)=\pi\). [Pinchasi–Rabinovich (2017)](https://doi.org/10.1007/978-3-319-44479-6_28) prove positivity for rational polygons; that is compatible with this rational–irrational distinction. Searches for an all-irrational result or a rate theorem did not locate a matching primary source. This is not a certification of priority.

## 1. The lifted orbit construction

Fix an integer \(Q\ge1\) for which the \(Q\) points
\(\{\{iL\}:0\le i<Q\}\) on the unit circle are distinct. Denote their clockwise successor permutation of the index set by \(\sigma\), and the lengths of these positive successor gaps by \(\delta_i\), with the single-point case having gap one. Let
\[
 G_Q=\bigcup_{i=0}^{Q-1}[\,iL,\ iL+\delta_i\,).
\]
The intervals project to a partition of the circle and are disjoint in the line. Match each right endpoint \(iL+\delta_i\) to the left endpoint \(\sigma(i)L\) with the same circle residue. Their signed difference \(d_i=iL+\delta_i-\sigma(i)L\) is an integer. The interval between those real endpoints can be subdivided into \(|d_i|\) unit intervals. The symmetric difference of all the resulting unit intervals has the same mod-two jumps as \(G_Q\): all integer-spaced interior endpoints of a subdivision cancel, and the matches permute precisely the left endpoints. Both functions vanish far enough to the left, so they agree almost everywhere. The number \(M_Q\) of these intervals satisfies
\[
 M_Q=\sum_i|d_i|\le LQ(Q-1)+1,\qquad M_Q\equiv\sum_i d_i=1\pmod2.
\]
The bound uses \(\sum_i\delta_i=1\); the two sums of \(iL\) agree because \(\sigma\) is a permutation. The constructed translates can be taken distinct: different endpoint matches have different residues, and within one match starts are distinct unit steps.

If \(G=\bigtriangleup_j(I+t_j)\), then
\[
 G\triangle(G+L)=\bigtriangleup_j(U_L+t_j). \tag{1}
\]
It remains to make the left side small for the constructed \(G_Q\). Write \(D_Q(L)=\max_i\delta_i\). If the shifted point set is the same as the original one, each common physical starting position \(iL\), \(1\le i<Q\), has the same interval length before and after the shift by \(L\); only the first and last intervals contribute to (1). In particular, if \(L=a/q\) rational in lowest terms, take \(Q=q\); every gap is \(1/q\), giving \(o(U_L)\le2/q\), also for \(q=1\).

For irrational \(L\), the shifted point set replaces \(0\) by \(\{QL\}\) and keeps its other \(Q-1\) residues. Regard each gap-length vector as a function on the union of the two point sets, zero at an absent point. When \(Q\ge2\), deleting \(0\) changes the vector in \(\ell^1\) by twice its outgoing gap length: that coordinate disappears and its length is added to its predecessor. Adding \(\{QL\}\) similarly changes the vector by twice the newly added point's outgoing gap, since that length is subtracted from a predecessor. Each length is at most \(D_Q(L)\), since the final set is just a rotation of the original. As \(L>1\), intervals anchored at two distinct positions \(iL\) cannot overlap, and intervals anchored at a common position have symmetric-difference length equal to the absolute gap-length change there. Thus the norm of the vector difference is precisely \(|G_Q\triangle(G_Q+L)|\). Consequently
\[
 o_m(U_L)\le4D_Q(L)\quad
 \text{whenever \(m\) is odd and }m\ge LQ(Q-1)+1. \tag{2}
\]
For \(Q=1\) the bound holds directly; one pads from any smaller odd count by duplicate pairs. Even if distinct translates are required, perturb the added pairs by arbitrarily small distances and take the infimum.

The largest gap tends to zero by density of an irrational rotation. More quantitatively, for a continued-fraction convergent \(a_j/q_j\) of \(L\), each of the \(q_j\) residues \(\{iL\}\) is within circle distance \(1/q_j\) of the corresponding residue \(\{ia_j/q_j\}\). The latter form the exact uniform grid. Every circle point is therefore within distance \(3/(2q_j)\) of the orbit set, so \(D_{q_j}(L)\le3/q_j\). Taking \(m_j\) the least odd integer at least \(Lq_j(q_j-1)+1\) gives the stated subsequence estimate. With bounded partial quotients the consecutive \(q_j\) ratios are bounded; choose the largest usable \(q_j\) in (2) to obtain the estimate for every large odd \(m\).

## 2. Lower bounds, including arbitrarily slow decay

For arbitrary \(m\) odd, \(G=\bigtriangleup_{j=1}^m(I+t_j)\) has periodization mod one constantly one in \(\mathbb F_2\), because each unit interval has exactly one representative on every integer fiber, up to endpoints. In particular, \(|G|\ge1\). For a circle residue \(x\bmod L\), look at the finite string \(({\bf1}_G(x+jL))_{j\in\mathbb Z}\). Whenever it is nonempty there are at least two flips, which contribute through (1). Each unit interval meets this fiber at most once, since \(L>1\). Writing \(\pi_L\) for projection onto a circle of length \(L\), we get
\[
 |G\triangle(G+L)|\ge2\,|\pi_L(G)|\ge 2|G|/m\ge2/m. \tag{3}
\]
For \(L=a/q\) in lowest terms, \(\pi_{1/q}(G)\) covers the circle of length \(1/q\) almost everywhere by the mod-one property. The image of \(\pi_L(G)\) under the covering reduction mod \(1/q\) is that same set. This reduction cannot increase measure (split into \(a\) consecutive intervals of length \(1/q\)). Hence \(|\pi_L(G)|\ge1/q\), giving the reverse bound \(o(U_L)\ge2/q\).

For \(L,L'>1\), \(|U_L\triangle U_{L'}|\le2|L-L'|\). Combining the rational lower bound with the triangle inequality for symmetric difference yields, for each rational \(a/q>1\) in lowest terms,
\[
 o_m(U_L)\ge 2/q-2m\,|L-a/q|. \tag{4}
\]
To exhibit arbitrarily slow decay for \(r_m>0\) tending to zero, start an infinite continued fraction \(L=[1; a_1,a_2,\ldots]\) with \(a_1\ge2\). Inductively, once the current convergent \(p_j/q_j>1\) is set, choose an odd \(m_j>m_{j-1}\) so large that \(r_{m_j}\le1/(j q_j)\). Then choose the next partial quotient so that \(q_{j+1}\ge 2 m_j\). Every final irrational with this prefix has \(|L-p_j/q_j|<1/(q_j q_{j+1})\). Hence (4) gives \(o_{m_j}(U_L)\ge1/q_j\), while (2) already guarantees \(o(U_L)=0\). Thus \(o_{m_j}(U_L)/r_{m_j}\ge j\). One may start with any finite continued fraction cylinder inside \((1,\infty)\).

## 3. Exact transfer to the plane

For arbitrary planar translates \((t_i,s_i)\), periodize the symmetric-difference indicator of the \(S_L+(t_i,s_i)\) in the second coordinate mod one, in \(\mathbb F_2\). For almost every vertical residue each factor \(I+s_i\) has exactly one point in its integer fiber; the periodized function is the indicator of \(\bigtriangleup_i(U_L+t_i)\) and is independent of the vertical residue. The mod-two fiber sum never exceeds the ordinary nonnegative sum. Integrating both sides over horizontal coordinate and vertical residue thus gives the lower bound \(o_m(S_L)\ge o_m(U_L)\). Using all \(s_i=0\) gives equality. Repeating the argument also gives exact transfer to \(U_L\times [0,1)^{d-1}\) in every dimension. \(\square\)
