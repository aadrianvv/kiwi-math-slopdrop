# Arbitrary bounded consecutive differences in ternary pure \(O\)-sequences

Research manuscript, 19 December 2026 UTC. Independently checked; no external peer review.

Write \(\Delta h_j=h_j-h_{j-1}\), with \(h\) extended by zero off its support. A peak is a maximal constant run preceded by a strict increase and followed by a strict decrease; a one-term run is a strict peak.

**Theorem.** A ternary pure \(O\)-sequence of socle type \(t\) has at most \(16t-7\) peaks, and \(\|\Delta^3h\|_{\ell^1}\le8(2t-1)\). Conversely, let \(B,m\ge1\) and \(d_0,\ldots,d_{m-1}\in[-B,B]\cap\mathbb Z\). Put \(q=2B\) and \(c=2q+B-1\). For every socle degree
\[
 e\ge4m(2q+2)+c
\]
there is a pure order ideal in three variables whose \(\Delta h\) contains the specified word in consecutive degrees and whose socle type is at most \(qm+150q^2\). Every exact type \(t\) with \(qm+150q^2\le t\le\lfloor e^2/100\rfloor\) is possible as well.

Consequently, the least type and the least socle degree required for at least \(M\) strict peaks are both of order \(M\), attainable simultaneously. Uniformly for sufficiently large \(e,t\) with \(t\le e^2/100\), the maximum number of strict peaks at exact \((e,t)\) is \(\Theta(\min(e,t))\). For fixed amplitude \(B\), the worst-case type of a prescribed length-\(m\) difference word has sharp order in \(m\); indeed the alternating word at amplitudes \(\pm B\) forces \(t\ge B(m-2)/4+1/2\) by the displayed variation bound. This is purely a statement about counting monomial divisors and holds over every field.

[Boij–Migliore–Miró-Roig–Nagel–Zanello, Theorem 3.9 and Remark 3.13](https://arxiv.org/pdf/1003.3825#page=21) established arbitrarily many peaks, using a binary Hilbert-function extrusion and one detached monomial; the large type is noted explicitly in the remark. [Migliore–Nagel–Zanello, Theorem 2.15](https://academicweb.nd.edu/~jmiglior/MNZ5POSexp.pdf) similarly notes the large degree and type. Our contribution is the two-sided linear order, arbitrary **consecutive** bounded differences (including exact zeroes), the two-parameter range, and the sparse extrusion certificate, not qualitative existence of arbitrarily many peaks. In the upper bound we give a short discrete sweep; linear geometric complexity of three-dimensional unions of orthants is itself known, see [Chan, SoCG 2023, §1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol258-socg2023/LIPIcs.SoCG.2023.24/LIPIcs.SoCG.2023.24.pdf#page=3). The smallest type permitting two peaks is not determined here.

## 1. A dimension-three upper bound

Regard the order ideal as the union of \(t\) integer boxes with a common lower corner at zero. Insert its maximal exponent vectors \((a_i,b_i,c_i)\) in nonincreasing order of \(c_i\). Track the two-dimensional downset of their first two coordinates. A footprint not contained in the old downset inserts a new maximal corner \((a_i,b_i)\) in its skyline and deletes \(r_i\) old corners it dominates. In the old skyline, increasing first coordinates have strictly decreasing second coordinates. Thus the deleted corners are consecutive. The newly added part of the footprint is a disjoint union of at most \(r_i+1\) integer rectangles: over \(0\le x\le a_i\), the columns with old height \(<b_i\) form a suffix, and on it each old constant-height interval ending strictly before \(a_i\) belongs to a deleted corner; there is at most one final interval. Use height \(-1\) where the old downset has no column. Footprints contained in the old downset contribute no rectangles. The total number of deleted corners is at most \(t-1\).

Each projected point first appears at the largest possible third-coordinate cap \(c_i\), including arbitrary tie order. Taking the associated rectangles times \([0,c_i]\) therefore partitions the whole order ideal into at most \(2t-1\) disjoint integer boxes. A shifted box with side cardinalities \(u,v,w\) contributes \(z^a(1-z^u)(1-z^v)(1-z^w)/(1-z)^3\) to \(H(z)=\sum_j h_j z^j\), with \(a\) the rank of its lower corner. Hence \((1-z)^3H(z)=\sum_\ell b_\ell z^\ell\) has coefficient \(\ell^1\) norm and support size at most \(8(2t-1)\). The coefficient identity gives the variation bound. Also
\[
 \Delta h_j=\sum_\ell b_\ell (j-\ell+1)_+.
\]
On real \(j\) this linear spline has at most \(8(2t-1)+1\) affine intervals (assign each knot to its right interval). For each peak choose its first positive incoming difference. Two such choices are separated by a strictly negative difference, so cannot lie in the same affine interval. This bounds even plateau peaks by \(16t-7\). The elementary degree bound \(O(e)\) follows from the required negative difference between consecutive peaks. For the alternating word, its interior second differences have absolute value \(4B\), giving the asserted necessary type.

## 2. Prescribing the binary column counts

Let \(K=\lfloor(e-c)/(2q+2)\rfloor\ge4m\), set \(j_0=e-K+1\) and \(J=e-K+m\). At the desired degrees \(j_0+i\) put
\[
       b_i=q(K+1-i)+d_i,\qquad 0\le i<m.
\]
These are positive and nonincreasing because \(d_{i+1}-d_i\le q\). Set \(W=b_0,\ W_0=b_{m-1}\); then \(W-W_0\le qm\), \(W\le qK+3q/2\) and \(W_0\ge3qK/4\). We construct a binary downset \(\mathcal B\) on columns \(a=0,\ldots,W-1\). Put \(g=\lfloor K/4\rfloor+1\).

Partition its first \(W_0\) columns into consecutive blocks of width at most \(g\). On a block starting at \(l\), use the constant height \(\beta_a=J-l\). These columns all contribute one point to every requested binary rank, since \(a\le j_0\) and \(a+\beta_a\ge J\). For the remaining \(W-W_0\) columns give the terminal binary ranks \(D_a\) as follows: use \(b_i-b_{i+1}\) copies of \(j_0+i\) for \(0\le i<m-1\), in nonincreasing order, and take \(\beta_a=D_a-a\). Thus each of these columns contributes until its terminal rank. The heights are nonnegative and nonincreasing both within each group and across their seam; indeed \(j_0>W-1\), and the terminal ranks in the drop group are \(<J\). The downset
\[
          \mathcal B=\{(a,y):0\le a<W,\ 0\le y\le\beta_a\}
\]
has binary rank count exactly \(b_i\) at degree \(j_0+i\). Every point has \(a+y\le e\): the first group has \(a+\beta_a\le J+g-1\le e\), while the other has \(a+\beta_a\le J-1\).

## 3. Thin extrusion and detached deficits

Partition the remaining \(W-W_0\) columns too into consecutive blocks of width \(\le g\). In any block \([l,r]\), let \(y_*=\beta_r\). Divide \(0,\ldots,y_*\) into consecutive intervals each with at most \(g\) integers. For each of their right endpoints \(v\), retain the binary point \((r,v)\). On a block from the drop group, also retain each top \((a,\beta_a)\) with \(\beta_a>y_*\). There are no such extra tops in a constant-height block. Every \((a,y)\in\mathcal B\) has a retained coordinatewise dominating pair \((a',y')\) with
\[
                     (a'-a)+(y'-y)\le K/2.
\]
Below the minimum height use the interval endpoint: each coordinate increases by at most \(g-1\). Above it use the top in the same column, since \(\beta_a-\beta_r=(D_a-D_r)+(r-a)\le m-2+g-1\le K/2\) in a nonempty drop group.

Lift each retained pair to the ternary exponent \((a',y',e-a'-y')\). A monomial \((a,y,z)\) with rank at most \(J\) and \((a,y)\in\mathcal B\) is a divisor of a retained lift, since \(e-(a+y+z)\ge e-J=K-m\ge3K/4\). Conversely, every divisor projects into \(\mathcal B\). Thus through rank \(J\) the lifted family has exactly the rank counts of \(\mathcal B\) times the unrestricted third coordinate. Its first difference at \(j_0+i\) is the binary rank count \(b_i\).

Add the \(q\) further exponent vectors
\[
 \left(X,\ K+s(K+1),\ K+(q-1-s)(K+1)\right),\quad 0\le s<q,\qquad
 X=e-(q+1)K-q+1.
\]
They have sum \(e\). At every rank from \(j_0-1=e-K\) through \(J\), the deficit \(k=e-j\) is at most \(K\). All coordinates of the new caps are at least \(K\). The first coordinate of each divisor is at least \(X-K\ge q(K+1)+B\ge W\), whereas the old extrusion has first coordinate at most \(W-1\). The successive second-coordinate caps differ by \(K+1\), so their divisor slices are also mutually disjoint. Each contributes the full deficit count \(\binom{k+2}2\), with first difference \(-(k+2)\). The total first difference at \(j_0+i\) is therefore \(b_i-q(K+1-i)=d_i\).

## 4. Type, exact padding, and order

There are at most \(W/g+2\le7q\) blocks in the two groups. Since \(e\le(2q+2)K+4q+B\), one has \(e+1\le(4q+2)K\); consequently each block needs at most \(\lceil(e+1)/g\rceil\le20q\) mesh points. There are at most \(W-W_0\le qm\) extra tops and \(q\) detached caps, giving the stated \(qm+150q^2\). All caps have the same degree, so distinct ones are exactly the maximal monomials. Each variable occurs in the detached caps.

One can add any other degree-\(e\) lift of a pair of \(\mathcal B\) without changing ranks at most \(J\). The first \(W_0\ge3qK/4\) columns have heights at least \(J-W_0+1\ge qK/2\), using \(J\ge(2q+1)K\), \(W_0\le qK+3q/2\), and \(K\ge4\). Thus at least \(3q^2K^2/8\ge 3e^2/200\) pairs are eligible, because \(e\le5qK\). Keep the detached caps and add distinct remaining lifts to attain every asserted exact type. Choosing \(B=1\) and the word \((1,-1)^M\) gives \(M\) strict peaks. It applies for every \(e\ge48M+4\), with at most \(4M+600\) caps, and with exact types in the stated padding range. Together with §1 this proves the sharp orders. For the lower construction alone, adjoining pure powers of the same degree in any fixed number of additional variables preserves these interior differences and increases the type by just the number of new variables; the linear upper in §1 is specifically ternary.

As a direct integer check, the recipe for \(B=2,m=6,e=249\) and word \((-1,0,1,0,1,-1)\) gives 423 caps and ranks \(225,\ldots,231\) equal to \((18823,18822,18822,18823,18823,18824,18823)\). This can be reproduced without formal power series by reverse coordinatewise maxima of the third-coordinate cap and counting the resulting integer rank intervals. The proof does not depend on this check.
