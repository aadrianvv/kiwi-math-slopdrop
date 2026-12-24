# Strict periodic dispersion gaps in every fixed dimension at least nine

**Theorem.** For each fixed integer \(d\ge9\), there exists \(\varepsilon_d>0\) such that every \(n\)-point set on \(\mathbb T^d\) has periodic dispersion at least \((d+\varepsilon_d)/n\) for all sufficiently large \(n\). More precisely \(n\ge d+3\) suffices for \(d\ge10\), and \(n\ge181\) for \(d=9\). The stronger planar conclusion is that every \(n\)-label list in \(\mathbb T^2\) has a periodic rectangle of supremal area at least \((d+\varepsilon_d)/n\) with **at most \(d-2\) interior labels**. Repetitions are allowed in that list.

This improves the constant \(d\) in [Ullrich's periodic lower bound](https://doi.org/10.1016/j.matcom.2015.12.005) in the stated fixed dimensions. [Breneis–Hinrichs, 2019 preprint, §6](https://arxiv.org/pdf/1905.03856#page=10) list the periodic lower constant \(d\) and discuss exact sharpness for 2D and toroidal integration lattices in 3D. Focused follow-up searches found no prior fixed-dimensional strict gap in these high dimensions. This is not a statement about ordinary nonperiodic boxes, growth of \(\varepsilon_d\), or the exact optimal constants. The separate [dimension-three theorem](torus-dispersion-unrestricted-dimensional-three-gap.md) is independent of the high-dimensional argument. Dimensions four through eight are not covered.

All intervals are open circular intervals, taken of length below 1 in suprema, so boundary seams can exclude a prescribed point at arbitrarily little volume cost. A rectangle in the first two coordinates with at most \(d-2\) labels lifts to an empty \(d\)-box by choosing one seam for each surviving label in a different remaining coordinate. It suffices to prove the planar claim.

## 1. Normalized near-equality gaps and y-windows

Number the planar list cyclically in the first coordinate, breaking ties arbitrarily, let \(a_i\) be \(n\) times its first-coordinate gaps, and write \(y_i\in\mathbb T\) for its second coordinates. Extend both lists periodically. Denote the planar supremum with at most \(d-2\) labels by \(D_{d-2}\), and set \(B=nD_{d-2}\). An \(x\)-interval between labels \(i,i+d\) contains at most \(d-1\) labels in its interior; a nearly full \(y\)-arc can exclude one, so
\[
             a_i+\cdots+a_{i+d-1}\le B .
\]
The average of these sums is \(d\).

For a circular list of \(k\ge d-1\) second coordinates let \(M_{d-1}\) be the largest sum of \(d-1\) successive gaps in their circular order, counted with multiplicity. It is continuous including ties, by sorting with a seam away from all the positions locally. Such a merged \(y\)-arc includes at most \(d-2\) of the labels in its interior, also if some constituent gaps are zero. Hence for \(d-1\le k<n\),
\[
 \left(\sum_{j=i-1}^{i+k-1} a_j\right)
              M_{d-1}(y_i,\ldots,y_{i+k-1})\le B .              \tag{1}
\]
Use the \(x\)-interval with the preceding and succeeding boundary labels; boundary ties only decrease its interior count. A length-1 interval is handled by shrinking.

Fix \(d\). If no uniform gap exists in the claimed size range, take examples with \(B\to d\). The nonnegative deficits \(B-(a_i+\cdots+a_{i+d-1})\) have cyclic average \(B-d\). The periods of the lists may stay bounded. By averaging over starting indices, find shifted origins whose sums of deficits in longer and longer centered index windows tend to zero, taking the window size \(R\to\infty\) with \(R(B-d)\to0\); repeated positions if \(R\) exceeds the period are counted with multiplicity. All \(a_i\) are bounded by \(B\). Thus a subsequence converges on each fixed finite window to bi-infinite lists \(a_i,y_i\). In the limit all length-\(d\) sums of the nonnegative \(a_i\) equal \(d\), so the gaps are \(d\)-periodic. Inequality (1) holds with right side \(d\) for each required \(k\) (only \(d,d+2\) for \(d\ge10\); also \(180\) for \(d=9\)). The argument below rules out these limits.

## 2. Two additional labels and a three-gap obstruction

Choose any three successive phases with sum \(S\ge3\), possible since their average is 3. Let \(\alpha\ge1\) be their maximum. Align a \(y\)-window with \(d+2\) labels so its first-coordinate slab length is \(d+S\). Its limiting (1) says every sum of three successive \(y\)-gaps is at least
\[
                            \frac{S}{d+S}\ \ge\ \frac3{d+3},     \tag{2}
\]
because the complementary sums of \(d-1\) gaps have maximum at most \(d/(d+S)\). One of its three consecutive \(d\)-sublists has slab length \(d+\alpha\). For that sublist the \(d-1\) merged gaps are all gaps but one, so (1) forces each gap of the \(d\)-point sublist to be at least
\[
                              h=\frac{\alpha}{d+\alpha}
                                 \ \ge\ \frac1{d+1}.             \tag{3}
\]

Adding the other two labels only splits the containing gaps of this sublist, with a label at an endpoint allowed as a degenerate split. If both lie in one gap, all possibly short gaps (meaning \(<h\)) lie in a single triple of consecutive gaps. If the extra labels split separate gaps, all possibly short gaps are contained in the two disjoint resulting adjacent pairs. They can be extended to two disjoint triples: between the pairs along the circle there are \(d-2\) other gaps, so at least one of the intervening connectors has at least two gaps, and one can extend each pair into the corresponding end of that connector. Thus the short gaps are covered by \(t=1\) or \(t=2\) disjoint triples. Their union's sum is at most \(1-(d+2-3t)h\), since every uncovered gap is at least \(h\). Some triple therefore has sum at most
\[
                  \frac{1-(d+2-3t)h}{t}\ \le\
                              \frac{5}{2(d+1)}.                \tag{4}
\]
For \(t=1\) the bound is even \(2/(d+1)\). Since \(3/(d+3)>5/[2(d+1)]\) exactly when \(d>9\), this contradicts (2) for \(d\ge10\).

## 3. Dimension nine: equality forces a common twentieth grid

Now \(d=9\). Applying (2)–(4) to **any** phase triple with \(S\ge3\) requires equality throughout, hence \(S=3\) and \(\alpha=1\) (the outside-gap coefficient in (4) is positive). Since all phase triple sums are at most 3 and average 3, all equal 3. Then each phase is 1. Thus in every \(11\)-label \(y\)-window the sum of any three successive gaps is at least \(1/4\), and in every \(9\)-label window every gap is at least \(1/10\).

Fix an \(11\)-label window and index its labels \(0,\ldots,10\) in their incoming order. A short gap of length \(<1/10\) must connect labels not jointly in any of the three \(9\)-sublists; otherwise that short circular gap persists in the sublist. Thus its unordered pair is one of \((0,9),(0,10),(1,10)\). There is at least one short gap because eleven gaps each of length at least \(1/10\) are impossible. If there is only one, a triple covering it leaves eight gaps at least \(1/10\), so that triple sum is at most \(1/5\), a contradiction. If all three occur, their edges form the path \(9,0,10,1\), so they are three consecutive gaps in the circular ordering and the same contradiction holds. There are therefore precisely two short gaps, and their cyclic gap positions are separated by at least three steps in both directions (otherwise one triple covers them).

For **each** nonshort gap, cut the cyclic gap list at that gap, obtaining ten remaining positions in a linear order. The two marked short gaps have linear distance at least three. There are two disjoint linear triples covering them: if the marked positions are \(r<s\) with \(1\le r<s\le10\), choose triples starting at \(\max(1,r-2)\) and \(\min(s,8)\); the first ends before the second begins since \(s-r\ge3\). Their combined sum is at least \(1/2\) by the triple lower bound. The five uncovered gaps, including the chosen nonshort gap, are all at least \(1/10\), so each is exactly \(1/10\). Thus every nonshort gap is exactly \(1/10\). Each short gap has two nonshort neighbors; its triple lower bound forces it to be at least \(1/20\), and their total is \(1/10\). Both are therefore \(1/20\).

Consequently every consecutive \(11\)-list of second coordinates lies in one coset of \((1/20)\mathbb Z/\mathbb Z\). Overlap forces these cosets to agree across the entire bi-infinite sequence, since distinct cosets are disjoint. In a \(180\)-label window there is a circular gap of length at least \(1/20\), and hence a sum of \(8\) consecutive gaps at least \(1/20\). But its normalized first-coordinate slab length is \(181\), so (1) demands that product be at most 9, contrary to \(181/20>9\). The use of \(n\ge181\) ensures that this length-180 list is allowed in the prelimit (the full first side, if any, is read by shrinking). This completes the dimension-nine obstruction and the theorem.