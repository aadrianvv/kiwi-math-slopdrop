# Walker's centered selection problem: packing density and the sharp line constant

## 1. Exact formulations

Let \(K=-K\) be an open bounded convex body with nonempty interior in \(\mathbb R^d\). Given a compact set \(E\) and an arbitrary positive assignment \(r_x\) to \(x\in E\), one must select a pairwise disjoint subcollection of the **original** sets \(x+r_xK\), and compare its total volume to \(|E|\), the volume of their prescribed **centers**. Write \(c(K)\) for the supremum of universal fractions. This is P. L. Walker's Problem 7.53 in Hayman–Lingham, *Research Problems in Function Theory* (2019), pp. 203–204 ([DOI](https://doi.org/10.1007/978-3-030-25165-9)); their appendix places it in the Campbell–Clunie–Hayman 1980 problem collection. Part (a) is the line, with \(1/2\) known and \(2/3\) an upper bound; Part (b) gives the general norm problem, with \(2^{-d}\) as a baseline lower bound, and singles out cubes and Euclidean balls for their dimensional asymptotics. It is distinct from the Radó–Rado covering problem, which measures the **union** of the assigned translates/homothets, not their center set.

**Results.** Let \(\Delta(K)\) be the supremum of densities of periodic disjoint translative packings of \(K\) (equivalently the usual translative packing density). For an absolute \(C\) and all \(d\),
\[
                   \frac{\Delta(K)}{C d\log(d+1)}
                       \le c(K)\le \Delta(K).
\tag{1}
\]
In particular \(-\log c(K)=-\log\Delta(K)+O(\log(d+1))\) uniformly in the norm. For Euclidean balls this identifies the exponential-scale question with that of ordinary sphere-packing density, not a determination of that unknown density. For cubes it gives the sharp exponential rate \(c(Q_d)^{1/d}\longrightarrow1\). In fact known maximal-function lower bounds imply \(c(Q_d)\lesssim d^{-1/4}\), so the constant tends to zero despite the subexponential behavior.

In dimension one the sharp supremal fraction is exactly
\[
             c((-1,1))=\frac{12}{11+\sqrt{61}}.
\tag{2}
\]
Every smaller constant is realized by a finite subcollection, while no larger constant works even allowing a countable subcollection. This claim concerns the sharp supremal constant, not universal attainment of the endpoint by an actual selection. The exact polynomial order of \(c(Q_d)\) is also not claimed.

## 2. Reduction to packing density in every norm

Let \(\|\cdot\|_K\) be the norm with open unit ball \(K\). To prove the upper bound in (1), take \(E=[-T,T]^d\) and assign all radii 1. Any disjoint selection is finite, because its members have fixed positive volume and lie in a bounded region. Periodically replicate such a packing with period \(2T+2D+1\) in every coordinate, where \(K\subset[-D,D]^d\) for fixed \(D\). Copies in different periods are disjoint. Its selected volume is thus at most \(\Delta(K)(2T+2D+1)^d\), giving \(c(K)\le\Delta(K)\) as \(T\to\infty\). The same periodization of finite pieces with bounded boundary loss identifies the supremum of periodic densities with the usual packing density, though that identification is not needed for the inequality.

For the lower bound, first make a finite measurable reduction without assuming any measurability of \(x\mapsto r_x\). Put \(q=1+1/d\). By compactness choose a finite subcover of \(E\) by the neighborhoods \(x_i+(r_{x_i}/d)K\). Assign each \(y\in E\) to the first neighborhood containing it and give it the virtual ball \(y+\rho_y K\) with \(\rho_y=q r_{x_i}\). This assignment is measurable and takes only finitely many values. The virtual ball contains \(x_i+r_{x_i}K\) by the norm triangle inequality. Disjoint virtual selections therefore give disjoint distinct originals, with precisely \(q^{-d}\) times the virtual selected volume.

For the virtual family put points with \(q^{j-1}<\rho_y\le q^j\) in center class \(E_j\). Let
\[
                 m=1+\lceil\log(d)/\log(q)\rceil
\]
(\(m=1\) for \(d=1\)). Retain a residue class of indices modulo \(m\) containing at least \(|E|/m\) of the center measure. Process the finitely many retained indices in decreasing order. By separation of the indices, a virtual radius at a later step is at most \(1/d\) of any virtual radius previously selected. At a step \(j\) discard centers lying in the \(q\)-dilates about their own centers of previously selected virtual balls. If \(F_j\) is the remaining center set, then any virtual ball centered in \(F_j\) is disjoint from all those earlier balls: center distance is at least the larger radius times \(1+1/d\), hence at least the sum of radii. Boundary equality is harmless for open balls. If \(S\) denotes the final virtual selected volume, the total measure of discarded centers over all steps is at most \(q^d S\); all center classes are disjoint, and the discarded centers lie in the union of the \(q\)-dilates from the final selection.

Now fix any periodic packing of translates of \(K\) of density \(\delta>0\). Scale it to \(q^jK\) and translate its whole center pattern by a uniform point of a fundamental cell. The expected number of its centers in \(F_j\) is
\[
                           \frac{\delta\,|F_j|}{|q^jK|}.
\]
This follows by integrating each lattice coset of packing centers over a fundamental cell. The count is bounded and integer-valued on shifts, so a shift with at least the stated number exists. Select the virtual ball at each such center within \(F_j\). It is contained in the matching member of this congruent packing and has volume at least \(q^{-d}|q^jK|\). Thus step \(j\) selects volume at least \(\delta q^{-d}|F_j|\), with no conflict between the steps. Combining the charge and selection estimates yields
\[
               \frac{|E|}{m}\le \sum_j |F_j|+q^d S
                                \le q^d(1+\delta^{-1})S .
\]
Returning to the originals gives a selected volume of at least
\[
                        \frac{\delta}{m q^{2d}(1+\delta)}\,|E|.
\tag{3}
\]
Take the supremum as \(\delta\uparrow\Delta(K)\) and use \(q^d\le e\), \(\Delta(K)\le1\), and \(m=O(d\log(d+1))\). This proves (1) uniformly.

**Relation to existing scale selection.** The residue-class separation by \(q^j\) and dilating the earlier sets to account for the later conflicts are directly analogous to G. M. Dall'Ara, [arXiv:2510.06817](https://arxiv.org/abs/2510.06817), in the Radó–Rado problem, and the sketch of Theorem 5.2 in Dall'Ara–Dumitrescu's [survey](https://arxiv.org/abs/2604.17509). Their denominator is union volume. Here the measured set is the center set, so averaging a shift of a single-scale packing of density \(\Delta(K)\) gives the much larger one-scale benchmark (for cubes it is 1 rather than \(2^{-d}\)). The periodization upper bound for this center model then yields (1).

## 3. The maximal-function upper bound and the exact reverse on the line

Let \(C_{\mathrm{HL}}(K)\) be the sharp weak-\((1,1)\) constant for the centered maximal operator over \(x+rK\) on Lebesgue \(L^1\). In every dimension,
\[
                              c(K)\le 1/C_{\mathrm{HL}}(K).
\tag{4}
\]
Indeed fix \(c>1/C_{\mathrm{HL}}(K)\), choose a nonnegative integrable \(f\) with \(|\{M_K f>1\}|>\|f\|_1/c\), and take a compact subset \(E\) of that superlevel still of measure \(>\|f\|_1/c\). At each center choose a witnessing ball with integral of \(f\) larger than its volume. Every disjoint selection has total volume at most \(\|f\|_1<c|E|\). By Iakovlev–Strömberg, [*The maximal function associated to cubes in high dimensions*, Math. Res. Lett. 20 (2013), 907–918, theorem p. 908](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1806603729623216130-1806603729623216130-88dbe922fef07a892fbe2fa55c340767.pdf#page=2), \(C_{\mathrm{HL}}(Q_d)\ge c_0 d^{1/4}\), proving the cube upper bound quoted above.

On the line the **reverse** of (4) as a supremal packing constant is exact. Write \(I_x=(a_x,b_x)=(x-r_x,x+r_x)\) for the given intervals and let \(P(t)\) be the supremum of the total lengths of finite disjoint subcollections all of whose right endpoints are \(\le t\). Let \(S=P(+\infty)\), the total disjoint supremum. If \(S=\infty\) the lower bound is automatic. Otherwise all intervals have lengths \(\le S\) and centers are bounded, so the nondecreasing \(P\) is zero far to the left and equal to \(S\) far to the right. For every assigned interval,
\[
                         P(b_x)\ge P(a_x)+b_x-a_x,
\tag{5}
\]
because we can append it to every disjoint selection ending at or before \(a_x\). This uses the open intervals exactly as in the source, so abutting intervals are disjoint. Let \(\mu\) be the positive Stieltjes measure of the right-continuous version \(P(t+)\). It has mass \(S\); by (5),
\[
                         \mu([a_x,b_x])
                           =P(b_x+)-P(a_x-)\ge b_x-a_x .
\tag{6}
\]
The use of **closed** intervals in the measure inequality absorbs all endpoint jumps of \(P\); it does not change the maximal operator, since a closed interval can be placed in an arbitrarily slightly longer open interval with the same center. By (6), \(E\subseteq\{M\mu\ge1\}\).

Melas, [*The best constant for the centered Hardy–Littlewood maximal inequality*, Ann. Math. 157 (2003), 647–688](https://annals.math.princeton.edu/2003/157-2/p08), gives the sharp constant \(C_*=(11+\sqrt{61})/12\) on \(L^1\) and the same bound for arbitrary finite positive Borel measures (Theorem 2, p. 650). Apply the latter at levels \(\lambda\uparrow1\) to conclude \(|E|\le C_*\mu(\mathbb R)=C_* S\). Thus every \(c<1/C_*\) is realized by a finite disjoint original selection (zero-measure \(E\) is immediate). The reverse follows from (4) and sharpness on functions, giving (2). This argument does not invoke any attainment of the packing supremum or any general nonexistence of maximal-function extremizers; Melas's Theorem 3 treats finite positive combinations of Dirac masses only.

Melas's related [2006 covering problem](https://archive.ymsc.tsinghua.edu.cn/pacm_download/116/7817-11512_2006_Article_BF02390819.pdf) concerns placed intersections from two labeled interval families, not original centered interval selection. The exact line result here is the ordered-packing/Stieltjes duality (5)–(6), with the numerical constant coming from his Annals theorem.
