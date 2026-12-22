# Sharp sparse-density thresholds for Sós's locally small sumsets problem

17 December 2026. Research draft, independently proof-checked.

Vera Sós asks what structure follows if an increasing infinite set of integers \(A=\{a_1<a_2<\dots\}\) has \(|A_n+A_n|<Cn\) at every prefix \(A_n=\{a_1,\dots,a_n\}\): Croot–Lev, *Open problems in additive combinatorics*, [§4.1](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=14). We obtain the sharp density part of that question and a uniform prefix structure below the upper threshold; this is not a classification for arbitrary constants C.

**Theorems.** Write \(L(A)=\limsup_{n\to\infty}|A_n+A_n|/n\), and use natural lower and upper density in the nonnegative integers (translation does not matter).

1. Among infinite sets with **natural density zero**, the minimum \(L(A)\) is **4**. The boundary is attained by sets with \(\#(A\cap[0,x])\le h(x)\) for every sufficiently large x, for any nondecreasing unbounded positive function h. These examples also satisfy \(\liminf_n|A_n+A_n|/n=3\).
2. Among infinite sets with **lower density zero**, the minimum \(L(A)\) is **3**, attained by examples whose upper density is one.
3. If \(L(A)<4\), then for all large n, \(A_n\) can be covered by a bounded number of arithmetic progressions, of length \(O(n)\), with a common step for that prefix chosen from a fixed finite set of positive integers. In particular each such prefix fits in a bounded number of actual intervals of diameter \(O(n)\). Constants may depend on the doubling bound and on an initial finite segment of A.

If desired the hypotheses of the old problem hold for all prefixes of either construction with some absolute C (increase C to cover finitely many early indices). The sharp constants claimed here concern \(L(A)\).

## 1. Uniform finite cover below doubling 4

We use the standard Freiman structural theorem for integer sets together with 2-properization of GAPs. If \(|X+X|\le4|X|\), there is a proper generalized arithmetic progression of bounded rank and at most \(B_0|X|\) elements containing X, by [Green–Ruzsa, Thm. 1.1](https://arxiv.org/pdf/math/0505198), or the classical integer Freiman theorem. Its coefficient box can be put inside its translate of the symmetric box with integer radii available from the same side lengths, increasing the coefficient count by at most a bounded-rank constant. By [Tao–Vu, Cor. 1.11](https://arxiv.org/pdf/math/0701005#page=5) with \(t=2\), the symmetric progression is contained in a 2-proper symmetric GAP of no larger rank and size at most a bounded-rank constant times that coefficient count; retranslate. Thus X has a box model \(\widetilde X\subset\prod_{i=1}^d[0,L_i-1]_{\mathbb Z}\), \(L_1\ge L_2\ge\cdots\ge L_d\), with \(\prod L_i\le B|X|\) for absolute B and d bounded absolutely. Crucially, the affine coordinate map is injective not just on the box but also on its sum box, by 2-properness of the symmetric GAP before rewriting its coordinate intervals. In particular \(|X+X|=|\widetilde X+\widetilde X|\). Singleton-coordinate axes can be discarded.

For \(d\ge2\) compress \(\widetilde X\) first along axis 1, then along axis 2: on each parallel coordinate line replace its occupied positions by an initial interval of the same cardinality. Such a compression does not increase the sumset size, since the compressed part of any output line is a union of initial intervals of lengths \(|B_u|+|B_v|-1\) over nonempty original line-fibers whose labels add to that output label. Hence its length is their maximum, no larger than the original output-line cardinality by \(|B_u+B_v|\ge |B_u|+|B_v|-1\) for nonempty finite integer sets. After the second compression, the first compression remains: with all other axes fixed, first-compressed row lengths \(l_y\) give counts \(\#\{y:l_y>x\}\) decreasing in x for the second-compression columns. Write X' for the result; it is downward closed in each of the first two coordinates and has \(|X'|=|X|\).

Every point \(x\in X'\) with \(x+e_1+e_2\in X'\) contributes the four elements \(2x+\eta_1e_1+\eta_2e_2\) to \(X'+X'\), with \(\eta_i\in\{0,1\}\). All are distinct across pairs (x,\(\eta\)), by taking parity in the first two coordinates and then dividing by two in all coordinates. In one two-dimensional slice, the points not having \(x+e_1\) in the slice are at most \(L_2\) (one per row). The remaining points which fail the diagonal condition inject under \(x\mapsto x+e_1\) into vertically topmost points, at most \(L_1\). Therefore
\[
 |X+X|\ \ge\ 4|X|-4(L_1+L_2)\prod_{i=3}^d L_i
 \ \ge\ 4|X|-8B|X|/L_2. \tag{1}
\]
When \(|X+X|\le(4-\epsilon)|X|\), we get \(L_2\le8B/\epsilon\). Hence fixing all coordinates except the longest produces at most \(M=M(\epsilon)\) actual arithmetic progressions in the original model, with common nonzero step (take absolute value and reverse if negative) and length \(L_1\le B|X|\). A rank-one GAP directly provides one such progression; bounded tiny cases can be covered by singletons.

Apply this to \(A_n\) eventually for any fixed \(\epsilon>0\) with \(L(A)<4-\epsilon\). There is a bound on the common step \(g_n\) independent of n: otherwise \(g_n>\operatorname{diam}(A_{M+1})\) for some \(n\ge M+1\), and all \(M+1\) fixed points are distinct modulo \(g_n\), contradicting the at most M progression cover. Thus \(|g_n|\le D\) for a fixed D, and the numeric diameters of the covering intervals are at most \(C_1 n\) with \(C_1=BD\), which proves theorem 3.

## 2. The lower bounds

Translate so \(a_1=0\). The positive gcd of \(a_2,\ldots,a_n\) eventually stabilizes to an integer g: each gcd divides the preceding positive gcd. Freiman's \(3k-4\) theorem in its sumset-lower-bound form gives
\[
 |A_n+A_n|\ \ge\ \min(3n-3,\ n+a_n/g)
\]
for all sufficiently large n (apply it to the normalized gcd-one set). See e.g. [Tao–Vu, *Additive Combinatorics*, Theorem 12.1](https://math.bme.hu/~gabor/oktatas/SztoM/TaoVu.AddComb.pdf#page=491) in the usual integer-interval normalization. For lower density zero, \(a_n/n\) is unbounded, so along a subsequence this gives \(L(A)\ge3\). For actual density zero it gives \(|A_n+A_n|\ge3n-3\) for all large n.

Suppose for contradiction that A has actual density zero and \(L(A)<4\). By §1 each large prefix has an at-most-M interval cover with diameter at most \(C_1 n\) per interval. These covers force arbitrarily large ratios \(a_{j+1}/a_j\) at arbitrarily late indices. Indeed if some \(R\ge2\) bounded these ratios after a fixed index \(j_0\), take a large n with \(a_n>(2R)^M(C_1+1)n\), possible since \(a_n/n\to\infty\). For each \(i=0,\dots,M\), take the first point at least \(t_i=(2R)^i(C_1+1)n\), which exists in \(A_n\). Its index is beyond \(j_0+1\) for large n, so it is at most \(R t_i\), by the ratio bound and the preceding point being less than \(t_i\). Consecutive selected points are separated by at least \(t_{i+1}-R t_i=R t_i>C_1 n\). Thus they require at least \(M+1\) covering intervals, a contradiction. The same ladder only needs that \(a_n/n\) be unbounded.

There are therefore arbitrarily late m with \(a_{m+1}>2a_m\). On each such prefix, \(a_{m+1}+A_m\) and \(\{2a_{m+1}\}\) are disjoint from each other and disjoint from \(A_m+A_m\), since \(a_1=0\). By actual density zero the lower bound at these pre-jump prefixes is \(3m-3\), hence \(|A_{m+1}+A_{m+1}|\ge(3m-3)+m+1=4m-2\). This forces \(L(A)\ge4\), a contradiction. Actual density zero is essential here: on just lower-density-zero sets the pre-jump indices need not have \(a_m/m\to\infty\).

## 3. Extremizers at both thresholds

Let \(J_j=[M_j,M_j+L_j-1]_{\mathbb Z}\) be successive disjoint positive integer intervals and set \(A=\bigcup_j J_j\), \(N_j=\sum_{i\le j}L_i\), \(D_j=M_j+L_j-1\). For the first construction, at step j first choose \(L_j\) so large that \(L_j\ge j(D_{j-1}+1)\). Then choose \(M_j>D_{j-1}\) so large that \(N_j\le h(M_j)\) and \(N_j\le\sqrt{M_j}\). This gives both prescribed sparsity and actual density zero: whenever \(M_j\le x<M_{j+1}\) the count is at most \(N_j\). For any prefix consisting of all intervals before j and the first k points of \(J_j\), where \(1\le k\le L_j\), write it as \(B\cup J_{j-1}\cup I\), with \(B\subset[0,D_{j-2}]\) and \(I\) consecutive of length k. The six pairwise sum types, including self-sums, are each contained in intervals; their length bounds are, respectively,
\[
 2D_{j-2}+1,\quad D_{j-2}+L_{j-1},\quad 2L_{j-1}-1,\quad
 D_{j-2}+k,\quad L_{j-1}+k-1,\quad2k-1.
\]
The sum is at most \(4(L_{j-1}+k)+4D_{j-2}\). Since \(n\ge L_{j-1}+k\) and \(D_{j-2}=o(L_{j-1})\), this proves \(L(A)\le4\) with uniform control over all partial blocks. At complete prefixes \(N_j\), the simpler decomposition into \(J_j\) and \(A_{N_{j-1}}\subset[0,D_{j-1}]\) gives a sumset count at most \(3L_j+3D_{j-1}= (3+o(1))N_j\). The universal \(3n-3\) lower bound at large n now yields \(\liminf_n |A_n+A_n|/n=3\) as well as sharp \(L(A)=4\).

For the second construction, choose \(M_j\) first so large that \(M_j>D_{j-1}+1\) and \(N_{j-1}/(M_j-1)\to0\); then choose \(L_j\) vastly larger than \(M_j\), so \(M_j/L_j\to0\). At \(M_j-1\) the density tends to zero, and at \(D_j\) it tends to one. We have \(D_{j-1}/N_{j-1}\to1\). For every intermediate prefix with \(k\) points of \(J_j\), write it as \(B\cup I\) with \(B\subset[0,D_{j-1}]\) and I consecutive of length k. The three counts are \(|2B|\le2D_{j-1}+1\), \(|B+I|\le D_{j-1}+k\), \(|2I|\le 2k-1\). Hence \(|2A_n|\le3(D_{j-1}+k)=(3+o(1))n\) uniformly in k. The general lower-density argument gives equality at \(L(A)=3\).

## 4. Priority and framing

Croot–Lev §4.1 formulates the full prefix-structure question. Our theorem 3 uses standard finite Freiman structure and properization, plus an elementary two-coordinate compression. The \(\ge3\) assertion when lower density is zero follows directly from classical \(3k-4\); the sharp prefix construction, the actual-density-zero threshold 4 and the separation of the two density regimes are the advances here. Exact-phrase and related searches located no published solution with these sharp thresholds, and the connected Kiwi/Cinna default-branch searches returned no matching results. No claim is made to classify all infinite sets with locally small sumsets or to resolve a finite Freiman conjecture.
