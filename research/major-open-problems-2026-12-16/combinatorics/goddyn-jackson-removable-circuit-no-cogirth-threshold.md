# No cogirth threshold forces a removable circuit in a binary matroid

Research draft, 18 December 2026. For every sufficiently large integer \(r\), there is a simple binary matroid \(M\) on \(8r\) elements, of rank \(7r\) and cogirth at least \(\lfloor r/10\rfloor+1\), with **no removable circuit**. In fact \(M\) is \((\lfloor r/10\rfloor+1)\)-connected, has girth at least \(2r\), and deleting any circuit leaves a free matroid on at least \(2r\) elements. There are also explicit binary BCH-type constructions with unbounded cogirth, including a 63-element example with cogirth at least five.

This answers in the negative the threshold question of [Goddyn–Jackson, *Removable Circuits in Binary Matroids*, 1999](https://doi.org/10.1017/S0963548399003934) (Introduction and Problem 1 in their [author preprint](https://www.academia.edu/178743815/Removable_Circuits_in_Binary_Matroids)). It is restated as [Oxley 2001, Questions 5.10–5.11](https://www.math.lsu.edu/~oxley/jobcc.pdf#page=18) and as the cogirth-five case in [Oxley, *Matroid Theory*, 2nd ed., Problem 15.4.7, printed p. 593](https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf#page=606). Here a circuit is removable if its deletion leaves a connected matroid, without a rank-preservation requirement.

## 1. A sufficient obstruction

Let \(N\) be a spanning vector matroid in \(\mathbb F_2^r\). Suppose its columns are not covered by the union of two ambient hyperplanes, and every matroid hyperplane contains at least two columns. Then **every cocircuit of \(N\) is spanning**. Indeed, if a cocircuit \(C^*\) failed to span, it would lie in some ambient hyperplane \(H_1\), while its complement is a rank-\((r-1)\) flat of \(N\), contained in some ambient hyperplane \(H_2\). That is an excluded cover. Thus in \(M=N^*\), for any circuit \(C\), the deletion \(M\backslash C=(N/C)^*\) is free, since \(C\) spans \(N\) and \(N/C\) has rank zero. The number of remaining elements is \(|E(N)\setminus C|\ge2\), so this free matroid is disconnected.

In coding language the row-space code of the original generator matrix is intersecting: for each pair of nonzero linear forms there is a column where both evaluate to one. The matroidic obstruction is equivalently that any two circuits of \(M\) intersect, so deleting one eliminates all circuits. The random construction must impose this **simultaneously** with high dual minimum distance, not just take any intersecting code.

## 2. Random construction with linear girth, cogirth, and connectivity

Take \(8r\) independent uniform columns of \(\mathbb F_2^r\). The following hold simultaneously with probability tending to one, with exponentially small failure.

* Every two distinct ambient hyperplanes miss at least one common column. The two defining nonzero linear forms are independent over \(\mathbb F_2\); one column lies in their common outside quadrant with probability \(1/4\). Hence the failure probability is at most \(2^{2r}(3/4)^{8r}\), which tends exponentially to zero. In particular the columns span; otherwise a single ambient hyperplane, together with any different one, would cover them.
* Every ambient hyperplane contains between \(2r\) and \(6r\) columns. For each hyperplane the count has law \(\operatorname{Bin}(8r,1/2)\); Hoeffding gives failure at most \(2e^{-r}\), and there are fewer than \(2^r\) hyperplanes. 
* Every subset of at most \(s=\lfloor r/10\rfloor\) columns is independent. A dependence over \(\mathbb F_2\) would give a nonempty subset with vector sum zero; the probability of zero for any particular subset is \(2^{-r}\). Thus failure is at most \(2^{-r}\sum_{j=1}^{s}\binom{8r}{j}\le (s+1)2^{-r}(80e)^{r/10}\), exponentially small. In particular the columns have no repetitions or zero for large \(r\).

The second event gives at least \(2r\) elements in every hyperplane of \(N\) (a hyperplane flat is the intersection with its ambient span) and at least \(2r\) in every cocircuit of \(N\). The first event and §1 give the nonremovability and size of all free deletions. The third gives \(\operatorname{cogirth}(M)=\operatorname{girth}(N)\ge s+1\). The second gives \(\operatorname{girth}(M)=\operatorname{cogirth}(N)\ge2r\), so \(M\) is simple as claimed.

For the connectivity strengthening, every partition \(E(N)=A\sqcup B\) has at least one side spanning \(N\) (otherwise the two spans extend to a forbidden pair of ambient hyperplanes, or to one and any second). For \(1\le j\le s\) and \(|A|,|B|\ge j\), the third event gives \(r_N(A),r_N(B)\ge j\). Therefore \(\lambda_N(A)=r_N(A)+r_N(B)-r_N(E)\ge j\). There is no \(j\)-separation for \(j\le s\); this connectivity transfers to the dual. In particular the obstruction works even for matroids of unbounded ordinary connectivity as well as unbounded cogirth.

## 3. Explicit variants

Let \(Q=2^m\) and, for \(x\in\mathbb F_Q^\times\), take the column
\[
 (x,x^3,x^5,\dots,x^{2h-1})\in\mathbb F_Q^h
\]
regarded as a binary column of length \(mh\). As in the usual designed-distance BCH argument, a zero sum of \(k\le2h\) distinct columns would give vanishing power sums for every exponent \(1,\dots,k\) (for the even exponents use the Frobenius square). The resulting square Vandermonde matrix with exponents \(1,\dots,k\) is nonsingular because the distinct \(x\)'s are nonzero, a contradiction. Hence the column matroid has girth at least \(2h+1\).

Any binary linear functional on the column space extends to one of the form \(\operatorname{Tr}_{Q/2}\sum_{j=1}^h a_j x^{2j-1}\). For a nonzero tuple the polynomial has odd degree \(d\le2h-1\), so the standard [Weil additive-character bound](https://pmc.ncbi.nlm.nih.gov/articles/PMC10941333/#S5) puts the number of ones between
\[
 Q/2-(h-1)\sqrt Q\quad\text{and}\quad Q/2+(h-1)\sqrt Q .
\]
The zero input contributes no ones, so these bounds apply to the \(Q-1\) columns above. If \(2\le h\le\sqrt Q/16\), this interval is contained in \([7Q/16,9Q/16]\); the columns span and any two nonzero forms have intersecting supports (otherwise their sum would have weight at least \(14Q/16\)). Every hyperplane has at least \(7Q/16-1\) columns. Thus the dual is an explicit example of cogirth at least \(2h+1\) and, by the same rank argument as above, at least \((2h+1)\)-connected.

For a small direct instance choose \(h=2,Q=64\) instead. Weil gives weights \([24,40]\), still satisfying \(2\cdot24>40\); every hyperplane leaves at least \(63-40=23\) columns in it. The 63 columns \((x,x^3)\) have binary rank 12 and girth at least five, so their dual is a simple rank-51, 5-connected binary counterexample. This instance can avoid Weil altogether: for \(f(x)=\operatorname{Tr}(ax+bx^3)\), \(b\ne0\), its polar bilinear form has radical given by \(bx^2+(bx)^{Q/2}=0\). Squaring reduces this to a nonzero degree-four polynomial; the radical has at most four elements. In the squared Walsh sum, shifting by \(y\) and summing over \(x\) gives cancellation off the radical, so the absolute sum is at most \(2\sqrt Q\). For \(b=0,a\ne0\) the sum is zero by linear-character orthogonality. This proves the same weight interval.

## 4. Priority and scope

The intersecting-code condition is classical, not new here: see [Cohen–Lempel, *Linear intersecting codes*, 1985](https://doi.org/10.1016/0012-365X(85)90190-6), and [Conca–Jany–Ravagnani, February 2026, Lemma 4.12 and Theorem 4.13](https://arxiv.org/pdf/2602.13107#page=11) for its exact matroid vertical-connectivity translation. The BCH/Vandermonde and character bounds are likewise classical. The conclusion here is their use to refute the removable-circuit threshold, with large dual distance enforced at the same time. The primary follow-ups above, [Lemos–Oxley 1999](https://doi.org/10.1002/(SICI)1097-0118(199901)30:1%3C51::AID-JGT6%3E3.0.CO;2-7), the Conca–Jany–Ravagnani paper, and [Ge–Oxley–Singh 2026](https://arxiv.org/abs/2606.06852) were checked for the relevant scope. Lemos's cographic obstruction has cogirth four; Goddyn–Jackson's positive excluded-minors theorem omits matroids having both indicated minors. Ge–Oxley–Singh study **spanning circuits through specified elements**, not free deletions (our circuits need not themselves span \(M\)). A targeted search did not locate an earlier threshold counterexample.
