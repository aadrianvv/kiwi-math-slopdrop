# Random simultaneous transversals generate: the sharp uniform exponential rate

**Finite core-free case of the generating-transversal problem.** For \(H\le G\) in a finite group put \(n=[G:H]\), and choose \(T\) uniformly from the sets that meet every left and every right \(H\)-coset in exactly one point. For every proper \(M<G\) of index \(s\),
\[
\tag{1}
 {\mathbb P}(T\subset M)\le \frac1s(s!)^{-(n-1)/s}.
\]
The probability vanishes unless \(MH=G\). The factor and exponent in (1) are attained for each fixed \(s\), for infinitely many \(n\). With \(s=2\), the exact optimal bound for each \(n\ge3\) is \(2^{-\lfloor n/2\rfloor-1}\).

Over all finite **core-free** pairs of index \(n\), if \(F_n\) is the supremum of \(\mathbb P(\langle T\rangle\ne G)\), then
\[
\tag{2} F_n=2^{-n/2+O(n/\sqrt{\log n})}.
\]
In particular every sufficiently large core-free index admits a generating simultaneous transversal, and nearly every simultaneous transversal works, uniformly in the pair. The exponent \(1/2\) is optimal. This answers a large-degree finite, core-free case of the simultaneous existence question, not the unrestricted generating-set or Nielsen-equivalence questions.

**Sources and scope.** [Button–Chiodo–Zeron-Medina Laris, *Transversals as generating sets in finitely generated groups* (2015/2016), introduction and Theorem 3.11](https://api.repository.cam.ac.uk/server/api/core/bitstreams/0c71772c-a8cc-40da-b4d4-dd608f24b6f5/content#page=2) ask for a simultaneous generating transversal whenever \(d(G)\le[G:H]\), proving it for \(d(G)\le3\). [Chiodo–Crumplin–Donlan–Piwek (2019), Question 1.3](https://arxiv.org/pdf/1912.02717#page=2) retain this question and prove other cases (rank 4, an index-divisor condition, malnormal and nearly normal subgroups); their stronger Questions 5.1–5.2 ask to start with a prescribed Nielsen class. The square coset-intersection boards used below are already [Button–Chiodo–Zeron-Medina Laris, *Coset intersection graphs for groups* (2014), Theorem 3 and Proposition 6 in the preprint](https://arxiv.org/pdf/1304.6111#page=3). The new point is the probability bound under refinement of these boards, not their structure. For the older separate [Cameron Problem 100](https://cameroncounts.github.io/web/QM/oldprob.html), the one-sided core-free assertion without CFSG already follows by combining the 2015/2016 Theorem 3.7 (\(d(G)\le [G:H]\) is sufficient for one-sided generation) and [Jerrum’s elementary filter](https://www.sciencedirect.com/science/article/pii/0196677486900386) (\(d(G)\le n-1\) for \(G\le S_n\)). Nothing here gives the exact core-rank function in its second clause.

## 1. Exact formula for a fixed subgroup

The bipartite intersection graph of left and right \(H\)-cosets splits by double cosets \(HgH\). In one double coset, all row-column intersections are nonempty (for \(h_1gH\) and \(Hgh_2\), the intersection contains \(h_1gh_2\)); row and column counts are both \(k\), and every cell has the same size \(|H|/k\) by left and right multiplication. Therefore the number of simultaneous choices in this square is \(k!(|H|/k)^k\), by a uniform matching and then a choice in each cell. The choices are independent over squares for the uniform law on full transversals.

If \(MH\ne G\), \(M\) misses some left coset and cannot contain \(T\). If \(MH=G\), also \(HM=G\), and both types of \(H\)-coset restrict bijectively to the corresponding cosets of \(J=M\cap H\) in \(M\). Thus the coset-intersection boards of \(M,J\) partition the rows and columns of each \(G,H\) board of size \(k\) into subboards of sizes \(l_1,\ldots,l_j\) with \(\sum_i l_i=k\). These are precisely the \(J\)-orbits on the left-coset set of that board, which is a single \(H\)-orbit. Since \([H:J]=[G:M]=s\), each \(l_i\ge k/s\): the entire \(H\)-orbit is covered by \(s\) translates of that \(J\)-orbit. Cells in a subboard have \(|J|/l_i=|H|/(s l_i)\) elements of \(M\). Consequently, if \(a(k)=k!/k^k\), the exact probability from one board is
\[
\tag{3} s^{-k}\frac{\prod_i a(l_i)}{a(k)}.
\]
The full probability is the product of (3). This counts all representatives, not just matchings: the multiplicities within an \(H\)-cell are essential.

## 2. Factorial comparison, optimal constants

Let \(g(k)=\log(a(k))/k\) with any consistently chosen log base. It is decreasing: using natural logs,
\[
g(k+1)=\frac{k}{k+1}\Bigl(g(k)-\log(1+1/k)\Bigr),
\qquad
g(k)\ge-1+1/k\ge-k\log(1+1/k),
\]
where the first inequality follows by integrating \(\log x\) up to \(k\), the second by \(\log(1+x)\ge x-x^2/2\). Also for integers \(l,s\ge1\),
\[
\tag{4}(sl)!\ge(s!)^l(l!)^s,\qquad g(l)-g(sl)\le-g(s).
\]
Indeed, on an \(l\)-by-\(s\) grid the subgroups of permutations within rows and within columns have trivial intersection, so the map taking a pair to its product is injective. Since \(k\le s l_i\), monotonicity and (4) give \(g(l_i)-g(k)\le-g(s)\). Applying this in (3) gives a per-board upper bound \((s!)^{-k/s}\). The board \(H\) itself has size 1 and contributes exactly \(1/s\). This proves (1).

For sharpness at fixed \(s\), take the affine group \(G=\mathbb F_q^+\rtimes H\), with \(H\le\mathbb F_q^\times\) cyclic of order \(s\mid q-1\), and \(M=\mathbb F_q^+\) the regular translation subgroup. This is a faithful transitive action of index \(n=q\); outside the fixed origin all \(H\)-orbits have size \(s\), so every other board has one element per cell. A simultaneous transversal contained in \(M\) must be \(M\) itself. There are exactly \(s(s!)^{(q-1)/s}\) simultaneous transversals, giving equality in (1). For fixed \(s\) there are infinitely many suitable \(q\), by taking powers of one prime coprime to \(s\).

At index \(s=2\), \(J\) is normal of index two in \(H\), so an \(H\)-board splits into either one subboard or two of equal size. Every odd-sized board is unsplit and contributes \(2^{-k}\) in (3). If \(n\) is odd there is at least one such row (the \(H\)-board); if \(n\) is even there are at least two, since the total of the board sizes is even. Applying the general per-board bound to the remaining rows gives at most \(2^{-\lfloor n/2\rfloor-1}\). For the dihedral group on \(n\ge3\) polygon vertices, \(H\) is a vertex reflection and \(M\) the cyclic rotations. The \(H\)-orbits are pairs except for one fixed vertex if \(n\) is odd and two if \(n\) is even. Each board, of either size 1 or 2, has exactly two simultaneous choices, whereas \(M\) offers precisely one full transversal. This attains the bound for every \(n\).

## 3. Uniform generation from maximal subgroup counts

Put \(m_s(G)=\#\{M<G:M\text{ maximal},\ [G:M]=s\}\). If \(\langle T\rangle\ne G\), it is contained in a maximal subgroup. The number \(s!\) is at least \(s^{s/2}\), by multiplying \(i(s+1-i)\ge s\) over \(i\). Hence the per-board bound used in (1) bounds each maximal-subgroup event by \(s^{-n/2}\). [Lubotzky, *The expected number of random elements to generate a finite group*, Theorem 2.1](https://math.huji.ac.il/~alexlub/PAPERS/The%20expected%20number%20of%20random%20elements%20to%20generate%20a%20finite%20grou/The%20expected%20number%20of%20random%20elements%20to%20generate%20a%20finite%20.pdf#page=4) gives \(m_s(G)\le s^{d(G)+2\log_2\log_2|G|+2}\) for every \(s\ge2\). For core-free \(H\), \(G\) is a faithful transitive permutation group of degree \(n\), so \(|G|\le n!\) and [Tracey, Theorem 1.1](https://arxiv.org/pdf/2102.10070#page=1) gives \(d(G)\le(\sqrt3/2)n/\sqrt{\log_2 n}\). Thus with
\[
B_n=(\sqrt3/2)n/\sqrt{\log_2 n}+2\log_2\log_2(n!)+2,\qquad b_n=n/2-B_n,
\]
the union bound for \(b_n>1\) is
\[
 {\mathbb P}(\langle T\rangle\ne G)
 \le \sum_{s=2}^\infty s^{-b_n}
 \le 2^{-b_n}\bigl(1+2/(b_n-1)\bigr).
\]
No cutoff at a fixed subgroup index, nor independence among the failure events, is assumed. The error \(B_n=O(n/\sqrt{\log n})\) is independent of the pair. The dihedral lower bound from §2 now gives (2). The maximal-subgroup and transitive-rank estimates invoked in this section use CFSG.

One can isolate all potentially rate-leading events. Let \(U_2\) be the sum of the exact probabilities (3) over transitive index-two subgroups. Then, uniformly over core-free pairs of index \(n\),
\[
\tag{5} {\mathbb P}(\langle T\rangle\ne G)=U_2+
O\!\left(6^{-n/3+O(n/\sqrt{\log n})}\right).
\]
Indeed the index-three contribution is at most \(m_3(G)6^{-n/3}\), and all indices at least four together contribute \(\sum_{s\ge4}s^{-b_n}\). Two distinct index-two kernels intersect in index four, so the total overlap in the first Bonferroni inequality is at most \(m_2(G)^2\,24^{-n/4}\), using the fixed-subgroup bound whether or not the intersection is maximal. This is an **additive** estimate; when \(U_2\) is very small it is not a relative asymptotic.

In fact the dihedral failure probability itself is twice the lower bound above when \(n\) is even and equals it when \(n\) is odd. A proper transitive subgroup must have order at least \(n\), so must have index two. Besides the rotations there is exactly one more transitive index-two subgroup for even \(n\), namely the group generated by \(r^2\) and \(r h\), where \(r\) is a one-step rotation and \(h\) the chosen vertex reflection. It acts regularly (it is transitive on the two parity classes together, and has order \(n\)); the other index-two subgroup \(\langle r^2,h\rangle\) preserves each parity class. Distinct regular subgroups supply distinct bad transversals.

**Finite existence beyond the core-free case.** If \(G\) is finite, \(n=[G:H]\) is sufficiently large, and \(d(G)\le n\), let \(K=\operatorname{Core}_G(H)\). The core-free result gives a generating simultaneous transversal for \((G/K,H/K)\). Its ordered \(n\)-tuple lifts to a generating \(n\)-tuple of \(G\) by Gaschütz's lifting theorem (for the finite lifting statement see [Button–Chiodo–Zeron-Medina Laris, §3](https://api.repository.cam.ac.uk/server/api/core/bitstreams/0c71772c-a8cc-40da-b4d4-dd608f24b6f5/content#page=9)). Since \(K\subseteq H\), all lifts stay in the same corresponding left and right cosets, and the lifted tuple is a simultaneous transversal. Thus the large-index **finite existence** conclusion has no core-free restriction, although the quantitative uniform `2^{-n/2+o(n)}` random-failure bound is only asserted above for the core-free case.
