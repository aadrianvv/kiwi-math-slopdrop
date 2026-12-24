# Finite length is the exact universal dilation condition for connected structuring sets

Research draft, 19 December 2026.

**Established scope.** [Kiderlen–Rataj 2018, Theorem 1.1 and Example 4.3](https://arxiv.org/pdf/1708.09191#page=14) prove the first-variation formula for finite sets of translates and give a counterexample for one countable compact structuring set. Their [2026 paper, Theorem 5](https://www.degruyterbrill.com/document/doi/10.1515/acv-2025-0047/html) establishes the general compact-set lower bound and equality when the test set has isotropic outer content equal to perimeter. Theorem 8 of the latter paper proves equality for a segment at every test-set representative without density-zero points. Here arbitrary curved finite-length dilation paths work on that entire representative class, and there is a sharp converse for connected structuring sets. This is a classification of the universal property in the **structuring set \(Q\)**, not a classification of all individual test sets \(A\) for a fixed higher-dimensional \(Q\).

For a Lebesgue measurable \(A\subset\mathbb R^d\), write \(A^0\) for its zero-density points. If \(A\) has finite volume and perimeter and \(A\cap A^0=\varnothing\), the claimed formula for \(Q\) is
\[
 \lim_{t\downarrow0}\frac{|(A+tQ)\setminus A|}{t}
  =\int_{\partial^* A}h_{Q\cup\{0\}}(n_A)\,d\mathcal H^{d-1}.
\tag{1}
\]
The right-hand side uses the reduced boundary and its outer unit normal. In particular every open set qualifies as a representative if its volume and perimeter are finite.

**Theorem.** For a nonempty compact connected \(Q\subset\mathbb R^d\), identity (1) holds for every such \(A\) if and only if \(\mathcal H^1(Q)<\infty\). More generally it holds whenever \(Q\) is contained in the image of a single Lipschitz path. In the other direction, if \(N_Q(\epsilon)\) is the largest cardinality of a \(4\epsilon\)-separated subset of \(Q\) and \(\limsup_{\epsilon\downarrow0}\epsilon N_Q(\epsilon)=\infty\), there is a bounded open \(A\), and also a compact regular-closed such \(A\) without density-zero points, for which the left-hand quotient has infinite limsup. Thus the counterexamples do not depend on attaching null pieces.

## 1. A countable dense translation lemma for natural representatives

Fix \(t>0\), compact \(Q\) and countable dense \(D\subset Q\). Put \(U=\bigcup_{q\in D}(A+tq)\), \(C=U^c\). For each \(q\in Q\), \(L^1\)-continuity of translation of \(1_A\) shows \(|(A+tq)\cap C|=0\) by approximating \(q\) from \(D\). If a density-one point \(x\) of \(C\) also belonged to \(A+tq\), then the upper density of \(A+tq\) at \(x\) would be positive by \(A\cap A^0=\varnothing\), contradicting that zero measure intersection. Hence \(A+tQ\) differs from \(U\) only in the null set of points of \(C\) that are not density-one. The conclusion is simultaneous, with no union of \(q\)-dependent null sets. In particular the dilation is Lebesgue measurable even for this general representative.

This also gives the analogue of the minimum-over-representatives part of [Kiderlen–Rataj 2026, Lemma 4(ii)–(iii)](https://www.degruyterbrill.com/document/doi/10.1515/acv-2025-0047/html) for arbitrary compact \(Q\): \(A^\#=(A^0)^c\) is an equivalent representative without zero-density points. Every equivalent \(B\) has \(B+tD=A^\#+tD\) modulo null sets by countability. Thus the dilation on \(A^\#\) achieves the minimum outer volume of the representatives (using outer Lebesgue measure if another representative's dilation is not measurable), and every representative without zero-density points achieves the same value.

## 2. Upper bound along a finite-length path

Let \(Q\subset\gamma([0,1])\) with \(\gamma\) Lipschitz, and put \(F=\gamma^{-1}(Q)\). Partition \([0,1]\) into finitely many closed bins of maximum length \(\delta\), disjoint in their interiors. In each bin meeting \(F\), use the interval \(I=[a,b]\) between the first and last point of \(F\) in the bin. Let \(S_\delta\subset Q\) be the finite set of images of the bracket endpoints. For each of these intervals use a countable time set containing its endpoints and dense in \(F\cap I\), and let \(V_I(x)\) be the total variation on this ordered countable set of \(b_s(x)=1_A(x-t\gamma(s))\). Equivalently take a monotone limit over nested finite partitions containing more and more of that set. A singleton bracket causes no variation or error. The lemma in §1 implies that a hit somewhere in \(\gamma(F\cap I)\) is a hit at one of these times for almost every \(x\). If both endpoints miss but there is a hit, the variation is at least two. Consequently
\[
 |(A+tQ)\setminus A|-|(A+tS_\delta)\setminus A|
 \le \frac12\sum_I
       \int\big(V_I(x)-|b_b(x)-b_a(x)|\big)\,dx .
\tag{2}
\]
Indeed, every point on the left has no hit at any bracket endpoint and has a hit in some bracket.

For a finite time partition of \(I\), apply the directional BV translation estimate to each increment. The endpoint difference satisfies \(\int |1_A(x-tv)-1_A(x)|dx\le t\int_{\partial^* A}|v\cdot n_A|\,dS\). Since \(\gamma\) is absolutely continuous, each chord \(\gamma(s_{i+1})-\gamma(s_i)\) is the integral of \(\gamma'\) on its interval. Summing and taking the monotone limit yields
\[
 \int V_I(x)\,dx\le t\int_{\partial^* A}\int_I |\gamma'(s)\cdot n_A|\,ds\,dS.
\]
Also the exact two-point directional BV limit ([Galerne 2011](https://ias-iss.org/ojs/IAS/article/view/22), or Kiderlen–Rataj 2018) gives
\[
 t^{-1}\int|b_b-b_a|\,dx\ \longrightarrow\
       \int_{\partial^* A}|(\gamma(b)-\gamma(a))\cdot n_A|\,dS.
\]
For fixed bins there are only finitely many terms. Dividing (2) by \(t\), the limiting upper error over the finite-shift formula is therefore at most one half the boundary integral of
\[
 \sum_I\left(\int_I|\gamma'(s)\cdot n_A|\,ds
                 -\left|\int_I\gamma'(s)\cdot n_A\,ds\right|\right).
\]
This variation surplus tends uniformly to zero as \(\delta\downarrow0\) over all unit normals and all the chosen brackets. Approximate \(\gamma'\) in \(L^1\) by a continuous vector function \(g\); replacing \(\gamma'\) by \(g\) costs at most \(2\|\gamma'-g\|_1\) by disjoint interiors. For \(g\), subtract a constant \(g(s_I)\) in both norms on each bracket to bound its surplus by \(2|I|\,\mathrm{osc}_I g\); sum and use uniform continuity. The finite-shift right-hand side for \(S_\delta\) is at most the right-hand side of (1). The matching lower bound follows from the finite-shift formula on increasing finite subsets dense in \(Q\), or directly from Kiderlen–Rataj 2026 Theorem 5(i). This proves (1).

## 3. Packing obstruction and the connected cutoff

Choose \(\epsilon_j\downarrow0\) with \(\epsilon_j(N_Q(\epsilon_j)-1)\ge 4^j\), and distinct \(q_{j,i}\in Q\) with pairwise distances at least \(4\epsilon_j\). Pick disjoint closed boxes of side comparable to \(2^{-j}\), all strictly in the halfspace \(x_1>0\) in a bounded region, and accumulating only at 0. For a small number \(t_j>0\) to be chosen, let \(r_j=t_j\epsilon_j\). In the \(j\)-th box place \(M_j\) centers, with balls of radius \(r_j\), requiring total batch perimeter between \(2^{-j}\) and \(2^{1-j}\). Choose the centers on a grid with spacing \(Ct_j\) and margin \(Ct_j\) to the box boundary, where \(C\) is a fixed constant greater than \(4(1+\sup_{q\in Q}|q|)\). This fits by first fixing \(\epsilon_j\) and then taking \(t_j\downarrow0\): the required count is \(O(2^{-j}(t_j\epsilon_j)^{1-d})\) while the capacity is \(\Omega(2^{-jd}t_j^{-d})\); individual balls can be made arbitrarily small. Also impose \(t_j<2^{-j}\). The original balls and all chosen translates at time \(t_j\) fit strictly inside that box. Distinct centers' families of translates and originals are disjoint, and the translates at one center are disjoint from each other.

Take \(A\) to be the open union of all original balls. Its perimeter is the sum of their perimeters: subadditivity gives the upper bound, and disjoint local neighborhoods of each sphere give the reverse lower bound. At time \(t_j\), for each center the translates have total volume \(N_Q(\epsilon_j)\kappa_d r_j^d\), of which at most \(\kappa_dr_j^d\) lies in the single original ball at that center. No other original balls meet them, by the grid and the separate boxes. Therefore
\[
 \frac{|(A+t_jQ)\setminus A|}{t_j}
 \ge \frac{\epsilon_j(N_Q(\epsilon_j)-1)}{d}\,
           P(\text{batch }j)
 \ge \frac{2^j}{d}.
\]
The same proof works with all microscopic balls closed and with an additional closed unit ball centered at \(-e_1\), tangent at 0. This \(A\) is compact and regular closed; at every point some individual closed ball has positive density, including 0 where the added unit ball supplies density \(1/2\). The extra ball does not meet the witness translates in the positive halfspace; its perimeter is finite.

Finally, a compact connected set of finite \(\mathcal H^1\) is the image of a Lipschitz path, by [Alberti–Ottolini 2017, Theorem 4.4 and Remark 4.5](https://pagine.dm.unipi.it/alberti/ricerca/2016-18/alberti%2Bottolini-Golab-postprint.pdf#page=16) (the surjectivity assertion goes back to Ważewski). Conversely, any maximal \(4\epsilon\)-separated subset covers \(Q\) by \(4\epsilon\)-balls, so infinite \(\mathcal H^1(Q)\) implies \(\epsilon N_Q(\epsilon)\to\infty\). The counterexample proves necessity. The case of disconnected compact \(Q\) of finite upper one-dimensional packing content not lying in a Lipschitz curve is not classified here.
