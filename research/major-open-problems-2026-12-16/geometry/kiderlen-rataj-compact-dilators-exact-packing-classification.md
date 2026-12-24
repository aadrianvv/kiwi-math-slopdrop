# The universal Minkowski-dilation condition for arbitrary compact structuring sets

**Theorem.** Let \(Q\subset\mathbb R^d\) be nonempty and compact, and let \(N_Q(\epsilon)\) be the largest size of a \(4\epsilon\)-separated subset of \(Q\). The following are equivalent.

1. \(Q\) has finite upper one-dimensional packing content, \(\limsup_{\epsilon\downarrow0}\epsilon N_Q(\epsilon)<\infty\), equivalently \(\limsup_{\epsilon\downarrow0}\epsilon^{1-d}|Q+B_\epsilon|<\infty\).
2. For every Lebesgue measurable finite-perimeter set \(A\subset\mathbb R^d\) having no zero-density point as a member,
\[
 \lim_{t\downarrow0}\frac{|(A+tQ)\setminus A|}{t}
 =\int_{\partial^*A}h_{Q\cup\{0\}}(\nu_A)\,d\mathcal H^{d-1}.                  \tag{1}
\]
Finite volume of \(A\) is not needed. Under condition 1 there is also weak convergence of the measures \(t^{-1}1_{(A+tQ)\setminus A}\,dx\) to \(h_{Q\cup\{0\}}(\nu_A)|D1_A|\), even against bounded uniformly continuous test functions. If condition 1 fails, a bounded open \(A\), and also a compact regular-closed such \(A\), can have infinite limsup in (1).

**Prior scope.** [Kiderlen–Rataj 2018, Theorem 1.1 and Example 4.3](https://arxiv.org/pdf/1708.09191#page=3) give the first variation for finite \(Q\) and a counterexample for one countable compact \(Q\) ([example](https://arxiv.org/pdf/1708.09191#page=14)). [Kiderlen–Rataj 2026, Theorems 5 and 8](https://doi.org/10.1515/acv-2025-0047) give the lower bound for all compact \(Q\), equality when the isotropic content of \(A\) equals perimeter, and unconditional equality for segment \(Q\) on the stated representative class. The [connected-class proof and its packing obstruction](kiderlen-rataj-connected-dilators-finite-length-classification.md) give the necessity below and establish sufficiency for subsets of finite-length paths by a different argument. The new upper bound below needs neither rectifiability nor connectedness of \(Q\), nor isotropic content or boundary regularity of \(A\). This classifies universality in \(Q\), not equality for each individual pair.

## 1. Representative and scaling reductions

Adding \(0\) to \(Q\) changes neither \((A+tQ)\setminus A\) nor the finiteness of the packing bound. Hence take \(0\in Q\) and write \(h_Q\ge0\), \(Q\subset B_\Lambda\) with \(\Lambda\ge1\). Maximal separated sets furnish \(4\epsilon\)-covers, and their disjoint \(\epsilon\)-balls fit in the \(\epsilon\)-neighborhood, proving the equivalence of the two packing-content formulations up to dimensional constants. Under condition 1 there is \(M<\infty\) such that \(N_Q(\epsilon)\le M/\epsilon\) for \(0<\epsilon\le1\). In particular
\[
 |B(z,5r)+tQ|\le C t r^{d-1}\qquad(0<r\le t),                                \tag{2}
\]
by covering \(tQ\) by at most \(Mt/r\) balls of radius \(4r\); constants may depend on \(d,Q\).

We recall why natural representatives can be freely interchanged here, also for infinite volume. Fix \(t>0\) and a countable dense \(D\subset Q\), let \(U=\bigcup_{q\in D}(A+tq)\), and let \(C=U^c\). For any \(q\in Q\), the local \(L^1\) continuity of translation gives \(|C\cap(A+tq)|=0\) on every bounded set. If a point in \(A+tq\) were a density-one point of \(C\), its positive upper density in \(A+tq\) would contradict this zero intersection. This simultaneously confines \((A+tQ)\setminus U\) to the null set of points of \(C\) not of density one. Thus the dilation is measurable and agrees with \(U\) a.e. Every natural representative in the same a.e. class has the same \(U\) up to a null set. In particular we may throughout take \(A=A^1\), the Borel set of its density-one points. For \(P=|D1_A|\) write \(\mu_t(E)=t^{-1}|((A+tQ)\setminus A)\cap E|\) for measurable \(E\).

## 2. A localized uniform bound

For all measurable \(E\) there are constants \(C,a<\infty\), depending only on \(d,Q\), with
\[
                    \mu_t(E)\le C P(E_{a t}),\qquad E_s=\{x:\operatorname{dist}(x,E)<s\}.            \tag{3}
\]
Partition space into half-open grid cubes \(I\) of side \(t\), and let \(B_I\) be the ball concentric with \(I\) of radius \((\sqrt d+\Lambda+2)t\). It contains \(I\) and every \(B(y,t)\) with \(y\in I-tQ\). Write \(\omega_m\) for the volume of the \(m\)-dimensional unit ball. If \(|A\cap B_I|\ge \omega_d t^d/4\), the relative isoperimetric inequality in \(B_I\) gives \(|I\setminus A|\le |B_I\setminus A|\le CtP(B_I)\). Indeed the threshold is a fixed fraction of \(|B_I|\), so \(|B_I\setminus A|\) is within a fixed factor of the smaller phase volume, whose \((d-1)/d\) power is at most \(C P(B_I)\).

Otherwise, for every source \(y\in A^1\cap(I-tQ)\) its volume fraction at radius \(t\) is less than \(1/4\), while it tends to one at small radii. Select a radius \(r_y\in(0,t)\) with half-volume fraction. A disjoint Vitali subfamily \(B(y_i,r_i)\) has fivefold balls covering all the source points. Relative isoperimetry gives \(\sum_i r_i^{d-1}\le C P(B_I)\). All hits in \(I\) belong to \(\bigcup_i(B(y_i,5r_i)+tQ)\), whose volume by (2) is at most \(CtP(B_I)\). Summing these bounds over the grid cubes meeting \(E\) proves (3): the \(B_I\) have uniformly bounded overlap and lie in \(E_{a t}\) there. In particular the measures \(\mu_t\) are finite. In \(d=1\) condition 1 is automatic and (1) follows directly as well: finite perimeter means finitely many endpoints up to null sets; use the natural representative and take \(t\) small relative to their gaps. For the proof of the sharp constant assume \(d\ge2\).

## 3. Sharp bound in balls centered at good boundary points

Fix \(L>a+2\), \(0<\delta<1\), and \(\eta>0\). By [the reduced-boundary blow-up theorem](https://www.cambridge.org/core/books/abs/sets-of-finite-perimeter-and-geometric-variational-problems/reduced-boundary-and-de-giorgis-structure-theorem/C952D8706844F99D473441990E45800D), the sets rescaled about \(P\)-a.e. \(x\) converge locally in \(L^1\) to their inner halfspace, and the rescaled perimeter measures converge weakly to the plane area measure. We can choose a compact \(G_0\subset\partial^* A\) of complement \(P\)-mass less than \(\eta\) where the following hold uniformly. Put \(M_L=L+\Lambda+2\), \(\nu=\nu_A(x)\), \(s_x(z)=(z-x)\cdot\nu\) and \(H_x=\{s_x<0\}\). Then
\[
 |(A\triangle H_x)\cap B(x,M_Lt)|=o(t^d),\qquad
 P(B(x,M_Lt)\cap\{s_x>\delta t/2\})=o(t^{d-1}).                         \tag{4}
\]
For the second assertion the cap in question is contained in the closed cone \(s_x\ge(\delta/(2M_L))|z-x|\) intersected with this ball, whose limit plane measure is zero. Apply Egoroff at dyadic scales to the first assertion and to the cone-ball mass for the second; the nested balls, and fixed cones at each \(x\), then give all scales. Compact restriction uses inner regularity of \(P\).

Uniformly for \(x\in G_0\) we claim
\[
 \mu_t(B(x,Lt))\le\omega_{d-1}(Lt)^{d-1}\big(h_Q(\nu_A(x))+\delta\big)+o(t^{d-1}).                    \tag{5}
\]
Hits not in \(A\) on the inner side \(s_x<0\) have volume \(o(t^d)\) by (4). In the slab \(0\le s_x\le(h_Q(\nu)+\delta)t\), the volume of the ball is at most slab thickness times its largest parallel section, giving the displayed main term. Every higher hit \(y=z+tq\) in the ball requires \(z\in A\), \(s_x(z)>\delta t\), \(|z-x|<(L+\Lambda)t\).

To cover these sources choose \(b\in(\delta t/2,\delta t)\) and \(R\in((L+\Lambda)t,(L+\Lambda+1)t)\). The bounded set \(F=A\cap\{s_x>b\}\cap B(x,R)\) can be chosen with \(|F|=o(t^d)\) and \(P(F)=o(t^{d-1})\), uniformly in \(x\). The volume and its inherited boundary follow from (4). Coarea chooses the two cut levels to have trace costs \(O((1+\delta^{-1})|A\cap B(x,M_Lt)\cap\{s_x>\delta t/2\}|/t)=o(t^{d-1})\). More explicitly choose Lebesgue points of the two level-volume marginals with at most twice their mean over the respective cut intervals; use the height marginal restricted to \(B(x,M_Lt)\) and the radial marginal restricted to \(\{s_x>\delta t/2\}\). Multiplying \(1_A\) by two Lipschitz ramps supported inside the open cuts, the BV product estimate charges exactly these level traces in the thin-ramp limits and at most the inherited perimeter from (4). Lower semicontinuity then gives the claimed perimeter of \(F\). Because the cuts are open and \(A=A^1\), \(F\) has no zero-density point as a member. The higher hits lie in \(F+tQ\), whose volume is at most \(|F|+CtP(F)=o(t^d)\) by (3). This proves (5).

## 4. Sharp global first variation by integrating the centered bound

Choose a compact \(G_1\subset G_0\) of \(P(G_0\setminus G_1)<\eta\) on which
\[
             P(G_0\cap B(x,r))=(1+o(1))\omega_{d-1}r^{d-1}
\]
uniformly as \(r\downarrow0\). This is differentiation of the restriction \(P|G_0\) with respect to \(P\), combined with its density one at the reduced boundary. Egoroff along \(r_m=1/m\) and monotone squeezing with \(r_{m+1}/r_m\to1\) give uniformity at all scales.

Put \(a'=a+1\). For \(y\in(G_1)_{a't}\), choose \(x_y\in G_1\) at distance less than \(a't\). Then \(B(x_y,(L-a')t)\subset B(y,Lt)\), and hence
\[
             P(G_0\cap B(y,Lt))\ge (1-o(1))\omega_{d-1}((L-a')t)^{d-1}.
\]
On the complementary set \(\mu_t\) has mass at most \(C P(G_1^c)<2C\eta\) by (3). Integrating (5) over \(G_0\) and reversing order by Tonelli gives
\[
 \limsup_{t\downarrow0}\mu_t(\mathbb R^d)
 \le 2C\eta+\left(\frac L{L-a'}\right)^{d-1}
       \left(\int_{\partial^*A} h_Q(\nu_A)\,dP+\delta P(\mathbb R^d)\right).
\]
Here \(h_Q\ge0\) permits the full-boundary integral in place of its restriction. Let \(\eta,\delta\downarrow0\) and \(L\to\infty\).

For a direct matching lower bound, valid also for infinite volume, fix \(q\) in a countable dense subset \(D\subset Q\). Pointwise \(1_{(A+tQ)\setminus A}(x)\ge 1_A(x-tq)-1_A(x)\). Against a smooth compactly supported test function the difference divided by \(t\) tends to \(-q\cdot D1_A=(q\cdot\nu_A)P\), by translating the test function and differentiating. By (3) any sequence \(t\downarrow0\) has a subsequence on which \(\mu_t\) converges vaguely to a finite positive measure \(\mu\). For all \(q\in D\), \(\mu\ge(q\cdot\nu_A)P\); thus the density of its absolutely continuous part relative to \(P\) is at least \(\sup_{q\in D}q\cdot\nu_A=h_Q(\nu_A)\), using countability. Taking compact cutoffs increasing to 1 gives \(\liminf\mu_t(\mathbb R^d)\ge\int h_Q(\nu_A)\,dP\) (choose the initial sequence realizing the liminf). This proves (1) without any assumption on total volume of \(A\).

For the measure assertion, multiply (5) by a bounded nonnegative uniformly continuous \(\varphi(x)\) before integrating over \(G_0\). In the reversed integral \(\varphi(x)\ge\varphi(y)-o(1)\) on \(|x-y|<Lt\), and (3) bounds the total mass uniformly. The same argument gives the upper limit \(\int\varphi h_Q(\nu_A)\,dP\), with negligible contribution off \((G_1)_{a't}\). Apply this upper bound to \(\|\varphi\|_\infty-\varphi\) and use convergence of total masses to obtain the lower bound. Subtracting constants handles signed tests.

## 5. Necessity and representative-robust failure

For completeness the packing obstruction from the connected companion is independent of connectedness. If \(\epsilon N_Q(\epsilon)\) is unbounded, take \(\epsilon_j\downarrow0\) with \(\epsilon_j(N_Q(\epsilon_j)-1)\ge4^j\), and select \(N_Q(\epsilon_j)\) points of \(Q\) pairwise separated by \(4\epsilon_j\). Necessarily \(d\ge2\). Use disjoint boxes of side comparable to \(2^{-j}\) in \(\{x_1>0\}\) accumulating only at 0. In box \(j\) pack a batch of balls of radius \(r_j=t_j\epsilon_j\) with total perimeter between \(2^{-j}\) and \(2^{1-j}\), using grid spacing and wall clearance \(C_0t_j\) for \(C_0>4(1+\sup_{q\in Q}|q|)\). For fixed \(\epsilon_j\) this fits with \(t_j<2^{-j}\) sufficiently small: the number needed is \(O(2^{-j}r_j^{1-d})\) while the capacity is \(\Omega(2^{-jd}t_j^{-d})\). Each batch and all its chosen translates at time \(t_j\) stay inside its own box; different centers' translate families and originals do not intersect, and the translates from one center are disjoint. The open union of all original balls is bounded and of finite perimeter by subadditivity. The translates in batch \(j\), after subtracting their originals, give
\[
 \mu_{t_j}(\mathbb R^d)\ge
 \frac{\epsilon_j(N_Q(\epsilon_j)-1)}{d}\,P(\text{batch }j)\ge 2^j/d.
\]
Using closed microscopic balls and adjoining a closed unit ball centered at \(-e_1\), tangent at 0, gives a compact regular-closed representative. Every point belongs to at least one of these balls, so has positive upper density. The added ball cannot meet the witness translates in \(x_1>0\). This proves necessity even for both open and compact regular-closed test classes.

In particular for a connected compact \(Q\) the criterion reduces exactly to finite \(\mathcal H^1(Q)\): packing bounds give finite Hausdorff length in any compact set, and a finite-length continuum has a Lipschitz parametrization ([Alberti–Ottolini, Theorem 4.4](https://pagine.dm.unipi.it/alberti/ricerca/2016-18/alberti%2Bottolini-Golab-postprint.pdf#page=16)), giving the reverse bound. For disconnected \(Q\), a purely unrectifiable one-dimensional Ahlfors-regular compact set is also covered by the theorem. No connected covering curve is required.
