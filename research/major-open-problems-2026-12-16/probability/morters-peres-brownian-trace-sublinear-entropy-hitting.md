# Planar Brownian trace is length-null on graph classes of sublinear entropy

Proof draft, 19 December 2026. A strengthening of the finite-total-curvature and \(\alpha>1/2\) companion proofs in the same Mörters–Peres package.

**Theorem.** Let \(\mathcal F\) be a deterministic uniformly bounded, uniformly Lipschitz class on a compact nondegenerate interval \(I'\), with sup-norm covering numbers \(N_{\mathcal F}(u)\). Suppose that
\[
 \sum_{j\ge1}\sqrt{j\,2^{-j}\bigl(1+\log N_{\mathcal F}(2^{-j})\bigr)}<\infty. \tag{1}
\]
Almost surely the full planar Brownian trace intersects every graph in \(\mathcal F\) in zero one-dimensional Hausdorff measure, including if the function is chosen after seeing the path. In particular this holds on one event for **every** locally \(C^{1,\alpha}\) graph, every \(\alpha>0\), in either coordinate orientation, hence for every \(C^{1,\alpha}\) parametrized curve. Local sums with a DC component (difference of convex functions) are also covered. On a fixed compact graph patch and for the trace up to an enclosing-disk exit, when \(\log N_{\mathcal F}(u)=O(u^{-s})\) for some \(s<1\), the maximum horizontal measure of the \(\epsilon\)-near-hit set is \(O_\omega(1/\log(1/\epsilon))\).

The exact older source is [Mörters–Peres, *Brownian Motion* (2010), Selected Open Problems (2), printed p.384](https://www.mi.uni-koeln.de/~moerters/book/book.pdf#page=394), asking about positive-length intersection with a Lipschitz curve; [Bishop (2009), Problem 19](https://www.math.stonybrook.edu/~bishop/vita/nsf09.pdf#page=11) asks about rectifiable arcs contained in the trace. [Pemantle (1997)](https://www.numdam.org/item/AIHPB_1997__33_2_147_0.pdf#page=1) proved simultaneous length-null intersections with segments. [Bass–Khoshnevisan (1992), Theorems 2.2, 2.9 and §7C](https://www.math.utah.edu/~davar/PPT/ARCHIVES/ltsurf.pdf) give potential-metric entropy regularity of additive functionals including planar graph occupation, with entropy exponent strictly below \(1/2\) in the potential metric in Theorem 2.2. The stopped estimate below yields uniform boundedness for exponent below \(1\) in that metric, and its application needs no limiting local-time identification. No sharp entropy threshold, arbitrary \(C^1\), all Lipschitz, or minimum-dimension assertion is made.

## 1. Resolvent distance for normalized strips

Write \(B=(X,Y)\) for standard planar Brownian motion. Fix a disk \(D=B(0,R)\) containing all graphs over \(I'\) and all their vertical shifts by numbers in \([-1,1]\) inside \(B(0,R/2)\). Write \(\sigma\) for the exit time. For \(a=(f,h)\), \(0<h\le1\), define the continuous increasing clock
\[
 A_a(t)=\frac{1}{2h}\int_0^{t\wedge\sigma}
       1_{\{X_v\in I',\,|Y_v-f(X_v)|\le h\}}\,dv,\qquad
 U_a(z)=\frac12\int_{-1}^1\int_{I'}G_D(z,(x,f(x)+hu))\,dx\,du.
\]
The usual disk Green kernel for generator \(\Delta/2\) gives \(U_a(z)=\mathbb E_z A_a(\sigma)\). The kernel in complex notation is \(\pi^{-1}\log(|R^2-\overline w z|/(R|z-w|))\). In bounded \(D\) the exit time has all moments by the uniform positive chance of exiting in one unit of time and the Markov property. In particular each clock has square-integrable terminal value. The principal logarithm here denotes the real logarithm of the positive ratio.

The potentials are bounded and continuous on \(\overline D\) and zero at its boundary. Uniformly for \(a=(f,h),b=(g,k)\) with \(d(a,b)=\|f-g\|_\infty+|h-k|=\delta\le1/2\), they satisfy
\[
 \|U_a-U_b\|_\infty\le C\delta\log(e/\delta). \tag{2}
\]
Indeed the same \(x,u\) comparison moves the second kernel argument vertically by at most \(\delta\). The image term \(\log|R^2-\overline w z|\) has uniformly bounded derivative in \(w\) on this compact inner target region. For the \(\log|z-w|\) term, at \(|x-\operatorname{Re}z|\le\delta\) integrate the bound \(C+\log_+(1/|x-\operatorname{Re}z|)\) for the absolute value of each term. At larger horizontal separation its vertical derivative is bounded by \(1/|x-\operatorname{Re}z|\), giving the other \(O(\delta\log(e/\delta))\) contribution. The same integrable log bound controls the potentials and gives continuity by isolating a short horizontal interval around the real coordinate of the limiting \(z\), then using uniform continuity off it.

Strong Markov gives the continuous square-integrable martingale
\[
 M_a(t)=\mathbb E[A_a(\sigma)\mid\mathcal F_t]-\mathbb E A_a(\sigma)
       = A_a(t)+U_a(B_{t\wedge\sigma})-U_a(B_0). \tag{3}
\]
It is the **actual normalized tube duration**, not a smoothing of a local time which still needs simultaneous identification. Consequently Itô's formula in the next step uses only the semimartingale identity (3), not differentiability of the graph or of the potential in space.

## 2. Stopping turns the entropy threshold into one

Take a finite family of parameters and stop at \(\tau=\sigma\wedge\inf\{t:\max_a A_a(t)\ge K\}\) for \(K\ge1\). Every family clock is at most \(K\) through \(\tau\). For two family parameters denote by \(Z=(U_a-U_b)(B_{\cdot\wedge\sigma})\) their potential difference along the path, by \(N=M_a-M_b\) their martingale difference, and by \(r=\|U_a-U_b\|_\infty\) the potential distance. Then \(dZ=dN-d(A_a-A_b)\). With \(V=[N]\) and \(W=-2\int Z\,dN\), stopped at \(\tau\), Itô gives
\[
 V_t\le 2r^2+4rK+W_t,\qquad [W]_t\le4r^2 V_t .
\]
This follows from \(|Z|\le r\) and total variation at most \(2K\) of the signed clock difference up to the stopping time. If \(r>0\), at the first time \(V\) reaches \(v\ge2(2r^2+4rK)\) the martingale \(W\) is at least \(v/2\) with bracket at most \(4r^2v\). The exponential martingale inequality gives probability at most \(\exp(-v/(32r^2))\). Taking \(v=C(rK+r^2p)\) for \(p\ge1\) and applying the same inequality to \(N\) on \(\{V_\tau\le v\}\), (3) yields
\[
 \mathbb P\bigl(|A_a(\tau)-A_b(\tau)|>
      C(\sqrt{rKp}+rp)\bigr)\le 3e^{-p}. \tag{4}
\]
When \(r=0\) the nonnegative bracket is zero by the square identity, so the clock difference is zero. All bounds hold uniformly in the chosen finite family; there is no assumption of uniform boundedness for the infinite family.

Choose finite dyadic nets \(E_j\) inside the parameter family in metric \(d\), with accuracies \(C2^{-j}\) and \(|E_j|\le C2^j N_{\mathcal F}(2^{-j})\); retaining one member in each occupied covering ball can double its radius. Each member of \(E_j\), \(j\ge1\), is assigned a deterministic nearest parent in \(E_{j-1}\). The union \(\mathcal E_J=\bigcup_{j\le J}E_j\) is a finite family for the preceding stopping rule, and the countable union is dense both in graphs and positive widths. The edges between a child and its parent have potential distance at most \(r_j=C(1+j)2^{-j}\) by (2), enlarging the constant at the first scales. Apply (4) at the common stopping time with \(p_j=p+2j+\log(3|E_j|)\), and union bound over the edges in this finite family. Outside probability \(Ce^{-p}\), each \(A_a(\tau)\), \(a\in\mathcal E_J\), is at most
\[
 \max_{b\in E_0}A_b(\sigma)
  + C\sqrt K\sum_{j\ge1}\sqrt{r_j p_j}
  + C\sum_{j\ge1}r_j p_j .
\]
The sums are finite by (1), uniformly in \(J\) for each fixed \(p\). If the maximum terminal clock in \(\mathcal E_J\) is at least \(K\), some clock at \(\tau\) is exactly \(K\), by continuity. The displayed upper bound therefore gives
\[
 \mathbb P\!\left(\max_{a\in\mathcal E_J}A_a(\sigma)\ge K\right)
 \le Ce^{-p}
 +\mathbb P\!\left(\max_{b\in E_0}A_b(\sigma)\ge K-C_p\sqrt K-C'_p\right).
\]
First take \(J\to\infty\) using monotonicity of the events, then \(K\to\infty\), and then \(p\to\infty\). Thus the countable family has almost surely bounded normalized durations. This proof would work unchanged for any family of nonnegative continuous clocks with (3), if their potential metric admits dyadic chaining with \(\sum_j\sqrt{2^{-j}(1+\log N(2^{-j}))}<\infty\).

Finally for arbitrary \(f\in\overline{\mathcal F}\) and \(0<h\le1/2\), approximate the parameter \((f,3h/2)\) within \(h/4\) by a member \((g,k)\) in the countable union. The original tube is contained in the latter's and \(k\le2h\). We have proved on one event
\[
 \sup_{f\in\overline{\mathcal F}}\int_0^\sigma
       1_{\{X_v\in I',\,|Y_v-f(X_v)|\le h\}}\,dv
       \le C_\omega h. \tag{5}
\]

## 3. Range rather than time

Fix \(I\) compactly inside \(I'\). Use the separated-disk excursion test of [the finite-total-curvature companion, §§3–4](morters-peres-brownian-trace-finite-total-curvature-null-intersections.md), now at arbitrary scales \(\epsilon\ll\eta\ll1\). Here is the full rate bookkeeping. For a deterministic candidate \(f\) and translation \(v\in[0,4\eta)\), put \(K_0=\lfloor |I|/(4\eta)\rfloor\) disk centres at successive horizontal positions \(a+v+4i\eta\), \(0\le i<K_0\), on its graph. Use outer radius \(\eta\), inner entry radius \(\eta/2\), and target radius \(\epsilon\). The outer disks are disjoint, inside \(D\), with horizontal coordinates in \(I'\), and lie in the tube of width \((1+\mathrm{Lip}(f))\eta\). Ignore the at most one centre whose inner disk contains the starting point.

On the event that the uniform constant in (5) is at most an integer \(b\), the total duration of interior excursions is at most \(C b\eta\). At each inner entry there is a uniform positive conditional probability of an outer exit duration at least \(c\eta^2\), by Brownian scaling. Successively bounding the conditional exponential moment of the number of such long excursions, with absent entries contributing zero, gives probability at most \(e^{-c_b/\eta}\) of at least \(C_b/\eta\) excursions **and** the cap event. This uses fresh increments at entries, not independence after conditioning on their total count.

Conditional on the exterior pieces parametrized by their own time, the entry and exit locations and the order of visiting centres, but not any interior durations, the interior kernels are independent exit-conditioned Brownian kernels by successively disintegrating the strong Markov decomposition. There is no physical time cutoff in this skeleton; final exit from \(D\) is part of the exterior skeleton. Each excursion's target hit probability is at most \(C/\log(\eta/\epsilon)\): the unconditioned annular probability is \(\log 2/\log(\eta/\epsilon)\), and the disk Poisson kernels from inner entry and target-hit location are uniformly comparable over prescribed exits. Thus the number of targets hit when the count is under \(C_b/\eta\) is dominated by that many Bernoulli tests of probability \(C/\log(\eta/\epsilon)\), plus the omitted centre. We do not condition on the occupation cap in this step.

Let \(J_{\epsilon}(f)=\{x\in I:\operatorname{dist}((x,f(x)), B[0,\sigma])\le\epsilon\}\). If \(|J_{\epsilon}(f)|\ge z|I|\), averaging centre hits over \(v\) gives a mean fraction at least \(z-O(\eta/|I|)\). For \(z\gg\eta\), at least \(z/4\) of the offsets then have fraction at least \(z/4\). Binomial tails and Fubini consequently give a bound \(C_z e^{-c_{z,b}/\eta}\) for the event together with the occupation cap at any fixed \(z>0\), for \(\eta/\epsilon\to\infty\). More quantitatively choose \(z=C_{b,I}/\log(\eta/\epsilon)\) with sufficiently large constant, and \(\eta\log(\eta/\epsilon)\to0\); the threshold \(zK_0/4\), minus one omitted point, is at least twice the mean bound for all small \(\epsilon\). Chernoff gives a bound \(C\log(\eta/\epsilon)e^{-c_{b,I}/(\eta\log(\eta/\epsilon))}\) after including the survival-count error. All bounds are uniform over net candidates.

For dyadic \(\epsilon\), write \(q_\epsilon=1+\log(1/\epsilon)+\log N_{\mathcal F}(\epsilon/4)\). Condition (1) implies \(\epsilon q_\epsilon\to0\). Taking \(\eta=\sqrt{\epsilon/q_\epsilon}\) gives \(\eta/\epsilon\to\infty\), \(\eta q_\epsilon\to0\), and summable fixed-\(z\) bounds after the union over an \(\epsilon/2\)-net. When the entropy is \(O(\epsilon^{-s})\), take \(\eta=\epsilon^t\) for \(s<t<1\) and use the quantitative bound above, which still dominates the entropy. Approximation by a net graph increases the target radius by at most \(\epsilon/2\), so use the same test with radius \(2\epsilon\) to cover the full class. Borel–Cantelli for integer caps \(b\), rational \(z>0\) and increasing \(R\) proves the range conclusions; the quantitative bound passes between dyadic radii by monotonicity. Endpoints of \(I'\) can be discarded and the interior exhausted by compact \(I\). Horizontal projection and the Lipschitz graph map transfer horizontal nullity to length nullity.

A bounded \(C^{1,\alpha}\) class has \(\log N(u)=O(u^{-1/(1+\alpha)}\log(1/u))\) by piecewise-linear interpolation at spacing \(u^{1/(1+\alpha)}\) and \(u\)-quantized values. A bounded DC class with uniformly bounded variation of its derivative has \(\log N(u)=O(u^{-1/2}\log(1/u))\) by the companion's variation-based dyadic partition; addition joins nets without increasing the larger power. Use countably many intervals, norm bounds and rational exponents \(\alpha>0\), and exchange axes. At regular parameter points a nonzero coordinate derivative writes a local \(C^{1,\alpha}\) graph by inversion. The derivative-zero parameter set has length-null image by the area formula. This proves the claimed all-curve consequence without any assumption involving a derivative variation bound for the Hölder component.