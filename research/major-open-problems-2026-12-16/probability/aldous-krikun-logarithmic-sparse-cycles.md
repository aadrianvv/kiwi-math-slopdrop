# Aldous–Krikun Open Problem 5: the logarithmic scale for sparse Euclidean cycles

Let \(d\ge2\), and let \(Q_n=[0,n^{1/d}]^d\). Sample either \(n\) independent uniform points in \(Q_n\), as in Aldous–Krikun, or a rate-one Poisson process restricted to \(Q_n\). For \(m\ge3\), let \(L(n,m)\) be the least Euclidean length of a cycle through exactly \(m\) distinct sampled points, with value \(+\infty\) if there are too few points. Write \(c_*=c(0+)>0\) for their constant.

**Theorem.** If \(m_n/\log n\to\infty\) and \(m_n/n\to0\), then \(L(n,m_n)/m_n\to c_*\) almost surely under any common coupling of the samples (in particular, in probability). In either model, for every fixed \(0<a<c_*\), the largest cardinality of a cycle of mean edge length at most \(a\) is between \(b_a\log n\) and \(B_a\log n\) with probability tending to one, for positive finite constants \(b_a,B_a\). If \(3\le m_n=o(\log n)\), then \(L(n,m_n)/m_n\to0\) in probability. The order statement at subcritical costs does not assert a crossover constant at \(m\asymp\log n\).

**Original scope and imported results.** [Aldous–Krikun, *Percolating paths through random points*, ALEA 1 (2006), pp. 89–109](https://alea.impa.br/articles/v1/01-05.pdf), Open Problem 5, p. 92 ([readable arXiv source, p. 6](https://arxiv.org/pdf/math/0509492#page=6)), asks the fixed-\(n\)-sample conclusion in probability under the stronger assumption \(m_n/\log^\alpha n\to\infty\) for every fixed \(\alpha\), and separately asks for a polylogarithmic subcritical maximum in the Poisson model. We use their Theorem 2.1(a),(b),(e) ([published p. 91](https://alea.impa.br/articles/v1/01-05.pdf#page=3), [readable arXiv p. 4](https://arxiv.org/pdf/math/0509492#page=4)): positive-density limits \(L(n,\lceil\delta n\rceil)/(\delta n)\to c(\delta)\) in probability, \(c(\delta)\downarrow c_*>0\) as \(\delta\downarrow0\), and the rooted free-endpoint limit \(T_k/k\to c_*\) in probability, where \(T_k\) is the best length starting at a fixed origin and visiting \(k\) distinct points of a rate-one whole-space Poisson process. Integer roundings are immaterial in what follows; use the same floor or ceiling as in that theorem. We also use their deterministic Lemma 3.1(a): any \(m\) points of a cube of side \(s\) have a tour of length at most \(D_d s m^{1-1/d}\). Searches by original title, root limit, exact problem number, logarithmic subcritical cycle size, and Talagrand plus original authors located no matching later proof; this is not a novelty certification. No assertion is made about their variance or strict-monotonicity problems.

## 1. A rooted exponential lower tail from a weak law

Write \(T_k^\lambda\) for the rooted length at Poisson intensity \(\lambda>0\), and \(a_\lambda=\lambda^{-1/d}c_*\). Scaling gives \(T_k^\lambda/k\to a_\lambda\) in probability. For every \(0<a<a_\lambda\) there are constants \(K,\gamma>0\) such that
\[
\Pr(T_k^\lambda\le ak)\le 2e^{-\gamma k}\qquad(k\ge K).
\tag{1}
\]
Indeed choose \(0<\epsilon<1\) with \(a/(1-\epsilon)<a_\lambda\), put \(r=\lfloor(1-\epsilon)k\rfloor\), and let \(M\) be the largest number of points on an origin-started path of length at most \(ak\). Only points in \(B(0,ak)\) can occur. The event \(M>r\) is \(T_{r+1}^\lambda\le ak\) by shortcutting. Its probability tends to zero by the weak law at \(r+1\).

For fixed \(k\), partition this bounded ball into finitely many Borel cells of maximum volume \(h\). As independent product coordinates, retain the unique Poisson point if a cell has exactly one point, and put an empty symbol otherwise. Let \(M_h\) be the path count in the retained subset. Then \(\Pr(M_h\le r)\ge1/2\) for sufficiently large \(k\), for every \(h\). Talagrand's convex-distance inequality ([1995, Theorem 4.1.1](https://www.numdam.org/item/PMIHES_1995__81__73_0.pdf#page=53)) states
\[
 \Pr(A)\Pr(d_T(X,A)\ge u)\le e^{-u^2/4},\qquad
 d_T(x,A)=\sup_{\|\omega\|_2\le1}\inf_{y\in A}
                     \sum_i\omega_i1_{\{x_i\ne y_i\}} .
\]
Here \(A=\{M_h\le r\}\). A configuration with \(M_h\ge k\) has a witness on \(k\) different coordinates. If at most \(k-r-1\) of these coordinates disagree with a second configuration, the latter still contains at least \(r+1\) witness points. Visiting those in their original order and shortcutting skipped points never costs more. Thus every \(y\in A\) differs at \(k-r\) or more witness coordinates; assign weight \(1/\sqrt{k}\) on the witness and zero elsewhere. Consequently
\[
 \Pr(M_h\ge k)\le 2\exp\bigl(-(k-r)^2/(4k)\bigr)
               \le 2e^{-\epsilon^2 k/4}.
\]
For fixed \(k\) the probability any cell held two or more points is at most \(\frac12\lambda^2 h\,|B(0,ak)|\), which tends to zero. Letting \(h\downarrow0\) proves (1) without a quantitative assumption on the speed of the original weak law.

## 2. Uniform subcritical upper bound in the box

Fix \(0<a<c_*\) and choose \(\lambda_+>1\) close enough to one that \(a<a_{\lambda_+}\). Choose \(a<b<a_{\lambda_+}\). For a rate-\(\lambda_+\) Poisson process in \(Q_n\), if a length-\(\le ak\) cycle on \(k\) vertices exists, any of its vertices roots a path through \(k-1\) other sample points of length at most \(ak\), by opening the cycle. For large \(k\), \(ak\le b(k-1)\). Apply the Poisson insertion (Mecke) formula to the expected count of candidate roots \(x\) possessing such a path: remove \(x\) from its environment, then relax the other points from \(Q_n\) to a Poisson process on all of \(\mathbb R^d\), translated by \(-x\). By (1) this expected count is at most \(2\lambda_+n e^{-\gamma(k-1)}\). A union over \(k\ge m\) gives \(C n e^{-\gamma m}\) for the probability of any subcritical cycle of size at least \(m\).

This estimate applies to the rate-one Poisson model by thinning. For the fixed-count model, take an iid uniform sequence in \(Q_n\) and an independent \(N_+\sim\operatorname{Pois}(\lambda_+n)\). Its first \(N_+\) points realize the larger process; this process contains the first \(n\) points except with probability \(e^{-\Omega(n)}\). Thus in both models the upper bound is \(C n e^{-\gamma m}+e^{-\Omega(n)}\). Take \(m=B_a\log n\) for the upper size statement; for every \(m_n\gg\log n\) the bound is summable in \(n\).

## 3. Cheap cycles above \(c_*\), with summably small failure

Fix \(a>c_*\). Work first with any fixed intensity \(\lambda_-<1\) sufficiently close to one that \(a_{\lambda_-}<a\). Choose \(a_{\lambda_-}<b<a\), and a fixed \(\delta\in(0,1)\) with \(\lambda_-^{-1/d}c(\delta)<b\). In a Poisson cube of side \(s\), retain the first
\[
    N=\lfloor(1-\eta)\lambda_-s^d\rfloor
\]
points in an independent uniform ordering if at least \(N\) are available. Fix \(\eta>0\) small enough that \(\big((1-\eta)\lambda_-\big)^{-1/d}c(\delta)<b\), and put \(r=\lceil\delta N\rceil\). As \(s\to\infty\), the probability of at least \(N\) points tends to one. Conditional on that event the retained points are iid uniform. Rescale the fixed-\(N\) theorem from side \(N^{1/d}\) to side \(s\); it gives a cycle through \(r\) points of length at most \(br\) with probability tending to one. Thus, for sufficiently large *fixed* \(s\), each such cube is good with probability at least \(9/10\), where good means it contains one such cycle. Also \(s/r\to0\) as \(s\to\infty\) since \(d\ge2\).

The ordinary serpentine order of a rectangular lattice of cubes is a face-adjacent order; construct it inductively by alternating the direction of the order across successive layers. Use the first \(B=2\lceil m/r\rceil\) cells of the side-\(s\) cube grid in \(Q_n\). Such a prefix exists for all large \(n\) whenever \(m=o(n)\), since there are \(\lfloor n^{1/d}/s\rfloor^d\) cells and \(r,s\) are fixed. Independent goodness indicators and a binomial Chernoff bound ensure at least \(\lceil m/r\rceil\) good cells except with probability \(e^{-\Omega(B)}\). Take cycles in exactly that many good cells. Join them by a walk along cell centers in the prefix, back along the same center path, with two connector edges between each chosen center and one of its cycle points. The traverse of centers costs at most \(2sB\), and the connector edges at most \(2\sqrt d\,sB\). Shortcut all auxiliary centers and duplicate visits, and then shortcut surplus points to get exactly \(m\) distinct points. Its length is at most
\[
     br\lceil m/r\rceil +(2+2\sqrt d)s B
     \le b(m+r)+4(1+\sqrt d)s(m/r+1).
\]
Choose the fixed \(s\) large enough that \(4(1+\sqrt d)s/r<a-b\) (with strict slack); the bound is \(\le am\) for all sufficiently large \(m\). The failure bound is \(e^{-\gamma' m}\) with a fixed \(\gamma'>0\).

Use Poisson inclusion in the reverse direction from §2, now with an independent \(\operatorname{Pois}(\lambda_- n)\) count and the first members of the same iid sequence. The small process is included in the \(n\)-point model except with probability \(e^{-\Omega(n)}\); it is included in the rate-one Poisson model via superposition. Since \(m_n\gg\log n\), the bounds here and in §2 are summable. Apply Borel–Cantelli to a countable sequence of fixed costs tending to \(c_*\) from above and below. No independence across \(n\) is needed.

## 4. Matching logarithmic lower bound below \(c_*\)

In fact for every \(a>0\) the following construction yields a size \(b_a\log n\) cycle of cost at most \(a\) with high probability. Choose \(0<\theta\le1\) small enough that \(D_d\theta^{1/d}<a\), and pack disjoint cubes of volume \(\theta m\) into \(Q_n\), at least \(\Omega(n/m)\) cubes if \(m=o(n)\). Use Poisson intensity \(1/2\), which can be included in either model as above. In each cube the independent probability of exactly \(m\) points is
\[
  e^{-\beta m}(\beta m)^m/m!\ \ge\
  e^{-(\beta-\log\beta)m},\qquad \beta=\theta/2 .
\]
On this event the deterministic tour bound gives length at most \(D_d\theta^{1/d}m<am\). The probability that no such cube exists is at most \(\exp[-C(n/m)e^{-(\beta-\log\beta)m}]\), plus the exponentially small binomial coupling error where applicable. For \(m=\lfloor b_a\log n\rfloor\) with \(b_a>0\) sufficiently small this tends to zero, proving the lower size statement. For any \(3\le m=o(\log n)\) it also tends to zero for every fixed \(a>0\), proving the last claim.
