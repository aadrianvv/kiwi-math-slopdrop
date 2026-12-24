# Exact tree explosion by convexifying both growth and lower tails

*Research draft. Independently checked; no external peer review.*

Give an infinite spherically symmetric locally finite rooted tree independent edge weights with a common distribution function \(G\). Assume \(G(0)=0\), \(G(x)>0\) for \(x>0\), and \(G\) is continuous and strictly increasing near zero. The only lower-tail comparison imposed is
\[
           \liminf_{x\downarrow0}\log[G(cx)/G(x)]>0
                    \quad\text{for some }c>1.                        \tag{L}
\]
Let \(f_i\) be the number of children of every vertex at depth \(i-1\), \(M_n\) the minimum total weight from the root to level \(n\), and \(H(n)=\sum_{i\le n}\log f_i\). As in Pemantle–Peres, let \(\widetilde H\) be the lower convex envelope of \((n,H(n))\), with \(H(0)=0\), and write \(\widetilde f_i=\exp(\widetilde H(i)-\widetilde H(i-1))\). In addition let
\[
       \varphi(x)=-\log G(x),\qquad
       F(x)=\text{greatest convex minorant of }\varphi\text{ on }(0,\infty),
       \qquad b(q)=F^{-1}(\log q)\quad(q\text{ large}).
\]

**Theorem.** If \(\widetilde f_i\) is bounded there is no explosion. Otherwise, almost surely,
\[
           M_\infty<\infty\quad\Longleftrightarrow\quad
                      \sum_i b(\widetilde f_i)<\infty.                \tag{1}
\]
Here and below series and normalizations start at any sufficiently late level, so no finite unary stem introduces a spurious infinite quantile. In the divergent case the \(\limsup\) of \(M_n/\sum_{i\le n}b(\widetilde f_i)\) lies between a positive law-dependent constant and one. If \(G\) is rapidly varying at zero, that is, \(G(cx)/G(x)\to\infty\) for every \(c>1\), the \(\limsup\) is exactly **one**; for nondecreasing \(f_i\) it is a limit.

**Exact consequence for the distribution question.** In the whole class (L), including **every** rapid \(G\) in the stated regularity convention, the equivalence in Amini–Devroye–Griffiths–Olver Question 1.5 for **all** nondecreasing degree sequences holds if and only if
\[
             \sup_{\text{large integers }d}
                      \frac{G^{-1}(1/d)}{b(d)}<\infty .                \tag{2}
\]
A lower-tail convex \(-\log G\) or a \(-\log G\) regularly varying with negative index satisfies (2) with ratio tending to one. Smooth rapid laws violating (2) exist. No classification outside (L) is asserted.

**Prior and scope.** [Pemantle–Peres (1994), Theorems 3–4, Proposition 7 and question (12)](https://arxiv.org/pdf/math/0404044#page=20) establish the growth convexification and the sharp exponential/power-law cases. [Amini–Devroye–Griffiths–Olver, Question 1.5, Theorems 1.7 and 1.9](https://arxiv.org/pdf/1411.4426#page=5) settle the raw-quantile criterion under two-sided control near zero and give counterexamples for some mixed ratios; they leave the general distribution question open. Their lower control is (L), but their upper control is not assumed here. The new ingredient is the additional convexification on the **weight law** and the exact way to realize its affine chords by deterministic level thresholds. The original growth comparison and the independent tree-percolation test are prior.

## 1. The convexified lower tail and its contacts

The minorant \(F\) is the supremum of all affine minorants, and is finite convex, continuous on \((0,\infty)\), with \(0\le F\le\varphi\). It tends to zero at infinity. It tends to \(+\infty\) at zero: for each \(A>0\) choose \(r>0\) so \(\varphi(r)\ge A\); the convex function \(A(1-x/r)_+\) is then a minorant. Any finite convex minorant is the supremum of its support lines, so it is bounded by the stated supremum. Convexity, nonnegativity and the limit zero at infinity imply \(F\) is decreasing, and strictly so wherever it is positive (an equal pair of positive values would force all later slopes nonnegative). Thus \(b(q)\) exists uniquely for all large \(q\), decreases, and tends to zero.

In the neighborhood where \(\varphi\) is continuous, every open component of \(F<\varphi\) is affine for \(F\). Indeed, near any point of a positive gap, take a small closed interval inside the gap on which the oscillation of \(F\) is smaller than the minimum gap. Replacing \(F\) there by its chord preserves convexity (the chord slope lies between the external slopes), stays under \(\varphi\), and would strictly raise \(F\) unless it was affine there. The local affine pieces agree on each connected gap. There are contacts accumulating at zero, for otherwise one gap would extend to zero with a finite affine function, contrary to divergence of \(F\). Fix a small contact \(t_0\) in the continuity neighborhood; every gap component in \((0,t_0)\) has **two** contact endpoints \(0<L<U\le t_0\), its left endpoint positive by the same divergence argument. Their intervals are pairwise disjoint.

Put \(s(x)=-F'_+(x)>0\) for sufficiently small \(x\), using the right derivative. At a contact \(x\), convexity and \(F(cx)\le\varphi(cx)\) give
\[
              x s(x)\ge\frac{F(x)-F(cx)}{c-1}
                      \ge\frac{\varphi(x)-\varphi(cx)}{c-1}.
\]
Inside a gap \((L,U)\), \(s(x)=s(L)\) and \(xs(x)\ge Ls(L)\). Since such \(L\le x\), (L) implies \(x s(x)\ge m>0\) for all sufficiently small \(x\), with \(x s(x)\to\infty\) in the rapid case. These bounds imply, for each fixed \(c'>1\), a strictly positive eventual lower bound for \(F(x)-F(c'x)\), since this difference is at least \((c'-1)x s(c'x)\). In the rapid case the difference tends to infinity. In particular
\[
                        b(\lfloor q\rfloor)/b(q)\longrightarrow1 .
                                                                    \tag{3}
\]
Indeed \(F(b(q))-F((1+\epsilon)b(q))\) eventually exceeds \(\log q-\log\lfloor q\rfloor\) for any \(\epsilon>0\).

## 2. Lower bound, including growth contact times

For large \(q\) put \(a=b(q)\). The support line to \(F\) at \(a\) lies below \(\varphi\) globally. With \(s=s(a)\) and \(\lambda=(1+\epsilon)s\), integration by parts gives
\[
            q\mathbb E e^{-\lambda X}
              \le \frac{1+\epsilon}{\epsilon}\,e^{-s a}.              \tag{4}
\]
Use any fixed sufficiently large \(\epsilon\) in class (L), so \(\log((1+\epsilon)/\epsilon)<m/2\). Then \(\log[q\mathbb E e^{-\lambda X}]\le -\theta\lambda a\) for some fixed \(\theta>0\), and \(\lambda a\) is bounded below. In the rapid case choose \(\epsilon\) small and then \(q\) large; the corresponding \(\theta\) can be arbitrarily close to one, since \(s a\to\infty\). In either case \(\lambda\) is a nondecreasing function of \(q\).

If \(\widetilde f_i\) is bounded, some infinite sequence of depths has \(H(n)/n\) bounded: otherwise every function \(\max(0,Ln-B_L)\) with finite suitable \(B_L\) would give a convex minorant and the limiting envelope slope would be infinite. At a bounded-growth subsequence choose \(\lambda\) large enough, using \(G(0)=0\), that \(\Pr(M_n\le T)\le e^{\lambda T}|T_n|(\mathbb E e^{-\lambda X})^n\) is summable for every fixed \(T\). This proves nonexplosion in that case.

Otherwise \(\widetilde f_i\to\infty\) and \(H(n)/n\to\infty\). There are envelope contact depths \(n_j\to\infty\); between successive contacts the envelope is linear. For example, from a contact choose the last point attaining the smallest forward slope, which exists by superlinear growth. Set \(a_i=b(\widetilde f_i)\) and \(\lambda_i=(1+\epsilon)s(a_i)\), with any finite positive initial assignments preserving monotonicity and constancy on contact blocks. At a contact depth \(n_j\), \(\prod_{i\le n_j} f_i/\widetilde f_i=1\). For \(S^*(v)=\sum_{i\le |v|}\lambda_i X_i(v)\), (4) consequently gives
\[
        \mathbb E\sum_{|v|=n_j}e^{-S^*(v)}
                   \le C\exp[-\theta\sum_{i\le n_j}\lambda_i a_i].
\]
The finite initial factors enter \(C\). The first-moment bound implies that eventually at every contact every prefix satisfies \(S^*(v)\ge\theta'\sum_{i\le n_j}\lambda_i a_i\), for any fixed \(0<\theta'<\theta\), by Borel–Cantelli and the lower bound on \(\lambda_i a_i\). Abel summation when undoing the weights uses \(1/\lambda_i-1/\lambda_{i+1}\), which is nonnegative and vanishes off contact depths. Therefore
\[
                 M_{n_j}\ge\theta'\sum_{i\le n_j}a_i-O(1),
\]
with only finitely many early deficits. This proves nonexplosion and the required lower bound on the \(\limsup\) in the divergent case. If the original degrees are nondecreasing, the same first moment works at every depth and the bound is on the \(\liminf\). Only the level counts are used in this lower argument.

## 3. Rounding affine chords into an independent surviving ray

First take nondecreasing \(f_i\to\infty\) and \(a_i=b(f_i)\), and fix any \(\eta>0\). For all late levels let \(z_i=(1+\eta)a_i<t_0\). The desired continuous thresholds \(z_i\) decrease, and their convexified surplus \(\ell_i=\log f_i-F(z_i)=F(a_i)-F(z_i)\) is bounded below by a fixed positive number eventually (in the rapid case it diverges). We construct deterministic actual thresholds \(x_i\).

If \(z_i\) is a contact, set \(x_i=z_i\). For each gap \((L,U)\) of the minorant, consider its consecutive run of visited \(z_i\)'s (ignore unvisited pieces; monotonicity excludes a return). Write \(\alpha_i=(z_i-L)/(U-L)\). Let \(e_i\) be the difference of the ceilings of the cumulative \(\alpha\)'s through \(i\) and through \(i-1\), starting with zero at the beginning of this run. Set \(x_i=L+(U-L)e_i\). Thus \(e_i\in\{0,1\}\) and for every prefix of the run the cumulative excess of actual threshold over desired threshold lies in \([0,U-L)\). The two endpoints are contacts. If \(-s\) is the affine slope on the piece, at each of its indices
\[
         \log[f_iG(x_i)]=\ell_i+s(x_i-z_i).
\]
Thus on each complete or incomplete run the cumulative excess in log offspring means is nonnegative. At any repeated contact there is zero excess, regardless of how often it is used. Because the gaps are disjoint, the sum of their widths is at most \(t_0\), including arbitrary unequal widths. Therefore, uniformly in the level cut \(n\) after initial assignments,
\[
            \sum_{i\le n} x_i\le (1+\eta)\sum_{i\le n}a_i+O(1),
       \qquad
            \log\prod_{i\le n} f_iG(x_i)\ge \sum_{i\le n}\ell_i-O(1).
                                                                    \tag{5}
\]
Repeated endpoint values need no rounding; the ceiling identities are prefix identities even for an indefinitely continued run. In this unbounded degree regime each strictly positive gap is in fact visited only finitely often.

Independently retain edges at level \(i\) if their weights are at most \(x_i\), with \(p_i=G(x_i)\). Early thresholds can be fixed positive with \(p_i>0\). On the spherical tree the equal ray measure minimizes the independent-percolation energy by levelwise Cauchy–Schwarz. With \(K_n=(\prod_{i\le n}p_i)^{-1}\), its energy is \(1+\sum_{n\ge1}(K_n-K_{n-1})/|T_n|\), so by [Lyons's tree percolation criterion, Theorem 2.1](https://rdlyons.pages.iu.edu/pdf/rwcpt-pub.pdf#page=5) survival iff this energy is finite. Since the late \(p_i\le G(t_0)<1\), it is equivalent to \(\sum_n (\prod_{i\le n} f_i p_i)^{-1}<\infty\). This holds by the linear log-population lower bound in (5), even though individual stages may have mean less than one. Thus there is positive probability of an infinite retained ray; the event of a ray satisfying the deterministic edge thresholds eventually is a tail event, hence has probability one. Its path cost is bounded by the first inequality of (5) plus a finite initial cost.

For arbitrary \(f_i\) with \(\widetilde f_i\to\infty\), use the reference tree with nondecreasing degrees \(\lfloor\widetilde f_i\rfloor\). Its boundary-threshold events at any finite depth are dominated by those of the original tree by [Pemantle–Peres Theorem 1](https://arxiv.org/pdf/math/0404044#page=3), since the latter has at least as many vertices on every level. Transfer positive probability of the same eventually-retained ray by decreasing prefix events and local finiteness, and apply the tail zero-one law. Equation (3) compares the reference quantile sum with the \(b(\widetilde f_i)\) sum; if it diverges their ratio tends to one, and summability is equivalent. Let \(\eta\downarrow0\) to prove the upper bound one and complete (1), including the exact rapid limit claims.

## 4. Which lower-controlled laws have the raw-quantile criterion?

Write \(a(d)=G^{-1}(1/d)\). For large \(d\), \(b(d)\le a(d)\) since \(F\le\varphi\). If the integer ratio in (2) is bounded, the two tails are summable for exactly the same nondecreasing \(f_i\). Conversely if it is unbounded, choose increasing **integers** \(d_j\) with \(a(d_j)\le1\) and \(b(d_j)\le2^{-j}a(d_j)\), and use constant degree \(d_j\) on a block of length \(\lceil1/a(d_j)\rceil\). Each block contributes at least one to the raw quantile series, and at most \(2^{1-j}\) to the convexified series. By (1) the tree is explosive, so the raw criterion fails. A bounded nondecreasing degree sequence has neither a finite raw series nor explosion, and does not change this iff assertion.

If \(\varphi\) is convex near zero, its support line at every sufficiently small \(x\) already lies globally under \(\varphi\). Indeed its slope magnitude \(s_\varphi(x)\) tends to infinity by (L), and \(\varphi(x)/s_\varphi(x)\to0\): for any small fixed \(r>x\), \(\varphi(x)\le\varphi(r)+r s_\varphi(x)\), then let \(r\downarrow0\). Hence the support line becomes nonpositive by the end of the convex neighborhood. In this case \(F=\varphi\) near zero. If instead \(\varphi\) is regularly varying of index \(-\beta<0\), use affine minorants
\[
        L_a(t)=\varphi(a)\big(1+\beta-\epsilon-\beta t/a\big).
\]
For \(t/a\) in a fixed compact subinterval of \((0,\infty)\), \(L_a(t)\le\varphi(t)\) for small \(a\) by uniform regular variation and the tangent inequality for \(v^{-\beta}\) at \(v=1\). For \(t/a\) small use monotonicity and a fixed small ratio at which \(\varphi(t)/\varphi(a)>1+\beta\); for \(t/a\) large the line is nonpositive. Thus \(F(a)\ge(1-\epsilon)\varphi(a)\), and \(F\sim\varphi\). Regular variation then gives \(b(d)\sim a(d)\) by testing \((1-\eta)a(d)\) for every \(\eta>0\).

For an explicit rapid law outside (2), put \(T_j=10j^2\), \(x_j=e^{-T_j}\), \(\Delta_j=(T_j+j\log2)^2-T_j^2\), \(R_j=2^{j+4}(\Delta_j+10)\). Choose a smooth nondecreasing ramp \(\psi=0\) on \((-\infty,-\log2]\), \(\psi=1\) on \([0,\infty)\), and for \(t\ge1\) set
\[
                H_0(t)=t^2+\sum_j R_j\psi(t-T_j),
                         \qquad G(e^{-t})=e^{-H_0(t)} .
\]
Extend continuously and strictly increasingly outside that neighborhood, with limit one at infinity. The sum is locally finite and the baseline \(t^2\) makes the law rapid, with smooth positive density for sufficiently small \(x>0\). Write \(y_j=2^{-j}x_j\). The two contact *test points* \(y_j,2x_j\) (not assumed to be actual contacts) satisfy \(\varphi(y_j)=H_0(T_j)+\Delta_j\) and \(\varphi(2x_j)\le H_0(T_j)-R_j\), because the ramps are separated. Their chord at \(2y_j\) assigns weight \(y_j/(2x_j-y_j)\ge2^{-j-1}\) to the right endpoint. By convexity and \(F\le\varphi\),
\[
             F(2y_j)\le H_0(T_j)+\Delta_j-2^{-j-1}R_j
                        \le H_0(T_j)-80 .
\]
For the integer \(d_j=\lfloor(2G(x_j))^{-1}\rfloor\) we have \(\log d_j\ge H_0(T_j)-\log4\), \(a(d_j)>x_j\), and \(b(d_j)\le2y_j\). Thus the ratio is at least \(2^{j-1}\). The explicit block construction above gives an explosive tree that is not \(G\)-small for this rapid law. It is not in the counterexample hypotheses of Amini–Devroye–Griffiths–Olver Theorem 1.9, because both comparison ratios diverge for every fixed scale factor greater than one.

