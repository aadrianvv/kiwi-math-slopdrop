# A translation-limit criterion for constant-coefficient elliptic coercivity

Let \(L=L(D)\) be any scalar constant-coefficient elliptic operator of order \(m\ge1\) on \(\mathbb R^d\) (its principal symbol is nonzero at all real nonzero frequencies). For any open \(\Omega\), let \({\cal F}(\Omega)\) be the closure of the translates of \(\Omega^c\) in the space of closed subsets of \(\mathbb R^d\), with the Chabauty topology. Equivalently, adjoin \(\infty\) to each closed set and use the Hausdorff topology of compact subsets of the one-point compactification. Every finite point of a limit is approached by points of the moving sets, and every compact set disjoint from a limit is eventually disjoint from the moving sets.

**Theorem.** For each \(d<p\le\infty\), the estimate
\[
 \|u\|_{L^p(\Omega)}\le C\|Lu\|_{L^p(\Omega)}
 \quad(u\in C_c^\infty(\Omega))
 \tag{1}
\]
fails if and only if some \(F\in{\cal F}(\Omega)\) admits a nonzero bounded entire solution \(Lv=0\) with
\[
 D^\beta v=0\quad\text{on }F\quad (|\beta|\le m-1).
 \tag{2}
\]
In particular the truth of (1) is independent of \(p\) throughout this range. The existence in (2) obstructs (1) also at **every** \(1\le p\le d\), but the converse cannot simply be extended to those exponents.

This addresses the high-p constant-coefficient elliptic analogue of [Maz’ya (2018), §7.8, Problem 62, pp. 31–32](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=32) for \(p>d\) (the numbered problem's displayed \(L^2\) estimate is included only in dimension one), including the explicitly requested example \(\Delta+1\). The support convention is \(C_c^\infty(\Omega)\); it is not an assertion about the usual Dirichlet operator with only a zeroth boundary trace. The other operators in the question are not covered here. Targeted searches found the classical interior elliptic estimates, and work on elliptic coercivity in other settings and on limit operators, but not this exact criterion in terms of nodal jets on arbitrary translation-limit complements. No claim of exhaustive priority is made.

## 1. Failure produces a bounded solution on a limit of the holes

We use the standard interior estimate for a constant-coefficient elliptic operator,
\(\|u\|_{W^{m,q}(B_r)}\le C_{r,R,L,q}(\|u\|_{L^q(B_R)}+\|Lu\|_{L^q(B_R)})\) for \(1<q<\infty\), \(r<R\), and the corresponding derivative bounds for homogeneous solutions by interior regularity. These are local only; no estimate on \(\partial\Omega\) is used. They follow from the usual elliptic parametrix (cut \(1/L(i\xi)\) off at low frequencies and apply the \(L^q\) multiplier estimate and localization). All original test functions are extended by zero to the whole space.

For \(p=\infty\), take a failing sequence with \(\|u_j\|_\infty=1\), \(\|Lu_j\|_\infty\to0\), and translate a point of modulus at least \(1/2\) to the origin. Pass to a Chabauty limit \(F\) of the translated complements. On fixed balls the interior estimate with any finite \(q>d\), Morrey compactness, and a diagonal subsequence give convergence in \(C^{m-1}_{\rm loc}\) to a nonzero bounded entire solution \(v\). At \(x\in F\), take nearby \(x_j\) from the translated complements. All jets of the translated test function vanish at \(x_j\), hence (2) holds.

For finite \(p>d\), a plain translation could produce a zero limit because the failing sequence can spread out. Here is a localization that produces a nonzero solution of at most polynomial growth. Normalize \(\|u_j\|_p=1\), let \(\varepsilon_j=\|Lu_j\|_p\to0\), fix an integer \(N>d\) and \(w(x)=(1+|x|)^{-N}\), and put
\[
 A_j(y)=\int w(x-y)|u_j(x)|^p dx,\quad
 B_j(y)=\int w(x-y)|Lu_j(x)|^p dx,\quad
 G_j(y)=\int_{B_1(y)}|u_j(x)|^p dx .
\]
Under the probability density \(A_j(y)/\int w\), the mean of \(B_j/A_j\) is \(\varepsilon_j^p\), and the mean of \(G_j/A_j\) is \(|B_1|/\int w>0\), by Fubini. The latter ratio is bounded by \(2^N\), so it exceeds a fixed positive constant with uniformly positive probability. Markov for the former ratio finds \(y_j\) with \(G_j/A_j\ge c>0\) and \(B_j/A_j\to0\). Now set \(v_j(x)=u_j(x+y_j)/A_j(y_j)^{1/p}\). Its unit-ball \(L^p\) mass is bounded below; its \(p\)-th power mass on \(B_R\) is \(\le(1+R)^N\), and the \(p\)-th power \(L^p(B_R)\) norm of \(Lv_j\) tends to zero for each fixed \(R\). The same compactness argument, this time with \(q=p\), gives a nonzero entire solution \(v\) vanishing to the indicated jet order on a complement limit \(F\). Its local \(L^p\) growth bound gives polynomial pointwise growth by a unit-ball homogeneous interior estimate.

For each integer \(s\ge1\) choose \(x_s\) maximizing \(|v(x)|e^{-|x|/s}\); the maximum exists and is positive. Then
\[
 \left|\frac{v(x_s+x)}{v(x_s)}\right|\le e^{|x|/s}.
\]
Use local compactness once more and take a limit of \(F-x_s\). The resulting entire solution is bounded by one and equals one at the origin, and its jets still vanish on the limiting closed set. This set belongs to \({\cal F}(\Omega)\): translation acts continuously on closed sets in the indicated topology, and the orbit closure is closed and translation invariant. This gives the bounded solution required in the theorem.

## 2. Logarithmic cutting around a limiting hole set

Suppose that \(v,F\) satisfy (2) and \(v\) is nonzero and bounded. Let \(\chi_R\) equal one on \(B_R\), supported in \(B_{2R}\), with derivatives bounded by the appropriate powers \(R^{-|\beta|}\). If \(p<\infty\) choose arbitrarily large radii \(R\) with \(\|v\|_{L^p(B_{4R})}\le C\|v\|_{L^p(B_R)}\), for fixed \(C>4^{d/p}\). Such radii exist since otherwise iteration contradicts the polynomial volume bound for bounded \(v\). For \(p=\infty\) the same holds eventually, since the ball sup increases to a positive finite limit. Unit-scale homogeneous interior estimates, summed over a cover with bounded overlap, bound the lower-order derivative norms on \(B_{2R}\) by \(C'\|v\|_{L^p(B_{4R})}\). The product rule and \(Lv=0\) therefore give
\[
 \|L(\chi_R v)\|_p\le\frac{C'}R\|v\|_{L^p(B_{4R})}
                 \le\frac{C''}R\|\chi_R v\|_p.
 \tag{3}
\]

Fix one such \(R\) and put \(v_R=\chi_R v\). If \(F\ne\varnothing\), let \(\delta\) be regularized distance to \(F\) off \(F\), with \(\delta\asymp {\rm dist}(\cdot,F)\) and \(|D^\alpha\delta|\lesssim_\alpha\delta^{1-|\alpha|}\). For example, a smooth partition of unity over Whitney cubes weighted by their side lengths gives these estimates directly, using bounded overlap and comparability of neighboring side lengths. A smooth step \(H\), zero below zero and one above one, gives
\[
 \eta_\epsilon(x)=H\left(\frac{\log\delta(x)-\log\epsilon}{|\log\epsilon|}\right)
\]
off \(F\), and set it to zero near \(F\). It vanishes when \(\delta\le\epsilon\), tends to one at every \(x\notin F\), and its derivatives of orders \(a=1,\ldots,m\) are \(O(|\log\epsilon|^{-1}\delta^{-a})\), supported in \(\epsilon\le\delta\le1\). This is the chain rule using the regularized distance estimates. By Taylor's theorem at a nearest point of \(F\), the vanishing jets give \(|D^\beta v_R|\le C_R\delta^{m-|\beta|}\) there for \(|\beta|<m\). Thus every cutoff commutator term in \(L(\eta_\epsilon v_R)-\eta_\epsilon L v_R\) is uniformly \(O_R(|\log\epsilon|^{-1})\) on a fixed compact set. These errors tend to zero in every \(L^p\). Also \(\|\eta_\epsilon v_R\|_p\to\|v_R\|_p\) by dominated convergence for finite \(p\), and by testing points where \(v_R\) is near its nonzero supremum for \(p=\infty\), since \(v_R=0\) on \(F\). When \(F=\varnothing\), take the cutoff identically one.

For each selected \(R\), first take \(\epsilon\) small enough that the cutoff retains (3) with error at most \(\|v_R\|_p/R\). Its support is compact and disjoint from \(F\), hence disjoint from sufficiently late translated actual complements. Translating this compactly supported test function back into \(\Omega\) does not change either norm, since \(L\) has constant coefficients. Send \(R\) to infinity along the selected radii. This contradicts (1), completing the criterion and the obstruction at all exponents.

## 3. Two sharp distinctions for the Helmholtz example

**Bounded geometric inradius is insufficient.** For \(d\ge2\) take \(L=\Delta+1\), \(v(x)=\sin(x_1/\sqrt2)\sin(x_2/\sqrt2)\). The common zero set of \(v,\nabla v\) contains \(F=(\pi\sqrt2\,\mathbb Z)^2\times\mathbb R^{d-2}\), and \(Lv=0\). Thus the domain with that complement has bounded ordinary inradius but fails coercivity for every \(p\).

**The high-\(p\) jet criterion does not apply unchanged at low \(p\).** Take instead \(F=\pi\mathbb Z\times\delta\mathbb Z^{d-1}\), \(d\ge2\), for sufficiently small \(\delta>0\), and \(L=\Delta+1\). The domain with this complement satisfies (1) exactly for \(p>d\).

To verify the high-exponent assertion, all its complement limits are translates of the lattice \(F\), so translate a purported \(v\) back. The tangential traces \(f=v(0,\cdot)\) and \(g=\partial_1v(0,\cdot)\) of a bounded Helmholtz solution are reproduced by convolution with a fixed Schwartz kernel \(\rho\) whose tangential Fourier transform equals one near the unit ball. Indeed \(\widehat v\) is supported on the unit sphere by \(Lv=0\), so convolution in the tangential coordinates fixes both \(v\) and its normal derivative distributionally and thus pointwise. For either trace \(h=f,g\), this gives \(\|\nabla h\|_\infty\le\|\nabla\rho\|_1\|h\|_\infty\). Conditions (2) force each trace to vanish at every point of the tangential \(\delta\)-lattice; with \(\delta\sqrt{d-1}\,\|\nabla\rho\|_1<1\), evaluating against a nearest lattice point forces the whole trace to vanish. The Helmholtz equation then gives all normal derivatives zero on the plane, recursively. Elliptic analyticity gives \(v=0\), a contradiction.

For \(p\le d\), start with \(v(x)=\sin x_1\), which vanishes to first order at the lattice. Use a large cutoff as in (3). At each of its finitely many nearby lattice points, remove a small ball with a smooth plateau \(\phi_r\) at scale \(r\). On the fixed large cutoff domain, \(v_R=O(r)\) in such a ball and \(\nabla v_R=O(1)\), so the \(L^p\)-norm of the commutator with \(\phi_r\) is \(O(r^{d/p-1})\). This tends to zero for \(p<d\). At \(p=d\ge2\), use averages \(\ell^{-1}\sum_{j=1}^\ell \phi_{4^{-j}r}\) of nested plateaus. The derivative terms have disjoint annular supports, so their \(L^p\)-norm is \(O(\ell^{1/p-1})\to0\); the plateau itself tends to zero almost everywhere. Choose the finitely many point neighborhoods disjoint. The resulting functions have compact support in the punctured domain and, for fixed large \(R\), approach \(v_R\) in \(L^p\) with commutator error arbitrarily small. Sending \(R\) to infinity in (3) proves the failure. Thus replacing (2) by the same full-jet condition at \(p\le d\) would give an incorrect characterization.
