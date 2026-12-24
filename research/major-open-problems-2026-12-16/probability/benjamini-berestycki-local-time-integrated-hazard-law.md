# An exponential deficit law for constrained Brownian local time

Use the conditioning and the infinite-horizon law \(Q\) in the companion *Brownian motion with constrained local time: full integral test and the square-root counterexample*. Suppose \(f\) is finite, nondecreasing, \(f(0)>0\),
\[
 b(s)=e^{-s/2}f(e^s)\to0,\qquad \int_0^\infty b(s)\,ds=\infty.
\]
The ratio \(f/\sqrt t\) need not be monotone. Let \(\sigma(l)\) be the smallest \(v\ge0\) for which the **right-continuous version** of \(f\) satisfies \(f(e^v)\ge l\) (so \(\sigma(l)=0\) for \(l\le f(1)\)). Then
\[
 \boxed{\quad \int_{\sigma(L_t)}^{\log t} b(v)\,dv
 \ \Longrightarrow\ \operatorname{Exponential}\big(1/\sqrt{2\pi}\big).\quad}
\tag{1}
\]
The parameter in (1) is the rate. As concrete consequences, writing \(d>0\):
* If \(f(t)\sim d\sqrt t/(\log t)^\gamma\), \(0<\gamma<1\), then
\[
 \frac{\log(f(t)/L_t)}{(\log t)^\gamma}
 \ \Longrightarrow\ \operatorname{Exponential}\big(d\sqrt{2/\pi}\big).
\tag{2}
\]
In particular the probability in the fixed-\(C>0\) clause (4) of [Benjamini–Berestycki (2011), Conjecture 2](https://www.numdam.org/item/AIHPB_2011__47_2_539_0.pdf#page=2) has limit \(e^{-C d\sqrt{2/\pi}}\), not 1.
* If \(f(t)\sim d\sqrt t/\log t\), then
\[
 2\,\frac{\log L_t}{\log t}\ \Longrightarrow\
 \operatorname{Beta}\big(d/\sqrt{2\pi},1\big).
\tag{3}
\]

[Kolb–Savov, Theorem 4 and Remarks 5–6](https://arxiv.org/pdf/1312.4131#page=10) are exact prior on the repulsion envelope in their regularity range. In particular Remark 5 already gives the separating order and rules out a fixed positive \(C\) in (4) for \(4/5<\gamma<1\); the same source's Proposition 1 gives an inverse-local-time density formula in its range. We do not count the refutation in that overlap as new. The result here is the exact integrated-hazard law with its coefficient in the entire stated Brownian class, giving (2) also below the old logarithmic restriction and the explicit critical law (3). This is one companion, not a separate ranked answer to the same numbered conjecture.

## 1. The constant-wall coefficient

Let \(\pi\) be the standard normal law and \(K^\Delta_a\) the free OU transition over length \(\Delta>0\), restricted to paths below the constant wall \(a\) for the whole interval. These kernels on \(L^2(\pi)\) have largest eigenvalue \(\exp(-\Delta\alpha(a))\), with normalized positive ground state \(h_a\) (extended by zero outside the domain). At \(a=0\), \(h=h_0=\sqrt2\,(-x)_+\) and \(\alpha(0)=1/2\), by the odd OU eigenfunction \(x\) and reflection, or the Dirichlet equation. We need
\[
 \alpha(a)=\tfrac12-\kappa a+o(a),\qquad
 \kappa=\frac1{\sqrt{2\pi}},\quad a\downarrow0.
\tag{4}
\]
Here is a variational calculation. Multiplication by \(\sqrt{\phi(x)}\), the square root of the normal density, turns the negative OU generator into \(-\tfrac12\partial_{xx}+x^2/8-\tfrac14\). Translate \(x=y+a\) to put the Dirichlet wall at the fixed endpoint 0. Its closed form on the \(L^2\)-unit sphere of \(H^1_0(-\infty,0)\cap L^2(y^2dy)\) is
\[
 q_a(u)=q_0(u)+\tfrac{a}{4}\int_{-\infty}^0 y|u(y)|^2\,dy+\tfrac{a^2}{8}.
\]
The positive normalized minimizing \(u_a\) has bounded derivative and second spatial moment for small \(a\), by testing with \(u_0\) and using \((y+a)^2\ge y^2/2-a^2\). Compactness in \(L^2\), lower semicontinuity, and uniqueness of the positive minimizer imply \(u_a\to u_0\) in \(L^2\). The uniform second spatial moment gives convergence of \(\int y|u_a|^2\) by truncation. Test \(q_a\) from above with \(u_0\) and \(q_0\) from above with \(u_a\). Since \(u_0(y)=\sqrt2\,(-y)\sqrt{\phi(y)}\) on the negative half-line, the resulting derivative is \(\tfrac14\int y|u_0|^2=\tfrac12\int_{-\infty}^0 y^3\phi(y)\,dy=-1/\sqrt{2\pi}\), proving (4).

For each fixed \(\Delta>0\), the following more elementary operator bounds will also be needed:
\[
 \|K_a^\Delta-K_0^\Delta\|_{\mathrm{HS}}\le C_\Delta a,\qquad
 \langle h,K_a^\Delta h\rangle=e^{-\Delta\alpha(a)}+O_\Delta(a^2).
\tag{5}
\]
For the first, use the same bridge comparison as in the upper-mark estimate of the core proof, now over \(\Delta\): the Brownian representation \(Z_u=e^{-u/2}(x+B_{e^u-1})\) and the event that the OU maximum is in \([0,a]\) put the Brownian bridge maximum in \([0,e^{\Delta/2}a]\). Reflection bounds this probability by \(C_\Delta a(1+|x|+|y|)\); the bound is valid at endpoints in the band because the bridge maximum CDF starts continuously at the larger endpoint. The polynomially weighted free Mehler kernel is Hilbert–Schmidt for every fixed positive \(\Delta\). By compact self-adjoint spectral perturbation, the isolated principal eigenspace of \(K_a^\Delta\) is \(O_\Delta(a)\) from that of \(K_0^\Delta\): project its unit eigenvector equation onto \(h^\perp\), on which the inverse of the displaced eigenvalue minus \(K_0^\Delta\) is uniformly bounded by the fixed gap. The nonnegative normalized eigenvectors have overlap tending to 1. Decompose \(h\) along and perpendicular to \(h_a\); the squared norm of the latter part is \(O_\Delta(a^2)\) and the cross term in its quadratic form vanishes. This gives the second assertion of (5).

## 2. A bounded-hazard moving-wall product

From the core theorem, under \(Q\) on an integer log-time window \([p,q]\) the path weight is the forward \(h\)-normalized boundary density \(g_p\) and the compatible future vector \(v_q\) times the survival indicator for \(b\) on the window; both weights tend to \(h\) in \(L^2(\pi)\) as their indices tend to infinity. Let \(w\) be a family of alternative deterministic nonnegative walls on windows with integer endpoints \(p<q\), \(p\to\infty\), such that \(e^{s/2}w(s)\) is nondecreasing within each window, \(\sup_{[p,q]}w\to0\), and \(\int_p^q w=O(1)\). The cases needed below are \(w=b\), \(w=0\), and \(w(s)=y e^{-s/2}\) with a deterministic record threshold \(y\). If \(K^w_{p,q}\) is the unnormalized OU transition keeping this wall, then
\[
 \langle g_p,K^w_{p,q}v_q\rangle
 =\exp\left(-(q-p)/2+\kappa\int_p^q w(s)\,ds+o(1)\right).
\tag{6}
\]
The error is along the given sequence of windows; no assumed bound on \(q-p\) is needed.

Here is the estimate also for jumps of \(f\). For a fixed \(\Delta=1/k\) subdivide \([p,q]\) into blocks \([u_j,u_{j+1}]\) of length \(\Delta\), and let \(w_j^-,w_j^+\) be the infimum and supremum on the respective block. Monotonicity of \(e^{s/2}w(s)\) yields
\(w_j^-\ge e^{-\Delta/2}w(u_j)\) and \(w_j^+\le e^{\Delta/2}w(u_{j+1})\).
Summing their difference telescopes the shifted grid sum, giving
\[
 \Delta\sum_j(w_j^+-w_j^-)
 \le C\Delta\int_p^q w(s)\,ds+\Delta e^{\Delta/2}w(q).
\tag{7}
\]
Indeed \(\Delta\sum_j w(u_j)\le e^{\Delta/2}\int_p^q w\), and the coefficient after telescoping is \(e^{\Delta/2}-e^{-\Delta/2}\). In particular \(\Delta\sum_j w_j^+=O(1)\).

Denote a moving-wall block operator by \(D_j\). Its positive kernel is sandwiched pointwise between \(K_{w_j^-}^\Delta\) and \(K_{w_j^+}^\Delta\), both above \(K_0^\Delta\). By (5),
\(\|D_j-K_0^\Delta\|\le C_\Delta w_j^+\). Apply the \(h\)-normalization contraction in §1 of the core theorem to \(D_j^*\) with this fixed \(\Delta\): the gap of \(K_0^\Delta\) is positive. Starting at \(g_p\to h\), the normalized forward vectors \(G_j\) satisfy
\(\sup_j\|G_j-h\|_2=o(1)\) for fixed \(\Delta\), even if the number of blocks diverges, by contraction plus the uniform \(O_\Delta(\sup w)\) error. The scalar normalization in that block is
\[
 \langle G_j,D_j h\rangle
 =\langle h,D_jh\rangle
   +O_\Delta(\|G_j-h\|_2 w_j^+),
\]
because \(\langle G_j-h,h\rangle=0\). By (4)–(5), positivity, and the two constant-wall bounds, its logarithm lies between \(-\Delta/2+\kappa\Delta w_j^\pm+o_\Delta(1)w_j^+\), using upper and lower errors of that order. As \(\sum_j w_j^+=O_\Delta(1)\), the errors sum to \(o_\Delta(1)\) for fixed mesh. The remaining terminal inner product \(\langle G_{\rm end},v_q\rangle\) tends to 1. Multiply the scalars and use (7). For every fixed \(1/k\) the error in (6) has \(\limsup\) bounded by \(C\kappa\Delta \limsup\int w\), with \(C\) independent of \(\Delta\le1\); then let \(k\to\infty\). This proves (6). In the original ratio-monotone setting the same proof can use unit blocks throughout, as the supremum-minus-infimum sum simply telescopes to at most \(w(p)\).

## 3. The record event and the limit laws

Replacing monotone \(f\) by its right limit \(f(t+)\) does not change the all-time constraints for continuous paths on any finite horizon, including its last endpoint: at each \(t>0\) the left limit of \(f\) already bounds \(B_t\) by continuity from below, and the two versions have the same left limit. The integral in (1) is also unchanged, as differences occur only at countably many jumps. We use this right-continuous version for the inverse. It is unbounded by divergence of the hazard integral. For \(l>f(1)\) the set of log times with \(f(e^v)\ge l\) is the closed upper ray starting at \(\sigma(l)\), for jumps as well as for plateaus. Thus \(\sigma(L_t)\le s=\log t\) and \(\sigma(L_t)\le m\) if and only if \(L_t\le f(e^m)\). In particular equality at a plateau does not require a strict inverse or a separate convention.

For fixed \(r>0\), let \(m=m_s(r)\) solve \(\int_m^s b(v)\,dv=r\), possible and unique for sufficiently large \(s\), since \(b\) is positive, locally bounded, and has divergent integral. Then \(m\to\infty\) and \(s-m\to\infty\), the latter since \(\sup_{v\ge m}b(v)\to0\). Put \(y=f(e^m)\). Earlier records are at most \(y\), so \(L_{e^s}\le y\) means \(Z_v\le y e^{-v/2}\) for \(v\in[m,s]\). This imposed wall is below the actual wall after \(m\), by monotonicity of \(f\), and has total integral at most \(2y e^{-m/2}=2b(m)\to0\).

For a lower bound require \(Z\le0\) on the enclosing integer window \([\lfloor m\rfloor,\lceil s\rceil]\); this ensures \(L_{e^s}\le y\), because the earlier record at \(e^{\lfloor m\rfloor}\) is already at most \(y\). For an upper bound require only the imposed wall \(y e^{-v/2}\) on \([\lceil m\rceil,\lfloor s\rfloor]\), which is contained in \([m,s]\) and nonempty eventually. On either window the actual-wall hazard is \(r+o(1)\), since at most two boundary units are added or lost and the wall supremum there tends to zero. Apply (6) to the numerator for the relevant imposed wall and the denominator for the actual wall, with the same \(g_p,v_q\). The two bounds converge to \(e^{-\kappa r}\). The event is exactly \(\{\int_{\sigma(L_t)}^s b\ge r\}\), so this proves (1). At any fixed positive time \(L_t>0\) almost surely by local absolute continuity with Brownian motion, so the logs in (2)–(3) are defined.

For (2), write \(s=\log t\), \(y=f(e^s)\exp(-a s^\gamma)\), \(a>0\). The times \(m_\pm=s-(2a\mp\varepsilon)s^\gamma\) straddle this threshold in \(f(e^{m_\pm})\) for any fixed small \(\varepsilon>0\), since
\(\log f(e^v)=v/2-\gamma\log v+\log d+o(1)\).
Their hazards to \(s\) tend to \(d(2a\mp\varepsilon)\), because \(b(v)\sim d s^{-\gamma}\) uniformly on these windows. Squeeze the event \(L_t\le y\) using (1) for the two deterministic levels, and let \(\varepsilon\downarrow0\). No inference from an exact inverse equality at a jump is needed. This gives \(\Pr(L_t\le y)\to\exp(-2a\kappa d)\) and (2).

For (3), fix \(0<a<1/2\) and set \(y=t^a\). The times \(m_\pm=(2a\pm\varepsilon)s\) straddle \(y\) for the same logarithmic reason, now with \(\gamma=1\). The hazards converge to \(d\log(1/(2a\pm\varepsilon))\). Squeezing gives \(\Pr(\log L_t/\log t\le a)\to (2a)^{d/\sqrt{2\pi}}\). The endpoints follow by monotonicity and the deterministic upper bound \(L_t\le f(t)\), yielding (3).