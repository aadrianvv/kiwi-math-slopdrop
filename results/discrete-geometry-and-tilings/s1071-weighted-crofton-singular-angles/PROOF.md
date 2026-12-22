# Weighted Crofton reconstruction with singular tangent directions

*Research draft. Independently checked; no external peer review.*

**Original scope.** Croft–Falconer–Guy, [*Unsolved Problems in Geometry* (1991), G8, printed pp. 175–176](https://link.springer.com/book/10.1007/978-1-4612-0963-8), ask in the last clause whether a bounded weight on a rectifiable planar set is determined by the unweighted line sums of that weight. They also ask the earlier unweighted set-reconstruction question stemming from [Steinhaus (1954)](https://matwbn.icm.edu.pl/ksiazki/cm/cm3/cm311.pdf). [Richardson (1996), Theorem 2.1](https://link.springer.com/content/pdf/10.1007/BF02711131.pdf#page=3) solves the unweighted almost-everywhere question for closed connected rectifiable sets; Fast (1993/94) has a distinct reconstruction of closures for a class of sets from enhanced cross-integral data, and [Richardson (1997)](https://doi.org/10.1006/aima.1996.1640) reconstructs finite-total-absolute-curvature generalized sets (the K-set setting). Those sources are not being counted as new here. This note gives a scoped weighted theorem with a different hypothesis: the tangent-direction distribution is singular with respect to angular length. It allows arbitrary signed real weights and arbitrary disconnected rectifiable sets of bounded spatial support. The result holds more generally for signed measures on position × line direction; a smooth null measure shows why the latter unconstrained angular class cannot be included. The unrestricted weighted rectifiable question is left open.

## 1. Statement

Let \(\mu\) be a finite signed or complex Borel measure on \(\mathbb R^2\times(\mathbb R/\pi\mathbb Z)\), with compact spatial support. Assume that the angular projection \(\sigma\) of \(|\mu|\) is singular with respect to Lebesgue measure on the angle circle. For \(\theta\in\mathbb R/\pi\mathbb Z\) with a chosen lift, let \(n_\theta=(-\sin\theta,\cos\theta)\). The data are the signed measures in \(s\) with action
\[
       T_\theta\mu(\varphi)
       =\int |\sin(\theta-\alpha)|\,\varphi(n_\theta\cdot x)\,d\mu(x,\alpha).
\tag{1}
\]
Changing the lift of \(\theta\) just reverses \(s\). These data for almost every \(\theta\) determine \(\mu\), and the reconstruction below uses singular parts of successive angular derivatives.

In particular let \(E\) be a bounded countably \(1\)-rectifiable Borel set with finite \(\mathcal H^1(E)\). If the approximate tangent line direction of \(E\) pushes \(\mathcal H^1|_E\) into an angular null set, then \(\sum_{x\in E\cap L}f(x)\) for almost every line \(L\) determines any \(f\in L^\infty(\mathcal H^1|_E)\) up to length zero, and indeed determines the corresponding weighted spatial measure even without knowing \(E\). This follows by lifting \(f\,\mathcal H^1|_E\) to its tangent directions and using the coarea formula for \(x\mapsto n_\theta\cdot x\): the tangential derivative has absolute value \(|\sin(\theta-\alpha)|\). Equality between two such data sets is covered since the sum of two singular angular measures is singular. In particular exact set recovery up to length zero holds in this class, whether or not the sets are connected. Countably many directions, even a dense family, are permitted; a singular law can even have full angular support.

## 2. Recover the diagonal moments

Choose an interval \((a,a+\pi)\) of representatives with the cut giving zero \(\sigma\)-mass. For \(t\in\mathbb R\), use the \(s\)-Fourier transform of (1) with sign \(+\), denoted by \(F_t(\theta)\). Its continuous angular representative is determined by its almost-everywhere values. Put
\[
 \begin{split}
 K_t(\theta,\alpha,x)&=\sin(\theta-\alpha)e^{it n_\theta\cdot x},\\
 W_t(\theta)&=\int K_t(\theta,\alpha,x)\,d\mu(x,\alpha),\\
 V_{t,j}(\theta)&=\int_{\alpha<\theta} \partial_\theta^j K_t(\theta,\alpha,x)\,d\mu(x,\alpha)
                       \qquad(j\ge0).
 \end{split}
\]
Since \(\theta-\alpha\in(-\pi,\pi)\), the absolute sine gives \(F_t=2V_{t,0}-W_t\). The function \(W_t\) is smooth by compact spatial support, and every \(V_{t,j}\) is locally bounded. In distributions on the open angle chart,
\[
   \frac{d}{d\theta} V_{t,j}=V_{t,j+1}\,d\theta+D_{t,j},\qquad
   D_{t,j}(\psi)=\int\psi(\alpha)\,
             \partial_\theta^j K_t(\alpha,\alpha,x)\,d\mu(x,\alpha).
\tag{2}
\]
This follows by integrating the test derivative over \(\theta>\alpha\) for each fixed \((x,\alpha)\). Each \(D_{t,j}\) is a finite measure singular with respect to \(d\theta\), since it is dominated by a constant times \(\sigma\). In fact \(D_{t,0}=0\).

Starting from \(G_{t,0}=F_t\), take the distributional derivative of \(G_{t,j}\); record half of its singular part and take its absolutely continuous density as \(G_{t,j+1}\). Inductively \(G_{t,j}=2V_{t,j}-W_t^{(j)}\), so the recorded measures are precisely \(D_{t,j}\). All derivatives here are finite measures on the chart; the iterative absolute-continuous density is a bounded function, not an arbitrary distribution.

Write \(q=n_\alpha\cdot x,\ v=n_\alpha'\cdot x\), and let \(B_k(t,d\alpha)\) be the angular marginal of \(v^k e^{itq}\,d\mu(x,\alpha)\). The recorded \(D_{t,k+1}\) equals \((k+1)(it)^k B_k(t,d\alpha)\) plus terms determined by the \(B_j(t,d\alpha)\), \(j<k\), and their derivatives in \(t\). Indeed, in \(\partial_\theta^{k+1}K_t\) at \(\theta=\alpha\), exactly one derivative on the sine gives \(k+1\) times the \(k\)-th exponential derivative. Its leading \(v\)-power is \((itv)^k e^{itq}\). Any higher derivative on the sine, or any derivative of \(n\) above the first in the exponential, reduces the \(v\)-degree. The remaining factors are powers of \(q\) and are generated by \(t\) derivatives. The identities hold as finite signed measures; these derivatives in \(t\) are valid even in total variation, by bounded \(x\).

In particular \(B_0(t,d\alpha)=D_{t,1}\). Inductively divide by the leading coefficient for \(t\ne0\), and recover \(t=0\) by continuity. Thus the original data determine every \(\int g(\alpha)e^{itq}v^k\,d\mu\) for bounded measurable \(g\). On the fixed bounded range of \((q,v)\) the linear span of \(e^{itq}v^k\) is a self-conjugate point-separating algebra containing the constants, so is uniformly dense in the continuous functions. Multiplying by indicators of angular Borel sets determines the full measure in the rotated coordinates \((q,v,\alpha)\), hence \(\mu\). This proves the theorem without assuming angular atoms are isolated.

## 3. Boundary of the lifted theorem

Compact spatial support alone is not enough for arbitrary signed measures on position × direction. Take any nonzero real \(\phi\in C_c^\infty(\mathbb R^2)\), and let \(d\mu= g(x,\alpha)\,dx\,d\alpha\), where
\[
 g(x,\alpha)=\Delta\phi(x)
     -3(\partial_1^2-\partial_2^2)\phi(x)\cos(2\alpha)
     -6\partial_1\partial_2\phi(x)\sin(2\alpha).
\tag{3}
\]
The three angular integrals of the kernel \(|\sin(\theta-\alpha)|\) against \(1,\cos2\alpha,\sin2\alpha\) are \(2,-(2/3)\cos2\theta,-(2/3)\sin2\theta\). Set \(\xi=t n_\theta\). At \(t\ne0\), \(\cos2\theta=-(\xi_1^2-\xi_2^2)/|\xi|^2\), \(\sin2\theta=-2\xi_1\xi_2/|\xi|^2\). The Fourier transforms of the three spatial coefficients in (3) are \(-|\xi|^2\widehat\phi,\ 3(\xi_1^2-\xi_2^2)\widehat\phi,\ 6\xi_1\xi_2\widehat\phi\); their angular combination vanishes identically since \((\xi_1^2-\xi_2^2)^2+(2\xi_1\xi_2)^2=|\xi|^4\). It also vanishes at \(t=0\). This \(\mu\) is nonzero (its zeroth angular mode is \(\Delta\phi\)), so all its Crofton data vanish. Adding and subtracting \(g\) from a common smooth, compactly supported nonnegative spatial bump independent of \(\alpha\) and dominating \(|g|\) gives two distinct positive examples of equal mass. This is a distinction for general lifted measures only, not a counterexample for weights carried by actual rectifiable tangent graphs.
