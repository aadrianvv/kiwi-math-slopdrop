# The spectral gap alone does not give a uniform Markov-chain Berry–Esseen bound

**Research manuscript; independently checked within the project.** [Aldous–Fill, Chapter 4 (1994), Open Problem 4.30](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch4.S4.html), asks for a chain-uniform normal approximation to a stationary continuous-time additive functional, normalized by its asymptotic standard deviation, depending only on \(\|g\|_\infty\) and \(t/\tau_2\) when \(\pi(g)=0\) and \(\pi(g^2)=1\). The answer is **no already on three states with \(g\) valued in \(\{-1,1\}\)**. In the example the normalized integral tends in probability to zero, even though \(t/\tau_2\to\infty\) and its variance tends to one. The construction also gives a centered compound-Poisson transition and proves the sharp uniform order of the known variance-sensitive bound in the large-effective-time regime.

The prior positive result is [Lezaud (2001), Theorem 3.1, Eq. (3.1)](https://numdam.org/item/PS_2001__5__183_0.pdf#page=10), which gives a bound involving the asymptotic variance as well as the spectral gap. The square-root time dependence of that bound is not new; §4 gives a self-contained version of the same order without importing numerical constants. The counterexample at fixed \(\|g\|_\infty=1\), and the matching lower order in terms of the *combined* parameters, are the points here. Targeted searches using the exact problem, Lezaud's variance parameter, and uniform normal approximation under a spectral gap did not locate this negative theorem. This is not a certification of priority.

## 1. A three-state chain with complementary slow and fast modes

Fix \(0<p<1/2\), \(r>1\). Use states \(a,+,-\) with masses
\[
 \pi_a=p,\qquad \pi_+=\tfrac12-p,\qquad \pi_-=\tfrac12.
\]
Set \(c_\pm=\pi_\pm/(1-p)\). The off-diagonal generator rates are
\[
 Q_{\pm,a}=p,\quad Q_{a,\pm}=(1-p)c_\pm,\quad
 Q_{+,-}=r c_-,\quad Q_{-,+}=r c_+ .
\]
This is irreducible and reversible by direct detailed balance. Let \(g(a)=g(+)=1\) and \(g(-)=-1\). Then \(\pi(g)=0,\ \pi(g^2)=1,\ \|g\|_\infty=1\), all exactly. The indicator \(Y_t=1_{\{X_t=a\}}\) is itself a stationary two-state chain with \(0\to1\) rate \(p\) and \(1\to0\) rate \(1-p\), as both common states have the same rate into \(a\). Write
\[
 m(x)=\frac{1_{\{x=a\}}-p}{1-p},\qquad w(x)=g(x)-m(x).
\]
These are orthogonal in \(L^2(\pi)\): \(m=\mathbb E[g\mid Y]\), while \(w\) averages to zero under that conditional law. Also \(Qm=-m\) and \(Qw=-(r+p)w\). To check the second identity, on the two common states the internal refresh generator acts by \(-r w\) and the jump to \(a\) acts by \(-p w\); at \(a\) the two rates average \(w\) to zero. Thus \(\tau_2=1\), and, for the stationary integral \(S_t=\int_0^t g(X_u)\,du\), its asymptotic variance is
\[
 \sigma^2=\lim_{t\to\infty}t^{-1}\mathrm{Var}_\pi S_t
 =\frac{2p}{1-p}+\frac{2(1-2p)}{(1-p)(r+p)}.
 \tag{1}
\]
Indeed \(\pi(m^2)=p/(1-p)\), \(\pi(w^2)=(1-2p)/(1-p)\), and the two covariance functions are their squared norms times \(e^{-u}\) and \(e^{-(r+p)u}\) with vanishing cross-covariance. In particular \(\sigma^2\sim 2p\) if \(p\downarrow0\) and \(pr\to\infty\). For the fast integral,
\[
 \mathbb E_\pi\left|\frac{\int_0^t w(X_u)\,du}{\sigma\sqrt t}\right|^2
 \le \frac{2\pi(w^2)}{(r+p)\sigma^2}=O((pr)^{-1}).
 \tag{2}
\]
The clocks can be slowed by the common factor \(r+1\) to make every exit rate at most one, yielding a continuization of a discrete-time reversible chain. Under this change \(t,\tau_2,\sigma^2\) all multiply by \(r+1\) and \(S_t/(\sigma\sqrt t)\) is unchanged at the corresponding time.

## 2. Collapse and the finite-intensity transition

Take \(p\downarrow0\), \(pr\to\infty\), and \(t\to\infty\) with \(pt\to0\). With probability at least \(1-p-pt\), the rare state is never visited in \([0,t]\): it is occupied initially with probability \(p\), and entrance intensity is at most \(p\). On this event the slow integral is \(-pt/(1-p)\), hence is \(o(\sigma\sqrt t)\). Equation (2) makes the fast one negligible. Therefore
\[
 \frac{S_t}{\sigma\sqrt t}\ \longrightarrow\ 0
 \quad\text{in probability},\qquad
 d_{\rm K}\!\left(\frac{S_t}{\sigma\sqrt t},N(0,1)\right)\ \longrightarrow\ \tfrac12 .
 \tag{3}
\]
Here \(d_{\rm K}\) is the supremum of the absolute difference of distribution functions. The second conclusion follows by testing at \(-\varepsilon\) and bounding separately inside and outside \([-\varepsilon,\varepsilon]\). For example one can take \(r=p^{-3}\), \(t=p^{-1/2}\). This disproves the original proposed bound with \(b=1\), while \(t/\tau_2=t\to\infty\). Moreover, the spectral formula for the finite-time variance shows that \(\operatorname{Var}_\pi(S_t)/(\sigma^2 t)\in[1-1/t,1]\): for a covariance term \(c e^{-\lambda u}\) with \(\lambda\ge1\), its normalized integrated contribution differs from \(2c/\lambda\) by at most \(2c/(\lambda t)\). Thus (3) is not remedied by using the true finite-time standard deviation instead.

For \(pt\to\ell\in(0,\infty)\) with \(pr\to\infty\), the exact limiting law is
\[
 \frac{S_t}{\sigma\sqrt t}\ \Rightarrow\
 Z_\ell:=\frac{\sum_{j=1}^{N_\ell} E_j-\ell}{\sqrt{2\ell}},
 \qquad N_\ell\sim{\rm Pois}(\ell),\quad E_j\stackrel{\rm iid}{\sim}{\rm Exp}(1),
 \tag{4}
\]
with independent marks. Here is a quantitative coupling. Construct \(Y\) by candidate entrances at rate \(p\), giving each an independent exponential mark of rate \(1-p\). An entrance is accepted only if \(Y=0\), and its mark is the occupied duration when accepted. If initially occupied, give the initial state an independent residual mark of that same rate, which gives the stationary two-state process. Compare the actual occupation to the sum of all entrance marks in \([0,t]\), without truncation. They agree unless initially or finally occupied or at least one entrance is suppressed. Stationarity gives probability \(p\) at each endpoint; the expected number of suppressed arrivals is \(p\,\mathbb E\int_0^t Y_u\,du=p^2t\), by the Poisson intensity and predictability of \(Y_{u-}\). The coupling error is thus at most \(2p+p^2t\). The unconstrained sum has law \((1-p)^{-1}\sum_{j=1}^{N_{pt}}E_j\). Center by \(pt\), divide by \((1-p)\sigma\sqrt t\), and use (1)–(2) to obtain (4).

## 3. Sharpness of the known variance-sensitive parameter

For a general stationary finite reversible chain, put \(s=t/\tau_2\) and \(v=\sigma^2/\tau_2\), with the same unit variance normalization \(\pi(g^2)=1\). The stationary bound of [Lezaud (2001)](https://numdam.org/item/PS_2001__5__183_0.pdf#page=10) is of the following order; we give a self-contained proof of this version in §4:
\[
 d_{\rm K}\!\left(\frac{S_t}{\sigma\sqrt t},N(0,1)\right)
 \le C\frac{\|g\|_\infty}{\sqrt{s v}}+C e^{-s/2}.
 \tag{5}
\] The usual covariance spectral identity gives \(v\le2\), so the order for bounded \(\|g\|_\infty\) in the large-\(sv\) regime is \(O((sv)^{-1/2})\). This is sufficient for normal convergence whenever \(s v\to\infty\); our construction shows that in general \(s\to\infty\) cannot replace it, and produces nonnormal laws for every finite positive limit of \(s v\), by taking \(pt\) to half that limit.

The inverse square-root order in (5) is attained up to constants along the same three-state model. For \(Z_\ell\) in (4), its characteristic function is
\[
 \mathbb E e^{i\xi Z_\ell}
   =\exp\{\ell((1-i u)^{-1}-1-i u)\},\qquad
     u=\xi/\sqrt{2\ell}.
\]
Uniformly for \(1\le\xi\le2\), its imaginary part is
\[
 -\frac{e^{-\xi^2/2}\xi^3}{2^{3/2}\sqrt{\ell}}+O(\ell^{-1}).
\]
Choose a nonnegative nonzero smooth \(\phi\) compactly supported in \((1,2)\) and \(f(x)=\int_1^2\phi(\xi)\sin(\xi x)\,d\xi\). This is bounded, Lipschitz, rapidly decreasing, with \(\|f'\|_1<\infty\). It has zero normal expectation by oddness, whereas \(\mathbb E f(Z_\ell)=-c_f/\sqrt{\ell}+O(\ell^{-1})\) for \(c_f>0\). Integration against distribution functions gives \(|\mathbb E f(X)-\mathbb E f(Z)|\le\|f'\|_1 d_{\rm K}(X,Z)\).

For an explicit realization with comparable error, take \(\ell\to\infty\), \(p=\ell^{-4}\), \(r=p^{-3}\), \(t=\ell/p\). The coupling error in (4) is \(O(p+p\ell)=o(\ell^{-1/2})\), and (2) gives a fast-integral absolute mean of order \(O((pr)^{-1/2})=O(p)\) on the normalized scale. The coupled slow integral divided by \(\sigma\sqrt t\) can be written \(A_\ell Z_\ell+B_\ell\), where
\[
 A_\ell=\frac{\sqrt{2\ell}}{(1-p)^2\sigma\sqrt t}
       =1+O(p+(pr)^{-1}),\qquad
 B_\ell=\frac{p\ell}{(1-p)^2\sigma\sqrt t}=O(p\sqrt\ell).
\]
These follow directly by substituting the compound-Poisson sum above and (1). Since \(\mathbb E |Z_\ell|\le1\), boundedness and the Lipschitz property of \(f\) show \(\mathbb E f(S_t/(\sigma\sqrt t))=\mathbb E f(Z_\ell)+o(\ell^{-1/2})\). Hence the Kolmogorov error is at least \(c/\sqrt\ell\), and \(s v=\sigma^2 t\sim2\ell\). This is a matching lower-order bound on the variance-sensitive scale, not a claim about Lezaud's optimal numerical constant.

## 4. A self-contained upper bound of Lezaud's order

Work in complex \(L^2(\pi)\). Let \(A=-Q\), \(\lambda=1/\tau_2\), and \(P\) be the orthogonal projection onto constants. Denote the restriction of \(A\) to \(1^\perp\) by \(D\ge\lambda I\), and multiplication by \(g\) by \(M\), of norm \(b=\|g\|_\infty\). The spectral covariance formula gives \(\sigma^2=2\langle g,D^{-1}g\rangle\). The characteristic function of \(S_t/(\sigma\sqrt t)\) at \(\xi\) is, by finite-state Feynman–Kac,
\[
 \Phi_t(\xi)=\langle 1,e^{-t(A-i\theta M)}1\rangle,\qquad
 \theta=\xi/(\sigma\sqrt t).
\]
Put \(\delta=|\theta|b/\lambda\). For \(\delta\le1/32\), the Riesz projection \(P_\theta\) of \(A-i\theta M\) inside \(|z|=\lambda/2\) is rank one and satisfies \(\|P_\theta-P\|\le4\delta\). Indeed \(\|(A-z)^{-1}\|\le2/\lambda\) along this circle, so the resolvent identity and Neumann series give the bound, and continuity along \(u\theta\) for \(0\le u\le1\) gives the unchanged rank. The eigenvalue \(\mu_\theta\) inside the circle satisfies \(|\mu_\theta|\le|\theta|b\), again by the resolvent Neumann series outside the \(|\theta|b\)-neighborhood of the real spectrum of \(A\).

Relative to the decomposition of constants and \(1^\perp\), the top diagonal of \(A-i\theta M\) is zero and the off-diagonal entries are \(-i\theta g^*\) and \(-i\theta g\). Its complementary block is \(D-i\theta M_0\), where \(M_0=(I-P)M(I-P)|_{1^\perp}\). An eigenvector for \(\mu_\theta\) has a nonzero constant component, since \(D-i\theta M_0-\mu_\theta\) is invertible by the same norm bound. Eliminating the other component gives
\[
 \mu_\theta=\theta^2\langle g,(D-i\theta M_0-\mu_\theta)^{-1}g\rangle,\qquad
 |\mu_\theta-\theta^2\sigma^2/2|\le C\delta\,\theta^2\sigma^2.
\]
For the estimate use \(D^{-1/2}(i\theta M_0+\mu_\theta)D^{-1/2}\), of norm at most \(2\delta\), and compare its Neumann inverse to the identity between the two vectors \(D^{-1/2}g\). In particular, after restricting to a sufficiently small universal \(\delta_0>0\), \(\operatorname{Re}\mu_\theta\ge\theta^2\sigma^2/4\).

The complementary invariant space is \(\ker P_\theta\), not \(1^\perp\). On it, \(\|Px\|\le4\delta\|x\|\), so
\[
 \operatorname{Re}\langle x,(A-i\theta M)x\rangle
 =\langle x,Ax\rangle\ge\lambda(1-16\delta^2)\|x\|^2.
\]
Differentiating the squared norm of the semigroup orbit in this invariant space now gives decay at least \(e^{-\lambda t/2}\). Also \(\|(I-P_\theta)1\|\le4\delta\) and \(|\langle1,P_\theta 1\rangle-1|\le4\delta\). Splitting the characteristic function over the two spectral spaces and comparing \(e^{-t\mu_\theta}\) with \(e^{-\xi^2/2}\) along the straight segment between their exponents yields, for \(\delta\le\delta_0\),
\[
 |\Phi_t(\xi)-e^{-\xi^2/2}|
 \le C\delta(1+\xi^2)e^{-\xi^2/4}+C\delta e^{-\lambda t/2}.
\]
The usual Esseen smoothing inequality (also displayed just before [Lezaud's Theorem 3.1](https://numdam.org/item/PS_2001__5__183_0.pdf#page=10)) integrates this bound against \(d\xi/|\xi|\) up to \(|\xi|=\delta_0\lambda\sigma\sqrt t/b\), with a remainder of order the inverse cutoff. The first integrand contributes \(O(b/(\lambda\sigma\sqrt t))\), and the second \(O(e^{-\lambda t/2})\). Using \(\lambda\sigma\sqrt t=\sqrt{s v}\) proves (5).