# Exact trace spaces for Maz'ya's first-normal-order half-space problem

Let \(\Omega=\mathbb R^d_x\times(0,\infty)_t\) and let
\[
 P=A(t,D_x)\partial_t+B(t,D_x)
\]
be a scalar differential operator, where \(A,B\) are finite-order polynomials in \(D_x=-i\partial_x\) with arbitrary complex coefficients smooth on \([0,\infty)\). There is no ellipticity, nonvanishing condition at positive \(t\), or growth condition at infinity. Use the Hilbert graph norm \((\|u\|_2^2+\|Pu\|_2^2)^{1/2}\). Let \(D_{\mathrm c}\) be the completion of \(C_c^\infty(\overline\Omega)\) in this norm and \(D_{\mathrm m}=\{u\in L^2(\Omega):Pu\in L^2(\Omega)\ \text{distributionally}\}\). The two realizations need not have the same traces.

**Theorem.** Write \(a(t,\xi)=A(t,\xi)\), \(b(t,\xi)=B(t,\xi)\) and \(U=\{\xi:a(0,\xi)\ne0\}\). If \(U\ne\varnothing\), the entire graph trace space, in Fourier coordinates, is \(L^2(U,m_{\rm D}(\xi)\,d\xi)\) for \(D_{\mathrm c}\), and \(L^2(U,m_{\rm N}(\xi)\,d\xi)\) for \(D_{\mathrm m}\). The displayed weighted norm is the exact quotient graph norm. The weights below require solving two real scalar initial-value problems, followed by a monotone endpoint limit; no unknown PDE or trace infimum enters their formula. If \(U=\varnothing\), the relaxed trace cost of every compactly supported smooth boundary datum is zero, and no continuous distribution-valued trace can agree with the ordinary smooth trace.

**Original question and prior.** [Maz'ya (2018), Problem 59, §7.5 / printed p. 30](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=30) asks for the trace of the graph completion for arbitrary first order in \(t\), with coefficients depending only on \(t\). His cited [Gel'man–Maz'ya monograph](https://users.mai.liu.se/vlama82/pdf/Gelman_OnlinePDF20181219.pdf#page=105), Chapter 2, treats constant coefficients; [Proposition 4.6.1 and §4.6.2](https://users.mai.liu.se/vlama82/pdf/Gelman_OnlinePDF20181219.pdf#page=239) in particular use the \(C_c^\infty\) up-to-boundary core and define traces by a weighted Fourier completion, not by an a priori unweighted distributional limit. We give that precise graph-core interpretation and, separately, the distributional maximal interpretation without silently equating them. The unrestricted \(t\)-dependence, first interior degeneracy, infinity boundary condition and distribution-valued criterion are all included. Targeted searches did not find a matching result for arbitrary \(t\)-dependent coefficients. The constant-coefficient case is prior.

## 1. Explicit weights

For \(\xi\in U\), let \(\tau=\tau(\xi)\) be the first positive zero of \(a(t,\xi)\), or infinity if none exists. On \(0\le t<\tau\) put
\[
 E(t)=\exp\!\left(-\int_0^t b(s,\xi)/a(s,\xi)\,ds\right),\qquad
 w=|E|^2,\quad c=|a|^2w.
\]
Let \(u_0,v_0\) solve the real Sturm–Liouville equation
\[
 -(c y')'+w y=0,\qquad
 (u_0(0),\,c(0)u_0'(0))=(1,0),\quad
 (v_0(0),\,c(0)v_0'(0))=(0,1).
\]
The weights are
\[
 \boxed{\quad
 m_{\rm D}(\xi)=\lim_{R\uparrow\tau}\frac{u_0(R)}{v_0(R)},\qquad
 m_{\rm N}(\xi)=\lim_{R\uparrow\tau}\frac{c(R)u_0'(R)}{c(R)v_0'(R)} .
 \quad}
 \tag{1}
\]
Here the quotients are well defined for \(R>0\): \(u_0\ge1\) and \(v_0>0,\ cv_0'\ge1\) by their flux equations and positive weights. The Dirichlet quotients decrease, the flux/Neumann quotients increase, and their positive finite limits obey \(0<m_{\rm N}\le m_{\rm D}<\infty\). If \(\tau<\infty\) the limits agree. At infinity their possible difference is exactly the limit of
\[
 \frac{1}{v_0(R)\,c(R)v_0'(R)},
\tag{2}
\]
by the constant Wronskian. This gives, for example, equality whenever \(\tau=\infty\) and \(\int^\infty c(t)^{-1}\,dt=\infty\).

To verify (1), on the interval with \(a\ne0\) write a scalar Fourier profile as \(f=Ey\); then \(a f'+b f=a E y'\), so its squared graph energy is
\[
 \int (w|y|^2+c|y'|^2).
 \tag{3}
\]
For \(y(0)=1\) on \([0,R]\), this strictly convex functional has its unique minimizer with \(y(R)=0\) for the Dirichlet problem, and with \(c y'(R)=0\) for the free-end problem, by ordinary one-dimensional \(H^1\) minimization. The minimizer is \(u_0-m v_0\); integration by parts gives its energy \(m=-c(0)y'(0)\). This proves the two quotients and their monotonicity (respectively extend by zero or restrict as \(R\) increases). Fixing any small \(R>0\) bounds the limiting \(m_{\rm N}\) below and \(m_{\rm D}\) above by positive finite quantities. The coefficients, initial solutions, first zero, and limiting weights are measurable in \(\xi\). In particular the first nonzero interval is open in the sense that \(\{(t,\xi):\min_{0\le r\le t}|a(r,\xi)|>0\}\) is open relative to \(t\ge0\); standard ODE parameter dependence applies on this set, and a monotone sequence of measurable \(R\uparrow\tau\) gives the weights.

For the free-end limit, the profile \(f_*=E(u_0-m_{\rm N}v_0)\) on \([0,\tau)\) has \(f_*(0)=1\) and energy exactly \(m_{\rm N}\). Indeed the free-end minimizers converge with derivatives on every compact subinterval by (1). Their energies are bounded by \(m_{\rm N}\); passing first to a finite subinterval, then exhausting, gives energy at most \(m_{\rm N}\), and restricting any profile to \([0,R]\) gives the reverse bound. At a finite first zero, extend \(f_*\) by zero: cut it off before \(\tau\) in an interval of width \(O(\delta)\) at distance \(O(\delta)\) from \(\tau\). Its error in graph norm tends to zero because \(|a|\le C_\xi\delta\) there, cutoff derivatives are \(O(\delta^{-1})\), and \(f_*,a f_*'+b f_*\) are square integrable. This proves validity of zero extension in the distributional graph and shows \(m_{\rm D}=m_{\rm N}\) in the finite-\(\tau\) case.

Similarly the infimum of the full graph energy of scalar \(C_c^\infty([0,\infty))\) profiles with value 1 at zero is precisely \(m_{\rm D}\). Every finite-interval Dirichlet minimizer can be extended by zero at \(R<\tau\) and approximated in ordinary \(H^1\) inside a slightly larger interval, keeping its zero-time value fixed, by smooth compact profiles. Conversely a compact smooth profile has cost at least \(m_{\rm D}\): if \(\tau=\infty\) use a Dirichlet endpoint beyond its support, while if \(\tau<\infty\) cut it off just before \(\tau\) as above and disregard its nonnegative energy after \(\tau\).

## 2. From the scalar weights to the full graph trace

Partial Fourier transform diagonalizes \(P\) into \(a(t,\xi)\partial_t+b(t,\xi)\). On each compact subset of \(U\), \(a\) is bounded away from zero for a common small initial time interval, and \(a,b\) are bounded there. The elementary one-dimensional \(H^1\) trace estimate thus gives a uniform positive lower bound for both weights on this compact set. Both weights are also locally bounded above, by the cost of one fixed smooth compact scalar profile with value 1 at zero. A nonzero polynomial \(a(0,\xi)\) has a null zero set in \(\mathbb R^d\), so no positive-measure frequencies have been discarded.

For \(D_{\mathrm c}\), the fiber energy lower bound for smooth core functions integrates to the trace estimate, and extends by completion. Conversely let \(h\in L^2(m_{\rm D}d\xi)\). Fix a small \(\epsilon>0\). Among a fixed countable dense collection of smooth compact scalar profiles \(\phi_k(t)\) with \(\phi_k(0)=1\), choose at each frequency the first whose squared energy is at most \((1+\epsilon)m_{\rm D}(\xi)\). A countable collection suffices by density in \(C^1\) on an exhaustion by compact time intervals, since coefficients are bounded there for each fixed \(\xi\). One may take a strict inequality in the test. This choice is measurable. The resulting function \(h(\xi)\phi_{k(\xi)}(t)\) has trace \(h\), squared graph norm at most \((1+\epsilon)\int m_{\rm D}|h|^2\), and belongs to the Fourier-image of the compact-core graph closure. For the last assertion first restrict to finitely many profile indices and to compact frequency subsets of \(U\), taking an exhaustion. On each such compact set \(h\) is in unweighted \(L^2\); approximate its finitely many frequency pieces by smooth compactly supported frequency functions in a slightly larger compact subset of \(U\). The graph errors tend to zero, since each profile has compact time support and its frequency-dependent cost is bounded there. Fourier inversion gives functions smooth in \(t\) and Schwartz in \(x\), with compact time support. Multiplying by spatial cutoffs tending to one produces the genuine core, because the commutator terms contain finite derivatives of Schwartz functions and coefficients bounded on the common compact time interval. Both the graph convergence and the trace convergence follow. Letting \(\epsilon\downarrow0\) gives the exact quotient norm.

For \(D_{\mathrm m}\), the fiber equation holds distributionally for almost every \(\xi\): test on compact frequency sets using separable test functions and a countable dense collection of time tests. Equivalently \((a f)'=g+(a'-b)f\) with \(g=\widehat{Pu}\), so each frequency has an \(H^1_{\rm loc}\) profile wherever \(a\ne0\), including an \(H^1\) trace at zero for \(\xi\in U\). Inequality of its graph energy against \(m_{\rm N}(\xi)|f(0,\xi)|^2\) follows by restricting to each \([0,R]\subset[0,\tau)\). For any proposed \(h\in L^2(m_{\rm N}d\xi)\) use the measurable profile \(h(\xi)f_*(t,\xi)\) of §1, zero beyond the first zero if finite. This defines \(f,g\in L^2\) with the fiber equation on the full half-line by the zero-extension argument. Fubini on compact frequency and time tests gives the distributional equation for their inverse Fourier transforms. Equality of the squared graph norm with \(\int m_{\rm N}|h|^2\) proves exactness.

If \(a(0,\xi)\equiv0\), take \(u(t,x)=\chi(t/\delta)\phi(x)\) with smooth cutoff \(\chi(0)=1\) and fixed nonzero \(\phi\in C_c^\infty(\mathbb R^d)\). Smoothness of the finitely many coefficients gives \(A(t,D_x)=O(t)\) on these fixed derivatives of \(\phi\). Hence \(\|u\|_2+\|Pu\|_2=O_\phi(\sqrt\delta)\), while the boundary value is always \(\phi\). This proves the claimed degenerate conclusion. Even actual distributional limits need not exist in this case: multiply \(\phi(x)\) by a near-zero time cutoff times \(\sin(\log t)\); its graph norm is finite by the same \(O(t)\) derivative factor, and cutting it off near zero approximates it in the compact-core graph. Its traces on \(t=\epsilon\) have no limit.

## 3. Why the distinctions matter

The weighted Fourier traces always define distributions locally in \(U\), but need not be ordinary distributional boundary limits in physical space. A precise test for either weight \(m\) is that inverse Fourier transform gives a continuous map from \(L^2(U,m\,d\xi)\) to \(\mathcal S'(\mathbb R^d)\) by the usual Fourier pairing if and only if for some \(N<\infty\)
\[
 \int_U (1+|\xi|)^{-N} m(\xi)^{-1}\,d\xi<\infty.
 \tag{4}
\]
Sufficiency follows by Cauchy–Schwarz. Conversely continuity of the usual pairing implies that \(\varphi\mapsto\varphi/\sqrt m\) is defined on all Schwartz tests into \(L^2(U)\); it has closed graph, hence a bound by finitely many Schwartz seminorms. Translate a fixed smooth bump equal to one on a unit cube, apply this bound, and sum the resulting polynomial bounds on \(\int m^{-1}\) over the cubes with a large inverse-polynomial factor. This proves (4).

For instance \(P=\partial_x\partial_t\) on the planar half-space has both weights \(|\xi|\), by the profile \(e^{-t/|\xi|}\). The positive boundary frequency function \(h(\xi)=\mathbf1_{(0,1/2)}(\xi)/[\xi\log(1/\xi)]\) belongs to \(L^2(|\xi|d\xi)\), and its corresponding profile \(h(\xi)e^{-t/|\xi|}\) belongs to the compact-core graph as well as the maximal graph (truncate the frequency away from zero, then cut off in time at infinity on each fixed compact frequency band). Yet it has no distributional boundary limit: a compact smooth test with nonnegative Fourier transform positive near zero gives pairings diverging as \(t\downarrow0\) by monotone convergence.

Finally \(P=e^t(1-\Delta_x)(\partial_t+1/2)\) has \(w=e^{-t}\), \(c=(1+|\xi|^2)^2 e^t\). The free choice \(y=1\) gives \(m_{\rm N}\le1\), while the local trace bound on \([0,1]\) gives \(m_{\rm N}\ge c_0>0\) uniformly in \(\xi\). For the compact-core weight, putting \(A=1+|\xi|^2\), Cauchy–Schwarz between \(y(0)=1\) and \(y(R)=0\) gives \(\int_0^R A^2 e^t |y'|^2dt\ge A^2\). The function \(y=e^{-t}\), with a far cutoff at negligible energy cost, gives \(m_{\rm D}\le A^2+1/3\). Thus the compact-core traces here are \(H^2\), while the distributional maximal traces are \(L^2\), even though both coincide for constant coefficients.