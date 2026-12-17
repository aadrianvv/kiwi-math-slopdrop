# Exponential consensus for directed time-varying graphons without a dwell-time condition

Research manuscript. Same graphon consensus package; independent audit pending.

Let \(I=[0,1]\) with Lebesgue measure. Fix a jointly measurable kernel \(a:[0,\infty)\times I^2\to[0,A]\) and consider the directed linear flow
\[
 \dot x(t,i)=\int_I a(t,i,j)(x(t,j)-x(t,i))\,dj.                 \tag{1}
\]
Neither balance nor symmetry is assumed. Define \(d(t,i)=\int a(t,i,j)\,dj\) and the average kernel \(\bar a_s=\tau^{-1}\int_s^{s+\tau}a(t,\cdot,\cdot)\,dt\).

**Theorem.** Suppose that for some \(\tau,\kappa>0\), for every \(s\ge0\) and every measurable \(S\subseteq I\),
\[
 \int_{S\times S^c}\bar a_s(i,j)\,di\,dj
       \ge\kappa |S|(1-|S|).                                    \tag{2}
\]
Then (1) has uniform exponential consensus for all \(L^2(I;\mathbb R^d)\) initial data, with constants depending only on \(A,\tau,\kappa\). In addition its essential diameter contracts exponentially for bounded initial data. The assumptions describe averaged connectivity and do not include dwell times, common stationary density, instantaneous connectivity, or average scrambling.

**Resolution of Open Problem 3.** In [Bonnet–Pouradier Duteil–Sigalotti, M3AS 32 (2022), 2121–2188, p. 2167](https://www.ljll.fr/~sigalotti/doc/bonnet-pouradier%20duteil-sigalotti-M3AS.pdf#page=47), Open Problem 3 asks whether even a weaker version of Theorem 4.13 survives for general time-varying signals without their dwell-time assumption. Keep their persistent positive time-average of the weighted algebraic connectivity, and the upper bound \(v(t,i)\le 1/\nu\) for the measurable positive stationary weights \(v(t,\cdot)\) satisfying \(L(t)^*v(t)=0\). The new theorem gives full exponential \(L^2\)-consensus without dwell or any lower bound on \(v\). It yields a different rate, not the dwell-time formula (4.48).

## 1. Averaged cuts give minimum averaged degree

Taking the row integral of \(\bar a_s\) gives \(\int_S\bar d_s\ge\kappa |S|(1-|S|)\) for all measurable \(S\). If \(\bar d_s<\kappa-\epsilon\) on a set of positive measure, take a positive-measure subset of it with \(|S|<\epsilon/\kappa\), possible because Lebesgue measure is nonatomic. This is a contradiction. Hence
\[
 \bar d_s(i)\ge\kappa \quad\text{a.e. }i,\qquad \kappa\le A.       \tag{3}
\]
Each \(s\) has its own exceptional null set; when using multiple consecutive window times, take the intersection over only the requisite countable list. In particular for every fixed starting time \(s\), summing (3) on windows with starts \(s+j\tau\) gives, for a.e. \(i\) and simultaneously all \(t\ge s\),
\[
 \int_s^t d(r,i)\,dr\ge \kappa\tau\lfloor(t-s)/\tau\rfloor.        \tag{4}
\]

## 2. The backward row evolution and its one-jump bound

Let \(A_t f(i)=\int a(t,i,j)f(j)\,dj\), \(D(t,s)f(i)=\exp[-\int_s^t d(r,i)\,dr]f(i)\), and \(U(t,s)\) be the evolution of (1). The diagonal-away Dyson expansion, or the two usual variations of constants, gives
\[
 \begin{split}
 U(t,s)&=D(t,s)+\int_s^t D(t,r)A_r U(r,s)\,dr\\
       &=D(t,s)+\int_s^t U(t,r)A_r D(r,s)\,dr .
 \end{split}                                                     \tag{5}
\]
All ordered products in the Dyson expansion are nonnegative kernels, and the series converges absolutely as an operator on \(L^2\) and in uniformly bounded row masses using \(a\le A\). The sum maps the constant 1 to 1 by uniqueness of the bounded linear evolution, so its rows are probability kernels \(P_{t,s}(i,dj)\). Explicitly they are an atom \(D(t,s)(i)\,\delta_i\) plus nonnegative integrable-density terms. Kernel multiplication is **backwards in time**: \(P_{t,s}=P_{t,r}P_{r,s}\) for \(s\le r\le t\), as \(U(t,s)=U(t,r)U(r,s)\) on functions. Thus a row at time \(t\) is first followed to \(r\), then from \(r\) to earlier time \(s\). Equalities are understood a.e. in the starting label, which is enough in the \(L^p\) setting. Use the measurable Dyson representatives if needed; exceptional row sets only have Lebesgue measure zero, and absolutely continuous lower bounds are unaffected by them.

On a window \(t=s+\tau\), the diagonal term is at least \(e^{-A\tau}\delta_i\). The one-jump term in the first identity of (5) is bounded below by
\[
 P_{s+\tau,s}(i,dj)\ \ge\ e^{-A\tau}\tau\,\bar a_s(i,j)\,dj
                                                                  \tag{6}
\]
as a separate domination bound. Indeed one waits at \(i\) from \(s+\tau\) back to \(r\) and at \(j\) from \(r\) back to \(s\); their two exponentials together are at least \(e^{-A\tau}\).

## 3. Grow every row's positive-density set, then contract diameter

Write \(b=\kappa/(2A)\in(0,1/2]\). By (3), \(S_i=\{j:\bar a_s(i,j)\ge\kappa/2\}\) has measure at least \(b\) for a.e. \(i\), since the average kernel is at most \(A\). By (6), after a first backward window every such row dominates \(\eta_1\mathbf 1_{S_i}(j)\,dj\) for \(\eta_1=\tau e^{-A\tau}\kappa/2>0\).

Here is the induction step for an arbitrary previous row having density bounded below by \(\eta\) on a measurable set \(S\) of measure \(\sigma\ge b\). Extend the product by one further backward window (whose own average is \(\bar a_s\)). No jumps preserve at least \(e^{-A\tau}\eta\) on \(S\). For \(j\notin S\) put \(H(j)=\int_S\bar a_s(i,j)\,di\). By (2) its integral over \(S^c\) is at least \(\kappa\sigma(1-\sigma)\), and \(H(j)\le A\sigma\). Thus the subset \(T\subseteq S^c\) with \(H(j)\ge\kappa\sigma/2\) has size at least \(b(1-\sigma)\). Indeed bound the integral of \(H\) by \(\kappa\sigma(1-\sigma)/2+A\sigma |T|\). The one-jump term (6) gives density at least \(\eta\tau e^{-A\tau}\kappa\sigma/2\) on \(T\). Hence on \(S\cup T\) the new density is at least \(b_1\eta\), where
\[
 b_1=e^{-A\tau}\min\{1,\tau\kappa b/2\},\qquad
 |S\cup T|\ge \sigma+b(1-\sigma).
\]
The cut hypothesis is for every measurable set, so applies to each row-dependent set \(S\) without a dependence restriction.

Choose \(J\ge1\) with \(1-(1-b)^J\ge3/4\), and put \(T_0=J\tau\) and \(\eta_*=\eta_1 b_1^{J-1}\). In every backward product of length \(T_0\), almost every row has density \(\ge\eta_*\) on some set of measure at least \(3/4\). Any two such rows thus share a common positive measure of mass at least \(\eta_*/2\), obtained by taking the density \(\eta_*\) on the intersection. Subtract that common part and take the difference of the two remaining barycenters: each is a convex combination of input values with common remaining mass. This gives the Dobrushin diameter bound for vector-valued constant-free or arbitrary bounded \(f\):
\[
 \operatorname{ess\,diam}(U(s+T_0,s)f)
     \le (1-\eta_*/2)\operatorname{ess\,diam}(f).
\]
For a shorter or unrelated interval, the Markov property alone gives diameter nonincrease. Iteration yields an exponential bound on the diameter, with all constants determined by \(A,\tau,\kappa\). The same gives convergence to a constant in \(L^\infty\) for bounded data, because \(\|\dot x(t)\|_\infty\le A\operatorname{ess\,diam}x(t)\) and the right side is integrable.

## 4. From bounded data to \(L^2\) data

The second formula in (5) gives a **last-jump** bound: for an evolving row starting at \(i\) at time \(t\), the last jump in backward time goes from some label at time \(r\) to the terminal label \(j\), after which it remains on \(j\) down to time \(s\). Write \(U(t,s)=D(t,s)+R(t,s)\). The density \(r_{t,s}(i,j)\) of \(R(t,s)\), by (5) and the probability mass 1 of the rows of \(P_{t,r}\), obeys
\[
 \begin{split}
 0\le r_{t,s}(i,j)&=\int_s^t\int_I P_{t,r}(i,dx)\,a(r,x,j)
                \exp\left[-\int_s^r d(u,j)\,du\right]dr\\
 &\le A\int_s^t e^{-\kappa\tau\lfloor(r-s)/\tau\rfloor}\,dr
 \le C_0:=\frac{A\tau}{1-e^{-\kappa\tau}} .
 \end{split}
\]
Equation (4) also bounds \(D(t,s)\) in \(L^2\to L^2\) by \(e^{\kappa\tau} e^{-\kappa(t-s)}\). In particular \(U(t,s)\) is uniformly bounded on \(L^2\) by \(1+C_0\), and \(R(t,s)\) maps \(L^2\) to \(L^\infty\) with norm \(\le C_0\) because the label space has mass 1.

Let \(m=(s+t)/2\), subtract any constant \(c\) from initial data, and decompose \(x(m)-c=D(m,s)(x(s)-c)+R(m,s)(x(s)-c)\). The first term remains exponentially small in \(L^2\) at time \(t\) by the uniform \(L^2\) operator bound. The second is bounded at \(m\), so its evolved \(L^2\)-distance from constants at \(t\) is bounded by its exponentially small diameter. Indeed any function in \(L^\infty\) has \(L^2\)-distance from its mean at most its essential diameter. Thus
\[
 \operatorname{dist}_{L^2}(x(t),\{\text{constants}\})
     \le C e^{-\gamma(t-s)}
          \operatorname{dist}_{L^2}(x(s),\{\text{constants}\}),
\]
for constants \(C,\gamma>0\) depending only on \(A,\tau,\kappa\). Finally \(\dot x=-Lx=-L(x-\bar x)\) and \(\|L(t)\|_{2\to2}\le2A\) by the uniform kernel bound on a probability space. The derivative of \(x(t)\) is therefore exponentially integrable in \(L^2\); its limit is constant, and integration gives an exponential estimate to that constant. No barycenter conservation is asserted without balance.

## 5. The original hypothesis is a special case

Suppose the graphon operator satisfies \(L(t)^*v(t)=0\) for some measurable \(v(t,i)>0\) with \(v(t,i)\le C_v\) a.e. Put \(L_v(t)=M_{v(t)}L(t)\). The kernel \(v(t,i)a(t,i,j)\) is balanced, and hence \(\langle L_v(t)\mathbf 1_S,\mathbf 1_S\rangle=\int_{S\times S^c}v(t,i)a(t,i,j)\,di\,dj\). Constants are killed both by \(L_v(t)\) and \(L_v(t)^*\); the squared norm of the mean-zero version of \(\mathbf 1_S\) is \(|S|(1-|S|)\). Thus the original window lower bound \(\tau^{-1}\int_s^{s+\tau}\lambda_2(L_v(t))dt\ge\mu\) gives (2) with \(\kappa=\mu/C_v\). The same proof works directly under the weaker lower bound on \(\lambda_2(\tau^{-1}\int_s^{s+\tau}L_v(t)\,dt)\). In neither case is the signal piecewise constant or a dwell-time bound assumed. The existence of suitable weights can follow from the original component hypotheses, but those hypotheses are not separately necessary.

A useful nonlinear corollary for bounded data is that the same diameter proof applies to a cooperative coefficient \(a(t,i,j)\phi(|x(t,i)-x(t,j)|)\) if \(\phi\) is continuous and strictly positive on the bounded range of distances. Along a bounded solution these effective kernels are measurable, bounded above by a constant and bounded below by a positive constant times \(a\). Apply (2) and the Markov representation along the trajectory. For the usual locally Lipschitz cooperative system, the convex hull is preserved by this same representation, so the bound on the range is furnished by the initial diameter. The general nonlinear \(L^2\)-only claim is not needed.

## 6. Precise predecessor scope

[Bonnet-Weill and Sigalotti, arXiv:2406.03286](https://arxiv.org/pdf/2406.03286), already give a finite-agent theorem under average scrambling and separately a finite-agent variance result for balanced average algebraic connectivity. They explicitly envisage extension to continuum dynamics. The original 2022 Theorem 4.13 imposes piecewise constancy plus quantitative dwell time for the variable stationary weights. The present argument is a dimension-free continuum comparison that uses cut expansion to build a common-overlap bound for the backward evolution, and does not assume finite-agent compactification. The static and pointwise-scrambling continuum results are not claimed new. Averaged scrambling is stronger than (2) in general: a constant symmetric step graphon obtained from the 5-cycle has positive cut expansion from its positive mean-zero spectral gap, but adjacent block rows have disjoint supports. A targeted search for directed time-varying graphon consensus under averaged cut bounds and for the exact no-dwell question found the original 2022 question and related finite-agent/pointwise or already-scrambling results, not this full continuum guarantee.
