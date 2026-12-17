# Subcritical lifespan by a shrinking-obstacle, nonlinear point-source limit

Research draft, 17 December 2026. **Independently proof-checked. Literature screening is preliminary.** Companion to [the radial critical limit](fujita-radial-damped-wave-critical-limit.md). This addresses the other exponents \(1<p<2\) in [Ikeda–Sobajima–Taniguchi–Wakasugi 2024, Remark 1.2](https://link.springer.com/article/10.1007/s00526-024-02847-w) by a mechanism different from the critical scalar clock. The previous paper gives two-sided bounds on its normalized lifespan but explicitly asks whether the normalization converges. No nonradial, signed, or nonzero-displacement claim. A targeted search for a prior exact normalized lifespan or point-source limit in this exterior damped setting, including the 2024 authors and recent preprints, did not find one; this is a bounded search.

## Statement

Fix \(1<p<2\), \(A=(2-p)/(p-1)>0\), \(\Omega=\{|x|>1\}\), \(h=\log|x|\), and a nonzero radial \(0\le g\in L^2(\Omega)\cap L^1((1+h)dx)\). Let \(T_\varepsilon\) be the energy lifespan for \(u_{tt}-\Delta u+u_t=u^p\) on \(\Omega\), with Dirichlet boundary, zero initial displacement and initial velocity \(\varepsilon g\). Write \(m=\int_\Omega h g>0\). Let \(L_p(M)\) be the lifespan of the positive whole-plane heat solution \(V_t=\Delta V+V^p\) starting from the finite Dirac mass \(M\delta_0\) in the mild class \(\sup_{0<t<T}(t\|V(t)\|_\infty+\|V(t)\|_1)<\infty\) locally from time zero. It is finite and positive for each \(M>0\), and scaling gives \(L_p(M)=M^{-1/A}L_p(1)\).

Let \(T=T(\varepsilon)\) be the large root of
\[
  \varepsilon T^A/\log T=1 .
\]
Then
\[
 \boxed{\quad \frac{T_\varepsilon}{T(\varepsilon)}\longrightarrow L_p(2m),\qquad
 \varepsilon^{p-1}\int_0^{T_\varepsilon}
     [(1+t)(1+\log(1+t))]^{-(p-1)}\,dt
 \longrightarrow \frac{L_p(2m)^{2-p}}{2-p}.\quad} \tag{Q0}
\]
Equivalently \(T_\varepsilon\sim L_p(1)[\log(1/\varepsilon)/(2A m\varepsilon)]^{1/A}\). In particular the subcritical constant involves a **nonlinear** heat point-source lifespan, not the critical Gaussian mass-ODE coefficient. The second assertion follows from the first by integration of a regularly varying power-log function, since \(T(\varepsilon)^{2-p}\varepsilon^{p-1}/(\log T(\varepsilon))^{p-1}=1\).

## 1. Early uniform estimates, and basic rescaled linear theory

Write \(a(t)=[(2+t)\log(2+t)]^{-1}\), \(P_t=e^{t\Delta_\Omega}\), and \(S(t)\) for the radial damped velocity propagator. Use (D1)–(D3) of the radial critical companion: positivity, \(L^\infty\) contraction, the weighted-mass identity, and
\[
 \|[S(t)-P_t]f\|_\infty\le C a(t)t^{-1}\int h|f|+Ce^{-ct}\|f\|_2,\qquad t\ge1. \tag{Q1}
\]
These are linear and independent of \(p\). Define \(M(t)=\varepsilon m+\int_0^t\int h u(b)^p\), so positivity gives \(\int h u(t)\le M(t)\), as in (D4). Put \(N=\|g\|_2+m\), \(\lambda=\varepsilon N\). There are uniform constants \(C,c_0\) (depending on \(p\) and the disk, not \(g\)) such that existence and the bounds
\[
 M(t)\le2\lambda,\quad \|u(t)\|_\infty\le C\lambda a(t) \tag{Q2}
\]
hold through each time \(t\) for which \(\lambda^{p-1}[1+\int_0^t a(b)^{p-1}\,db]\le c_0\). To see this, work up to a first exit of the two bounds. The bounded-time \(S(t):L^2_{\rm rad}\to L^\infty\) bound starts the sup estimate. Positivity gives \(M'\le \|u\|_\infty^{p-1}M\), so its first-exit threshold improves by Grönwall if \(c_0\) is small. For the sup split Duhamel at \(t/2\): the old weighted forcing term is controlled by \(Ca(t)[M(t)-\varepsilon m]\); the old exponential term uses \(\|u^p\|_2\le\|u\|_\infty^{p-1/2}\|u\|_1^{1/2}\), with \(\|u\|_1\le C(M+\|u\|_\infty)\), so it is \(O_C(e^{-ct/2}(1+t)\lambda^p)\). The recent supremum is bounded by \(C\lambda^p t a(t)^p\) using \(L^\infty\) contraction and \(a(b)\lesssim a(t)\) for \(b\in[t/2,t]\). Dividing by \(\lambda a(t)\), its ratio is small because \(t a(t)^{p-1}\le\int_0^t a(b)^{p-1}db\). Choose the constant \(C\) in (Q2) large first, then \(c_0\) small, and use energy continuation under a bounded sup norm. Weighted finiteness for noncompact data follows by monotone approximation and bounded-time energy convergence as for (D4).

First prove (Q0) for bounded compact nonnegative velocity \(g\) with support away from \(\partial\Omega\); measurability is enough. By (Q2), for some small fixed \(s_0>0\) the solutions exist and satisfy (Q2) through \(2s_0 T\): the large-\(T\) limit of \(\lambda^{p-1}\int_0^{bT} a(t)^{p-1}dt\) at fixed \(b>0\) is \(N^{p-1} b^{2-p}/(2-p)\). Write
\[
   U_T(s,y)=T^{1/(p-1)}u(Ts,\sqrt T\,y),\qquad
   H_T(y)=\frac{2\log(\sqrt T\,|y|)}{\log T},\qquad \Omega_T=\{|y|>T^{-1/2}\}.
\]
We extend scaled functions by zero inside the hole. For a radial \(F\) on the plane let
\(\mathscr S_T(b) F(y)=S(Tb)(F(\cdot/\sqrt T)|_\Omega)(\sqrt T\,y)\) on \(\Omega_T\) and zero inside. Then
\[
 U_T(s)=\mathcal L_T(s)+\int_0^s\mathscr S_T(s-b)U_T(b)^p\,db,
 \qquad
 \mathcal L_T(s,y)=\varepsilon T^{1/(p-1)}S(Ts)g(\sqrt T\,y). \tag{Q3}
\]
There is no extra factor in the source integral under this rescaling. From (D2), \(\mathscr S_T\) is contractive in the positive \(H_T\)-mass.

We also need quantitative **unweighted** controls on \(\mathscr S_T\). For nonnegative radial \(F\), it is dominated by the scaled full-plane damped velocity kernel with input \(F\), by the same nonnegative half-line wave boundary comparison as (D1), since the full-plane solution has nonnegative trace at the obstacle. The full-plane kernel is
\[
 k(t,x)=\frac{e^{-t/2}}{2\pi}\,
   \frac{\cosh(\tfrac12\sqrt{t^2-|x|^2})}{\sqrt{t^2-|x|^2}}\,
   {\bf1}_{|x|<t}.
\]
One derivation is to remove damping by \(e^{t/2}\), use the two-dimensional free wave velocity kernel \(1/(2\pi\sqrt{t^2-|x|^2})\), and iterate the constant potential \(1/4\). Equivalently, on the cone inside, \((\partial_t^2-\Delta)(s^{2j-1})=(2j-1)2j\,s^{2j-3}\) for \(s=\sqrt{t^2-|x|^2}\); summation of the even cosh series gives the displayed solution, with the leading term carrying the free initial velocity and higher terms carrying zero initial data. This differentiation holds distributionally across the characteristic cone for the higher terms \(j\ge1\): using the variable \(q=t^2-|x|^2\), the wave operator on powers is \(4q\,d^2/dq^2+6\,d/dq\), and the derivatives of \(q_+^{j-1/2}\) in this combination are ordinary locally integrable \(q_+^{j-3/2}\) after multiplication by \(q\). Thus there is no new boundary measure. Integration gives \(\int k(t)=1-e^{-t}\), and \(\int |x|^2 k(t)\le4t\) by integrating the equation against \(|x|^2\) and solving the scalar inequality for its damped second derivative. These calculations are also valid by smooth approximation.

Put \(k_{T,b}(y)=T k(Tb,\sqrt T\,y)\). Then \(\mathscr S_T\) is contractive in \(L^1,L^\infty\) for signed radial inputs by positivity and comparison applied to \(|F|\). Uniformly for \(b\in[\zeta,B]\), \(\zeta>0\), the kernels \(k_{T,b}\) converge in \(L^1\) to \(G_b\), the free heat kernels. Indeed, where \(|x|\le t/2\) one has \(k(t,x)\le C t^{-1}e^{-c|x|^2/t}\); there the rescaled density tends to \(G_b\) by Taylor expansion of the square root, uniform on fixed compact \(y\)-sets and compact \(b\)-ranges. Where \(|x|>t/2\) the total mass is \(O(e^{-ct})\), by the change of variable \(s=\sqrt{t^2-r^2}\) in its radial integral. The same split proves
\[
 \|\mathscr S_T(b) F\|_\infty\le C_\zeta\|F\|_1+
               C e^{-c T\zeta}\|F\|_\infty,\qquad b\in[\zeta,B]. \tag{Q4}
\]
The scaled operator extends to radial \(L^1\) by contraction and density. For every fixed radial \(F\in L^1\),
\[
 \sup_{\zeta\le b\le B}\|\mathscr S_T(b)F-G_b*F\|_1\to0. \tag{Q5}
\]
To prove this first for bounded compact \(F\), compare \(\mathscr S_T(b)\) to the killed heat propagator on \(\Omega_T\). In (Q1) the physical data \(F(\cdot/\sqrt T)|_\Omega\) have weighted \(L^1\) norm \(O_F(T\log T)\) and \(L^2\) norm \(O_F(\sqrt T)\), so their scaled sup difference is \(O_{F,\zeta}(1/T)\). The mass tails of both propagators are uniformly small outside a large fixed ball: for the damped one dominate by \(\int k_{T,b} |F|\) and use the second moment above, and for heat by free heat. This upgrades the local sup difference to an \(L^1\) difference. The killed heat tends in \(L^1\) to free heat, uniformly \(0\le b\le B\), because the mass lost is at most \(\int |F(y)|\Pr_y(\sigma_{T^{-1/2}}\le B)dy\) including the discarded initial hole. The hitting probability tends to zero at each \(y\ne0\): trap Brownian motion in a fixed large circle first, use the logarithmic harmonic exit probability, then send the outer radius to infinity. Tonelli and dominated convergence apply, since hitting probability is at most one. Approximate a general radial \(L^1\) input by bounded compact ones and use contraction to obtain (Q5). In particular (Q5) is uniform for inputs from a compact set of \(L^1\). Finally for fixed bounded **nonnegative** radial \(F\), free domination and the \(L^1\)-kernel convergence give
\[
 \sup_{\zeta\le b\le B}\|(\mathscr S_T(b)F-G_b*F)_+\|_\infty
       \le o(1)\|F\|_\infty . \tag{Q6}
\]
This is one-sided; no two-sided uniform sup convergence near the shrinking Dirichlet hole is asserted.

## 2. The effective point source and the singular early forcing

For \(\zeta\le s\le B\) with \(\zeta>0\) fixed, the linear terms in (Q3) satisfy
\[
 \mathcal L_T(s)\longrightarrow 2m G_s \text{ in }L^1\text{ uniformly in }s,
 \qquad
 \sup_{\zeta\le s\le B}\|(\mathcal L_T(s)-2m G_s)_+\|_\infty\to0. \tag{Q7}
\]
Indeed (Q1) multiplied by \(\varepsilon T^{1/(p-1)}=T\log T\) gives \(O(1/T)\) sup error between the damped and killed heat initial terms. On any fixed scaled ball, the parabolic range of the quantitative Uchiyama kernel applies with incoming point in the support of \(g\) and outgoing \(x=\sqrt T y\). Its factor \(4h(x)h(z)/(\log (2Ts))^2\) times \(T\log T\) and the free kernel give the limit \(2mG_s(y)\) uniformly on fixed annuli, since \(h(\sqrt T y)/\log T\to1/2\) there. On the whole fixed ball \(h(\sqrt T y)/\log T\le1/2+O_R(1/\log T)\); this gives the one-sided upper convergence even near the hole. Additive errors in Uchiyama are exponentially small uniformly at bounded physical kernel points, hence vanish after multiplication by \(T\log T\); no relative estimate at a boundary point is required. The incoming compact support is a positive distance from the obstacle.

For the far-field upper bound on the same killed heat term, first exit the physical circle of radius \(T^{1/4}\). Starting from \(z\) in the support of \(g\), the probability to exit it before the unit disk is \(h(z)/\log(T^{1/4})\). At scaled \(|y|\) exceeding a fixed large radius, the remaining free transition density, at any residual time in \((0,BT]\), is bounded by \(C_B T^{-1}e^{-c_B|y|^2}\). Strong Markov shows a scaled sup tail \(C_B m e^{-c_B|y|^2}\). This proves the global one-sided assertion in (Q7). For the \(L^1\) assertion control the actual damped tail via its **weighted** second moment, not by integrating the sup difference over its full finite propagation support. Testing the linear damped equation with \(h\psi\) as in §3 of the critical companion gives
\(\int h\psi S(t)g\le C_g(1+t)\), since \(\int h S(t)g\le m\). Outside \(|y|>R\ge1\), \(H_T\ge1\), and scaling this moment gives a uniform \(C_{g,B}/R^2\) bound on the unweighted tail of \(\mathcal L_T\). Local convergence on annuli and uniform boundedness on compact balls now imply \(L^1\) convergence.

In the early stage \(0\le b\le 2s_0\), (Q2) gives \(\sup\int H_T U_T\le C_g\). When \(b\ge T^{-1/2}\), also \(\|U_T(b)\|_\infty\le C_g/b\), since \(\log(2+Tb)\ge \tfrac12\log T\) and \(\varepsilon T^A=\log T\). The unweighted bound \(\|U_T(b)\|_1\le C_g\) follows by splitting at radius \(T^{-3/8}\): outside it \(H_T\ge1/4\), and inside it the unweighted mass is \(O(T^{-3/4}/b)\). Thus
\(\|U_T(b)^p\|_1\le C_g b^{-(p-1)}\) for \(T^{-1/2}\le b\le2s_0\). This singularity is integrable.

The even earlier forcing does not have to satisfy this unweighted estimate. Its **time-integrated** scaled weighted mass up to \(b=\alpha\le2s_0\) is
\[
 \int_0^\alpha\int H_T U_T(b)^p\,dy\,db
 =\frac{2T^A}{\log T}\int_0^{\alpha T}\int h u(t)^p\,dx\,dt
 \le C_g\varepsilon^{p-1}\int_0^{\alpha T}a(t)^{p-1}\,dt. \tag{Q8}
\]
At fixed \(\alpha>0\) the last quantity has limsup \(O_g(\alpha^{2-p})\), and at \(\alpha=T^{-1/2}\) it is \(O_g(T^{-(2-p)/2})\). For a source contribution with lag \(s-b\ge\zeta_1>0\), its output sup is at most \(C_{\zeta_1,B}\) times (Q8), plus an exponentially small term: in physical variables (Q1) and the heat estimate give weighted smoothing with pullback weight \(T\log T/2\), now uniformly bounded after the \(1/(T\log T)\) decay. The physical \(L^2\) norms of the pulled back scaled early source are polynomial in \(T\), by (Q2) and \(\|u(t)\|_1\le C(M+\|u\|_\infty)\), so the exponential term is harmless. Its output weighted mass is at most (Q8) by positivity and (D2). At lag bounded below its unweighted \(L^1\) is then bounded by a constant times (Q8) plus \(o(1)\): split again at \(T^{-3/8}\), using the sup within that area and weight at least \(1/4\) outside. In particular at target times bounded away from zero the portion \(b<T^{-1/2}\) is \(o(1)\) in \(L^1\), and the entire portion \(b\le\alpha\) is \(O_{\zeta_1,B}(\alpha^{2-p})+o(1)\) in sup whenever its lag is bounded below. These estimates do not require a fixed uloc bound before the tiny boundary transient.

## 3. Convergence up to the point-source blowup time, including lifespan lower bound

Let \(V\) be the free heat mild solution from \(2m\delta_0\). The usual local proof can be given directly: in the norm \(\sup_{0<s<t}(s\|V\|_\infty+\|V\|_1)\), the free linear orbit \(2mG_s\) is bounded and splitting the Duhamel term at \(s/2\) bounds the nonlinear Lipschitz constant on a fixed ball by \(C t^{2-p}\). This uses \(\int_0^t s^{-(p-1)}ds<\infty\). Thus there is a positive unique mild solution in that class for small \(t\); continue it as a bounded classical solution at positive times up to its maximal \(L=L_p(2m)>0\). It is radial nonincreasing by positive iteration and radial convolution. Its finite lifespan follows, for example, by the backward-heat Jensen test after any fixed positive time: a global solution with positive fixed mass in a compact ball would require \(G_t*V(t_0)(0)\lesssim t^{-1/(p-1)}\), impossible since this convolution is \(\gtrsim t^{-1}\).

Decrease \(s_0\) so \(2s_0<L\), and compare (Q3) to the free heat mild formula on \(s\le2s_0\). For fixed \(\alpha>0\) and target \(s\in[\alpha,2s_0]\), suppress \(b<T^{-1/2}\) from the actual forcing at cost \(o(1)\) in \(L^1\) by (Q8), since its lag is at least \(\alpha/2\) for large \(T\). The remaining part \(b\le\alpha\) for either equation costs \(C\alpha^{2-p}\) by unweighted \(L^1\) contraction and the source bounds above. For \(b\ge\alpha\), use (Q5) on \(V(b)^p\), a compact family in radial \(L^1\), with a vanishing small-lag strip treated by contraction. The nonlinear difference costs \(C b^{-(p-1)}\|U_T(b)-V(b)\|_1\) in \(L^1\) because both sup norms are \(\lesssim b^{-1}\) there. With (Q7) this yields
\[
 e_T(s)\le C\alpha^{2-p}+o_{T,\alpha}(1)+
             C\int_\alpha^s b^{-(p-1)}e_T(b)\,db,\quad
 e_T(s)=\|U_T(s)-V(s)\|_1.
\]
Gronwall's factor is bounded independently of \(\alpha\) because \(p<2\). First \(T\to\infty\), then \(\alpha\downarrow0\), give convergence uniformly on compact time intervals away from zero up to \(2s_0\).

For any fixed \(B\in(2s_0,L)\), use an **amplitude-truncated** comparison solution \(\widetilde U_T\): it equals \(U_T\) through \(s_0\), after which its source in (Q3) is \(F_D(\widetilde U_T)=\min((\widetilde U_T)_+,D)^p\). This is an actual globally Lipschitz modified equation in energy on the scaled domain, with its earlier forcing history retained. Positivity follows by retaining the whole velocity Duhamel formula; no zero-velocity or zero-displacement restart at \(s_0\) is used. Its late \(L^1\) norm is bounded by contraction and Grönwall, since \(F_D(q)\le D^{p-1}q\) and the initial plus early forcing contribution at \(s\ge s_0\) is bounded by (Q7)–(Q8) and contraction on \(b\ge T^{-1/2}\). Choose \(D\) larger than both \(\sup_{[s_0,B]}\|V(s)\|_\infty+1\) and the uniform early \(\sup_{[s_0,2s_0]}\|U_T(s)\|_\infty+1\). \(V\) also solves the truncated equation after \(s_0\). In \(L^1\) the early forcing differences at target times \(s\ge s_0\) are \(o(1)\): remove \((0,\alpha)\) as above, and apply early \(L^1\) convergence and (Q5) on the remaining compact time range, dealing with short lags by contraction. Gronwall using the bounded Lipschitz constant of \(F_D\) then proves \(\widetilde U_T\to V\) in \(L^1\) uniformly on \([s_0,B]\).

To remove the cap, one needs an upper sup estimate, not just \(L^1\) convergence. At target times \(s\in[2s_0,B]\), split the mild comparison into early \(b<\alpha<s_0/2\), middle \(\alpha\le b\le s-\zeta\), and late \(s-\zeta<b<s\), with \(\zeta<s_0/2\). The initial terms satisfy (Q7). The early actual forcing contributes at most \(C_{s_0,B}\alpha^{2-p}+o(1)\) in sup by (Q8); the limiting early term need not be subtracted for an upper bound. The late actual part is bounded by \(\zeta D^p\) by sup contraction. In the middle, subtract \(V(b)^p\) from the actual source: (Q4) bounds the effect of this signed difference by \(C_\zeta\) times its \(L^1\) norm plus an exponentially small multiple of the bounded sup, and its \(L^1\) norm goes to zero uniformly in \(b\ge\alpha\). For the remaining nonnegative \(V(b)^p\), (Q6) gives the upper sup comparison with the free propagator, uniformly by the uniform sup bound for \(b\ge\alpha\). This proves
\(\limsup_T\sup_{2s_0\le s\le B}\|(\widetilde U_T(s)-V(s))_+\|_\infty=0\) by sending \(\alpha,\zeta\downarrow0\) after \(T\to\infty\). The chosen cap is inactive on this interval for all sufficiently large \(T\), and also on \([s_0,2s_0]\) by uniqueness and the early bound. Thus the actual \(U_T\) exists and converges in \(L^1\) on compact time intervals before \(L\). In particular \(\liminf T_\varepsilon/T\ge L\).

## 4. Lifespan upper semicontinuity: divergence criterion proved separately

Suppose along a subsequence \(T_\varepsilon/T\ge L+\beta\) with \(\beta>0\). On a fixed ball \(B_R\) centered at zero take a nonnegative smooth spatial cutoff equal to one, supported in \(B_{R+1}\) with derivatives confined away from zero, and a time cutoff equal to one on \([0,L]\) and vanishing by \(L+\beta/2\). Take their product to a sufficiently large integer power to make all first and second derivatives bounded by a constant times \(\phi^{1/p}\), where \(\phi\) is the powered product. The differential equation in scaled variables is \(T^{-1}U_{ss}+U_s-\Delta U=U^p\). Test it against \(H_T\phi\), which vanishes on the shrunken boundary. There is only the initial velocity term, \(T^{-1}\int H_T U_s(0)\phi(0)\ge0\), because initial displacement is zero. On the support of spatial cutoff derivatives, \(|\nabla H_T|\le C_R H_T\) uniformly for large \(T\). Since \(\Delta H_T=0\), the right-hand differentiated test is bounded by \(C H_T\phi^{1/p}\), including the damped second-time term \(T^{-1}\). The \(H_T\)-weighted measure of the compact spacetime support is uniformly bounded. Hölder gives \(\int H_T U_T^p\phi\le C(\int H_T U_T^p\phi)^{1/p}\), hence a uniform bound. Take an almost-everywhere convergent subsequence on countably many compact time subintervals of \((0,L)\) using §3, and apply Fatou with \(H_T(y)\to1\) for \(y\ne0\). We get
\[
 \int_0^L\int_{B_R} V(s,y)^p\,dy\,ds<\infty. \tag{Q9}
\]

Here is a direct proof that (Q9) contradicts the finite lifespan \(L\); no type-I theorem is assumed. The heat solution and its powers are radial nonincreasing. For a nonnegative radial nonincreasing function \(F\), integrating any translate of the indicator of \(B_R\) against \(F\) gives at most its integral over the centered \(B_R\); this follows by layer cake from ball intersection volume. Therefore \(\int_{B_R} G_t*F\le\int_{B_R}F\). Apply this in the mild formula to get \(\int_{B_R}V(s)\le2m+\int_0^s\int_{B_R}V^p\). By (Q9) the supremum of \(L^1\) norm on all translates of \(B_R\) is thus uniformly bounded for \(s<L\). The nonnegative heat equation with \(p<2\) has a common positive local lifespan for all data with bounded such uniformly-local norm: on \(0<t\le1\), \(\|G_t*F\|_{1,\mathrm{uloc}}\le\|F\|_{1,\mathrm{uloc}}\) by Tonelli under translations, and \(\|G_t*F\|_\infty\le C_R t^{-1}\|F\|_{1,\mathrm{uloc}}\) by covering with fixed balls and Gaussian decay. The same \(t/2\) Duhamel split used for the Dirac solution gives a contraction in \(\sup_{t\le\tau}(t\|U(t)\|_\infty+\|U(t)\|_{1,\mathrm{uloc}})\) with small nonlinear factor \(\tau^{2-p}\). Uniqueness there follows by the same estimates on short intervals (the factor is integrable at zero). Restarting the limit solution at times tending to \(L\) gives a common positive continuation time and contradicts its maximal lifespan. This proves \(\limsup T_\varepsilon/T\le L\), completing the compact-data proof without assuming a general blowup-times continuity principle.

## 5. All data in the published radial class

Use compact bounded truncations \(g_k=g\,{\bf1}_{1+1/k<r<k,\ g\le k}\) and \(r_k=g-g_k\). Then \(m_k=\int h g_k\uparrow m\), \(N(r_k)=\|r_k\|_2+\int h r_k\to0\), and comparison gives \(\limsup T_\varepsilon(g)/T\le L_p(2m)\) by the compact theorem and continuity of \(L_p(2m_k)=(2m_k)^{-1/A}L_p(1)\). For lower bound fix \(\eta>0\). By convexity,
\[
 (a+b)^p\le \alpha_1 a^p+\alpha_2 b^p,\qquad
 \alpha_1=1+\eta,\quad
 \alpha_2=(1+1/\theta)^{p-1},\quad
 \theta=(1+\eta)^{1/(p-1)}-1.
\]
The sum of the two nonnegative radial solutions with velocities \(\varepsilon g_k,\varepsilon r_k\) and source coefficients \(\alpha_1,\alpha_2\) is a supersolution by linear velocity positivity. Thus the actual lifespan is at least the minimum of their lifespans. Multiplying each solution by \(\alpha_i^{1/(p-1)}\) converts its source to \(u^p\), scales its velocity by the same constant, and does not change its lifespan. The compact part has limit ratio \(\alpha_1^{-1/(2-p)} L_p(2m_k)\) by the compact theorem and \(\frac{T(\epsilon b)}{T(\epsilon)}\to b^{-1/A}\) for fixed \(b>0\). For the remainder, given any fixed target \(B'>2L_p(2m)\), choose \(k\) sufficiently large at fixed \(\eta\) so that (Q2) for the scaled remainder certifies existence through \(B'T\): the controlling expression converges to \(\alpha_2 N(r_k)^{p-1}(B')^{2-p}/(2-p)\), which can be made less than \(c_0\). Also choose \(k\) large so the compact limit ratio is \(<B'\). Taking \(\varepsilon\downarrow0\) at fixed \(k,\eta\) then gives the lower bound \(\alpha_1^{-1/(2-p)} L_p(2m_k)\ge \alpha_1^{-1/(2-p)} L_p(2m)\). Send \(\eta\downarrow0\). This covers the full nonnegative radial class and finishes (Q0). All comparisons are of positive displacement functions via the initial-velocity propagator, not instantaneous signed velocity comparisons.

## Audit priorities

First check the rescaled small-time separation in (Q8), the weighted tail of the massive linear orbit in (Q7), and why (Q6) is only one-sided. Then check removal of the amplitude cap and the distinct upper semicontinuity proof using the centered-ball mass inequality. The upper proof must establish local spacetime divergence itself; it may not simply assume Type I behavior or pass the limit through a blowup time.
