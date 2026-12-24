# The printed Fourier potential also violates the pointwise maximum principle

Short supplement to the frozen separated-ball theorem on [Maz’ya, Problem 21](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=13). Use its notation, including \(q=p/(p-1)\), \(1<p<\infty\), \(A=\{e_i-e_j:i\ne j\}\subset\mathbb Z^N\), \(s=N(N-1)\), and the ball unions \(K_L\) and their equilibria \(\mu_L\). Then for every such \(p\), in any fixed ambient dimension \(d\ge1\),
\[
 \sup_{x\notin K_L}V_q^{\mu_L}(x)
   \ \ge\ c_{p,d}\sqrt{s}\,\sup_{x\in K_L}V_q^{\mu_L}(x)>0
\]
for each sufficiently large \(N\) and then sufficiently large \(L\) depending on \(N\). Both suprema are ordinary pointwise suprema of the continuous printed potential. Thus the comparison is to the actual maximum on the entire conductor, not just its equilibrium average. For these particular examples the amplification has order \(\sqrt{s}\).

For an arbitrary fixed \(a\in\mathbb Z^N\), Fourier inversion at \(L(b\cdot a)e+x\) inserts the torus factor \(z_L(\xi)^{-a}\) into the nonlinear multiplier average. The local Fourier convergence of the actual minimizing arrays and two-scale averaging, followed by the uniform \(q\)-energy tail tightness, give
\[
 \lim_{L\to\infty} V_q^{\mu_L}(L(b\cdot a)e+x)
    =s^{-q}\,c(a)\,V_q^\nu(x),
 \qquad
 c(a)=\int_{\mathbb T^N}|P_N|^{q-1}P_N\,z^{-a}\,dz ,
 \tag{1}
\]
locally uniformly in \(x\). Here \(\nu\) is the equilibrium on the unit ball. More explicitly, truncate to \(|\xi|\le R\) with a continuous cutoff for the averaging. At that truncation the oscillatory test \(e^{2\pi i\xi\cdot x}\) is uniformly Lipschitz in \(x\), after integration against a multiplier with the uniformly bounded \(L^1\) norm \(\int|\widehat\mu_L|^q\). Pointwise convergence plus equicontinuity gives uniform convergence on each compact set for the truncation. The error outside the cutoff is uniformly bounded by the \(q\)-energy tail, independently of \(x\); the mixed limit has the same integrable tail control. This proves (1).

By permutation symmetry \(c(a)\) is the same for each \(a\in A\). Summing over \(a\in A\) gives
\(\int |P_N|^{q-1}P_N\overline{P_N}=M_{q+1,N}\), so this coefficient is \(M_{q+1,N}/s>0\). At \(a=0\), the coefficient is \(S_{q,N}\). The continuous \(V_q^\nu\) has positive maximum on the unit ball \(B\), since its integral against \(\nu\) is \(D_q(\nu)>0\); let \(x_*\in B\) be a maximizing point. The same fixed \(x_*\) is outside the translated union \(K_L\) for large \(L\). Taking maxima over \(x\in B\) and the finitely many \(a\in A\) in (1) gives
\[
 \lim_{L\to\infty}\frac{V_q^{\mu_L}(x_*)}{\sup_{x\in K_L}V_q^{\mu_L}(x)}
      =\frac{s S_{q,N}}{M_{q+1,N}}\asymp_p N .
\]
The last assertion is the strict positive signed exponential moment in the main proof, valid for every \(q>1\). For the upper bound on the amplification of this family, \(\|V_q^{\mu_L}\|_\infty\le\int|\widehat\mu_L|^q\) and \(\sup_{K_L}V_q^{\mu_L}\ge D_q(\mu_L)\); the two asymptotic energies in the main proof show their quotient is \(O_{p,d}(N)\). No universal upper for all ball unions is asserted. This upgrade specifically concerns the printed degree-\(q\) potential, not a pointwise supremum on \(K\) for the possibly nonsmooth degree-\((q-1)\) potential.
