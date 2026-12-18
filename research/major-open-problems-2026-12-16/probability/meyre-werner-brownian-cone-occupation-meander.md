# Small cone occupation selects the cone meander

Independently checked companion to [the Brownian cone occupation asymptotic](meyre-werner-brownian-cone-occupation-sharp-cdf.md). This companion uses exactly the Lipschitz spherical cone hypotheses and notation of the CDF theorem. It is not needed for that theorem and gives no pointwise scalar density asymptotic.

## 1. Statement

Let \(D=\mathbb R^d\setminus C\), and use \(\alpha,v_*,c=\langle v_*,1\rangle_\gamma\) and the hard OU semigroup \(K_\ell\) of the CDF theorem. For \(\delta\in(0,1)\) let \(L=\log(1/\delta)\) and let \(M_\delta\) be the probability measure of the marked path \((\sqrt{t}\,X_{\log(t/\delta)})_{\delta\le t\le1}\) given by the following unnormalized initial and survival law, divided by \(c\):
\[
 \delta^{-\alpha} v_*(x)\gamma(dx)\,\mathbb P_x\bigl(X_{[0,L]}\in\cdot,\ \tau_D>L\bigr), \tag{1}
\]
where \(\tau_D\) is the exit time from \(D\). This has mass \(c\) since \(K_Lv_*=e^{-\alpha L}v_*\) and \(K_L\) is self-adjoint. These segments form the hard cone meander law, with a mixture over ground components if \(D\) has more than one.

As \(u\downarrow0\), the law of \(B_{[\delta,1]}\) conditional on \(A_1\le u\) converges in total variation to \(M_\delta\) for every fixed \(\delta>0\). The whole conditional path on \([0,1]\) converges weakly in the uniform topology to the unique law with these segments and value zero at time zero. Jointly, \(A_1/u\) conditional on \(A_1\le u\) converges to an independent \({\rm Beta}(\alpha,1)\) variable. If \(D\) is connected, the terminal density of the meander with respect to Lebesgue measure is proportional to \(r^p\phi(\omega)e^{-r^2/2}\), with \(\phi\) the first positive angular eigenfunction and \(p=2\alpha\).

[Garbit (2009)](https://arxiv.org/abs/0811.4079) obtains the hard cone meander by approaching the vertex from a smooth convex cone and conditioning on hard survival. In one dimension, [Aurzada–Schickentanz (2022)](https://doi.org/10.1016/j.spa.2022.01.007), extending Benjamini–Berestycki, study a related finite occupation budget below a barrier, giving the local, unscaled long-time limit. The present claim is the macroscopic path limit by shrinking occupation conditioning for general Lipschitz spherical cones, and the uniform-in-events segment convergence. Formula (1) specifies the entire limit without requiring the near-vertex hard-survival definition as an assumption.

## 2. The exponentially weighted path limit

For \(t>0\) let \(F_t(a)=\mathbb E[e^{-t A_1};\,B_{[\delta,1]}\in a]\), a finite measure on path segments. By joint Brownian scaling this is the law weighted by \(e^{-A_t}\) of \((t^{-1/2}B_{tr})_{\delta\le r\le1}\). With \(S=\log t\) and \(s=S+\log\delta\), its path window is the OU segment \((X_{s+v})_{0\le v\le L}\), mapped to \(r\mapsto \sqrt r\,X_{s+\log(r/\delta)}\). Its incoming weighted density is \(P_{0,s}^*\psi\) from the CDF theorem. There, (8) proves \(e^{\alpha s}P_{0,s}^*\psi\to v_*\) in \(L^2(\gamma)\), hence in \(L^1(\gamma)\). After multiplication by \(t^\alpha\), replacing that incoming density by \(\delta^{-\alpha}v_*\) costs vanishing total variation uniformly over segment events.

For the limiting incoming density, the remaining soft path weight is \(\exp(-e^s\int_0^L e^v{\bf1}_C(X_v)\,dv)\). It decreases to the hard survival indicator as \(s\to\infty\) up to the null sets described in the CDF theorem. For the associated path measures the total variation of their difference is their mass difference because the soft weight dominates the hard one. Dominated convergence therefore gives
\[
 t^\alpha F_t\ \longrightarrow\ c M_\delta\quad\text{in total variation}. \tag{2}
\]

## 3. A positive measure-valued Tauberian sandwich

For \(\lambda>0\), write \(\mu_\lambda\) for the measure \(\lambda^\alpha\mathbb P\) pushed forward by \((B_{[\delta,1]},\lambda A_1)\). For every fixed integer \(k\ge1\), (2) with \(t=k\lambda\) gives
\[
 \int e^{-kx}\mu_\lambda(\,\cdot\,,dx)\ \longrightarrow\ k^{-\alpha} c M_\delta
 \quad\text{in total variation}. \tag{3}
\]
The reference locally finite measure \(\sigma(dx)=x^{\alpha-1}dx/\Gamma(\alpha)\) on \(x>0\) has these Laplace integrals \(k^{-\alpha}\). For any \(h>0\) and error \(\epsilon>0\), bracket \({\bf1}_{[0,h]}(x)\) above and below by polynomials in \(y=e^{-x}\) with zero constant term and \(\sigma\)-integral gap at most \(\epsilon\). To construct the bracket, use continuous lower and upper cutoffs in \(y\), both zero near zero and differing only near the threshold \(e^{-h}\). Their \(\sigma\)-integral gap can be arbitrarily small since \(\sigma\) has no atom at \(h\). Divide the cutoffs by \(y\), approximate uniformly by polynomials on \([0,1]\), and add/subtract the uniform error before multiplying by \(y\). The extra integral bounds are finite because \(\int e^{-x}\sigma(dx)=1\). The same bracketing works for the strict endpoint.

Apply (3) to the polynomials and use positivity to sandwich \(\mu_\lambda(E\times[0,h])\) uniformly over Borel segment events \(E\). This proves
\[
 \mu_\lambda(\,\cdot\,,[0,h])\ \longrightarrow\
 \frac{c h^\alpha}{\Gamma(1+\alpha)}M_\delta\quad\text{in total variation}. \tag{4}
\]
Take \(\lambda=1/u\), \(h=1\), and normalize. Allowing \(0<h\le1\) also proves the claimed independent budget law for every segment.

## 4. Tightness at time zero

For \(0\le a\le b\), the operator norm of the soft evolution satisfies
\[
 \|P_{a,b}\|_{2\to2}\le C e^{-\alpha(b-a)}. \tag{5}
\]
For unit steps use \(\|P_{r,r+1}\|\le e^{-\alpha}+C e^{-\epsilon_0 r}\) from (6) of the CDF theorem and multiply the normalized factors: the errors are summable uniformly in \(r=a+j\ge j\). On a remaining step of length less than one the norm is at most one by domination by the free contraction; this costs at most \(e^\alpha\) in (5).

Consider \(u=1/\lambda\) and \(S=\log\lambda\). For a dyadic physical window \(I_m=[2^{-m-1},2^{-m}]\) let \(s_m=S-(m+1)\log2\). When \(s_m\ge0\), the event \(\sup_{I_m}|B|>\eta\) implies that the Lamperti path on \([s_m,s_m+\log2]\) exceeds \(\eta 2^{m/2}\) in norm after the scaling of §2. On this block the nonnegative weighted event kernel is bounded by the corresponding *unweighted* OU event kernel. Its \(L^1(\gamma\otimes\gamma)\) mass is bounded by \(Ce^{-c_0\eta^2 2^m}\) from the stationary Gaussian and Brownian maximal bounds on a fixed interval. Its \(L^q\) norm is bounded for some \(q>2\) by the free kernel (take \(q=9/4\) for length \(\log2\)). Interpolation thus gives operator norm at most \(Ce^{-c_1\eta^2 2^m}\). Use (5) on both sides of this block and Cauchy–Schwarz with \(\psi,1\) to conclude
\[
 \lambda^\alpha\mathbb E[e^{-\lambda A_1};\,\sup_{I_m}|B|>\eta]
 \le C'e^{-c_1\eta^2 2^m}\qquad(s_m\ge0). \tag{6}
\]
The joint scaling from §2 justifies the factor \(\lambda^\alpha\): the two outside semigroup lengths sum to \(S-\log2\).

If \(s_m<0\), the whole physical window is contained in \([0,2/\lambda]\), whose unweighted Brownian max tail is \(Ce^{-c_2\lambda\eta^2}\). On \(A_1\le1/\lambda\), the soft factor \(e^{-\lambda A_1}\) is at least \(e^{-1}\); the CDF theorem also gives \(\mathbb P(A_1\le1/\lambda)\asymp\lambda^{-\alpha}\). Therefore (6), summation over the dyadic windows inside \([0,\delta]\) (enlarge \(\delta\) to a dyadic endpoint) and the early ordinary max bound show
\[
 \lim_{\delta\downarrow0}\limsup_{\lambda\to\infty}
 \mathbb P(\sup_{[0,\delta]}|B|>\eta\mid A_1\le1/\lambda)=0.
\]
Together with segment tightness from (4) this proves tightness in \(C([0,1];\mathbb R^d)\) and all subsequential limits have the specified consistent segments. The joint budget coordinate is already tight on \([0,1]\), so (4) identifies independence in every whole-path limit. Finally, for connected \(D\) the hard ground eigenspace is simple by positivity improvement of the killed heat kernel, so \(v_*\) is proportional to the Gaussian hard ground function \(r^p\phi\); (1) and self-adjointness identify the stated endpoint density.
