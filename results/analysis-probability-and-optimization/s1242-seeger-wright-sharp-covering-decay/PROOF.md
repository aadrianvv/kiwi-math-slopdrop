# The sharp covering-dimension versus Fourier-decay tradeoff for lacunary Hardy bounds

For a compactly supported finite measure \(\mu\) on \(\mathbb R^d\), write \(\mu_r=(y\mapsto ry)_*\mu\) and \(M_\mu f=\sup_{k\in\mathbb Z}|\mu_{2^k}*f|\). Let \(N_F(\rho)\) denote the number of radius-\(\rho\) balls needed to cover \(F\).

**Theorem.** Fix \(d\ge1\) and \(0<D\le d\). Under \(N_{\operatorname{supp}\mu}(\rho)\lesssim \rho^{-D}\) for \(0<\rho<1\), the sharp universal Fourier-decay threshold for \(M_\mu:H^1\longrightarrow L^{1,\infty}\) is \(D/2\), with the threshold included. More precisely:

- The positive bound at \(|\widehat\mu(\xi)|\lesssim(1+|\xi|)^{-D/2}\) is due to Seeger–Wright for \(D<d\), and follows by the same proof for \(D=d\).
- For *every* \(0<\epsilon<D/2\), there is a fixed compactly supported singular probability measure with
\[
 N_{\operatorname{supp}\mu}(\rho)\lesssim\rho^{-D},\qquad
 |\widehat\mu(\xi)|\lesssim (1+|\xi|)^{-\epsilon},
\]
for which one fixed smooth, mean-zero, compactly supported \(H^1\) test \(f\) has
\[
 \limsup_{\lambda\downarrow0}
 \frac{\lambda|\{M_\mu f>\lambda\}|}{(\log(2+1/\lambda))^\beta}=\infty
 \qquad(0\le\beta<1).
 \tag{1}
\]
In particular no weak \(L(\log L)^\beta\) bound holds for these measures in the sense of a right-hand distribution bound \(C\int (|f|/\lambda)\log^\beta(2+|f|/\lambda)\).

The older baseline is Seeger–Wright (2011), [*Problems on averages and lacunary maximal functions*, Thm 1.1, (1.1)–(1.2), and open problem (d)](https://people.math.wisc.edu/~aseeger/papers/sw-marc.pdf#page=2). Their \(s\) is our codimension \(d-D\), and \(p=2\) in (1.2) is Fourier decay of order \(D/2\). The counterexample proves sharpness of that **power** for every support-covering bound \(D\); it does not contradict the theorem with both hypotheses. It also gives counterexamples to their open question (d) about weak \(L\log\log L\) from the regularity condition (1.2) *alone*: take \(p=2\), \(s=d-2\epsilon>0\), disregard (1.1), and use (1). In fact this gives a single example for every subcritical prescribed smoothing exponent. The negative answers to Wright's original unrestricted 2016 [Problems 14 and 15](https://grafakos.missouri.edu/preprints/Problems6.pdf#page=15) are not new: see Zhou [arXiv:2610.21197 Thm 1.1, Remark 3.2](https://arxiv.org/pdf/2610.21197) (decay \(1/8\), regular and some singular examples) and Cen–Hong–Wu [arXiv:2610.23563 Thm 1.1](https://arxiv.org/pdf/2610.23563v1) (decay every \(\epsilon<1/2\), much stronger finite-family constants, without a specified small support-covering bound). Zhou's quantitative test also already violates weaker Orlicz estimates in its decay range. Our new claim is the full support-dimension/decay sharpness with (1), not a new resolution of Problems 14–15 per se. No priority is claimed for the \(D=d\) positive side or for a weak \(L^1\) estimate at \(\epsilon=d/2\).

Related work: the first version of [Fu–Wang–Zhu, arXiv:2612.01991v1](https://arxiv.org/abs/2612.01991v1), subsequently withdrawn, claimed counterexamples with prescribed Hausdorff and Fourier dimension. Those dimensions do not give the uniform upper covering estimate used here. The novelty claim here is for that uniform covering hypothesis and the displayed divergence for one fixed smooth test; it is not the first comparison of Fourier and Hausdorff dimensions in this problem.

## 1. The positive endpoint, including the zero-codimension convention

For \(D<d\), apply Seeger–Wright (1.1)–(1.2) with \(s=d-D\) and \(p=2\), the latter by Plancherel on each annular cutoff. The printed theorem says \(0<s\le d\), but its §2 proof directly gives \(s=0\) when \(D=d\). Specifically, the atomic decomposition (2.1) is independent of \(s\); the exceptional region estimate in (2.3) only uses the compact-support cover \(N(\rho)\lesssim \rho^{-d}\) and the geometric sum with exponent \(d-s>0\). The small scales (2.5) only use \(L^2\) boundedness, valid for positive Fourier decay. In the large-scale square function (2.6)–(2.7), both summations of the geometric factor use \((d-s)(p-1)>0\), not \(s>0\), and the threshold \(2^{(d-s)\tau(Q)}2^{sL(Q)}\) is set with \(s=0\). Thus the positive threshold is a direct consequence of the published proof in every claimed dimension.

## 2. Compact fractal templates with three quantitative properties

Fix the desired \((D,\epsilon)\). Choose numbers \(a,t,u,b\) with
\[
 2\epsilon<a<D,\qquad 0<t<a<u<D,\qquad 2t-u>2\epsilon,\qquad
 \epsilon<b<a/2.
 \tag{2}
\]
There exists a compact \(F\subset B(0,1)\) with a probability measure \(\sigma\) supported on it and constants such that
\[
 N_F(\rho)\le C\rho^{-u},\qquad
 \sigma(B(z,\rho))\le C\rho^t,\qquad
 |\widehat\sigma(\xi)|\le C(1+|\xi|)^{-b}.
 \tag{3}
\]
Here is an explicit existence argument for these simultaneous properties. Choose \(H\in(0,1/2)\) small enough that \(\gamma_0=aH<1\), and a two-interval Cantor set \(E\subset[1,2]\) of dimension \(\gamma_0\) with its equal-weight Cantor probability \(\omega\). It has a covering bound \(C r^{-\gamma_0}\) and ball masses at most \(Cr^{\gamma_0}\) by the uniform construction and gap at each level. Let \(X\) be \(d\)-dimensional fractional Brownian motion with Hurst index \(H\), independent in the \(d\) components, and take \(F=X(E)\), \(\sigma=X_*\omega\) before rescaling. A.s. \(\vartheta\)-Hölder regularity, with \(\gamma_0/\vartheta<u\) and \(\vartheta<H\), proves the covering bound. For the Fourier bound use Shieh–Xiao (2006), [*Images of Gaussian Random Fields: Salem Sets and Interior Points*, Thm 2.8, Cor. 2.10 proof (2.37)](https://www.stt.msu.edu/~xiaoyimi/ShiehXiaoRevised.pdf#page=10), applied to the pushforward of this very measure and a Frostman exponent \(\gamma<\gamma_0\) with \(\gamma/(2H)>b\). The fBm spectral density is proportional to \(|\lambda|^{-1-2H}\), so their (2.8) holds with index \(H\). The power in (2.37) absorbs its logarithm.

For the t-Frostman bound, order \(s_1<\dots<s_n\) in \(E\), and \(s_0=0\). Conditionally on the earlier values \(X(s_j)\), the conditional covariance of \(X(s_i)\) is at least \(c(s_i-s_{i-1})^{2H} I_d\). Indeed the contribution of the driving Brownian noise on \((s_{i-1},s_i)\) in the Mandelbrot–Van Ness representation is independent of all earlier values, has kernel \(c_H(s_i-v)^{H-1/2}\), and has the asserted variance. Thus
\[
 \mathbf E\,\sigma(B(z,r))^n
 \le n!\int_{s_1<\cdots<s_n}
       \prod_{i=1}^n \min\{1,Cr^d(s_i-s_{i-1})^{-Hd}\}\,d\omega^n
 \le C_n r^{na}.
\]
The last bound integrates successively from \(s_n\) downward, because \(\int\min\{1,Cr^d|s-v|^{-Hd}\}\,d\omega(s)\le Cr^a\) uniformly in \(v\): split at \(r^{1/H}\), sum geometric shells using \(\gamma_0< Hd\), and use the \(\gamma_0\)-Frostman bound. Fixing \(n\) with \(n(a-t)>d\), Markov and a union bound over a dyadic radius-\(r\) net in a bounded cube are summable along \(r=2^{-j}\). Work on every fixed integer cube and use stochastic continuity of the sample path to get an a.s. bounded range over \(E\); enlargement by a constant covers all ball centers and arbitrary radii. Fix a realization with all three bounds, and translate/rescale it into \(B(0,1)\). This proves (3).

## 3. Hard-core discretization without a Fourier alias

Pick a number \(B\) such that
\[
          1<B< (t-u/2)/\epsilon;
\]
this is possible by (2). In this section \(m\) is a large positive integer. Let \(\Pi_m\) be a Poisson process of intensity measure \(m^t\sigma\), and retain a point \(x\) if no other point lies within distance \(1/(10m)\). The retained points have mutual distance \(>1/(10m)\) almost surely after changing \(\le\) versus \(<\) in the rule if needed. Define their random weighted measure by
\[
 \eta_m=m^{-t}\sum_{x\ {\rm retained}}
            \exp\!\big(m^t\sigma(\overline B(x,1/(10m)))\big)\,\delta_x.
\]
The exponential weights are in \([1,C]\) by (3), and Campbell–Mecke gives \(\mathbf E\eta_m=\sigma\) exactly, using the same closed-ball rule in the weight and isolation test.

Reveal the restrictions of \(\Pi_m\) to the half-open side-\(1/m\) lattice cubes intersecting \(F\). There are \(O(m^u)\) such cubes, since each radius-\(1/m\) cover ball meets only boundedly many cubes. These variables are independent. Replacing one of them changes retained points only in its \(1/(10m)\) neighborhood, where the number of retained points in either configuration is bounded by a dimensional constant by separation. The weights of surviving points are deterministic functions of their locations. Thus each real or imaginary Fourier coordinate of \(\eta_m\) has bounded differences at most \(C m^{-t}\), and concentration gives
\[
 \mathbb P\big(|\widehat\eta_m(\xi)-\widehat\sigma(\xi)|>v\big)
 \le 4\exp(-c v^2 m^{2t-u}).
\]
Also deterministically the count is \(O(m^u)\) and \(\eta_m(\mathbb R^d)\lesssim m^{u-t}\). The two Fourier transforms are therefore Lipschitz with constants \(O(1+m^{u-t})\). For any fixed \(L\), take a net of mesh \(m^{-2d-2}\) in \(|\xi|\le m^L\), which has polynomial cardinality. With \(v=C_Lm^{u/2-t}\sqrt{\log m}\), a union bound and the Lipschitz errors give a deterministic realization with this Fourier error up to a constant on the entire ball. In particular its mass is \(1+o(1)\); it has at least \(c m^t\) retained points, each of mass at least \(m^{-t}\).

Let \(\tau_m=(\eta_m/\eta_m(\mathbb R^d))*\sigma_{m^{-B}}\), using this realization. It is singular, being supported on a finite union of translates of a scaled Lebesgue-null set by \(u<d\). Its components are supported in radius \(m^{-B}\) balls centered at the retained points, and each has mass at least \(cm^{-t}\). The Fourier bound is uniform in \(m\):
\[
 |\widehat\tau_m(\xi)|\le C(1+|\xi|)^{-\epsilon}.
 \tag{4}
\]
Indeed for \(|\xi|\le m^L\) use the net estimate and \(|\widehat\sigma(m^{-B}\xi)|\le C(1+m^{-B}|\xi|)^{-b}\). The contribution of the error to \((1+|\xi|)^\epsilon|\widehat\tau_m(\xi)|\) is \(O(m^{u/2-t+B\epsilon}\sqrt{\log m})=o(1)\), because \(b>\epsilon\). The expectation term uses (3). For \(|\xi|>m^L\), bound the normalized discrete transform by one and choose \(L>Bb/(b-\epsilon)\), so that \(m^{Bb}|\xi|^{\epsilon-b}\) is uniformly bounded.

Its support has uniform covering \(N_{\operatorname{supp}\tau_m}(\rho)\lesssim\rho^{-u}\). If \(\rho\ge m^{-B}\), it lies in the \(m^{-B}\)-thickening of \(F\) and (3) applies up to a dimensional cover constant. For \(\rho<m^{-B}\), cover the \(O(m^u)\) translated scaled copies separately, with total \(O(m^u(m^{-B}/\rho)^u)=O(\rho^{-u})\). These are genuine support covers, not averaged mass bounds.

## 4. One measure and one signed test

Let \(v_j=(1+2^{-j-3}) e_1\), \(s_j=2^{-j-9}\), for \(j=1,2,\ldots\). Map each \(\tau_{m_j}\) into \(v_j+s_j\operatorname{supp}\tau_{m_j}\), writing the resulting probability \(\gamma_j\). Our choices put every block in a ball of radius \(2s_j\), in the annulus \(1\le |x|\le 9/8\), and each block is at positive distance at least \(c s_j\) from the union of all other blocks, with a dimensional constant \(c>0\). Choose geometric positive weights \(w_j\) summing to one with \(\sum_j w_j s_j^{-\epsilon}<\infty\), and integers \(m_j\) sufficiently large with \(\log m_j\ge \exp(j^2)\).

The fixed measure \(\mu=\sum_j w_j\gamma_j\) is carried by a compact null set: the union of block supports together with the single accumulation point \(e_1\). For the Fourier bound, translations are harmless, and (4) gives \(|\widehat\gamma_j(\xi)|\lesssim s_j^{-\epsilon}(1+|\xi|)^{-\epsilon}\). For the cover, the blocks with \(s_j<\rho\) and the accumulation point all lie in a single \(O(\rho)\)-ball. The others cost at most \(C\sum_{s_j\ge \rho}(s_j/\rho)^u=O(\rho^{-u})\), hence \(O(\rho^{-D})\).

Take a smooth \(0\le\varphi\le1\) equal to one on \(B(0,1)\) and zero outside \(B(0,2)\), and fix \(f(x)=\varphi(x)-\varphi(x-6e_1)\). This is a constant multiple of a single \(H^1\) atom and independent of \(j\). For a retained center \(x_i\) in block \(j\), put \(z_i=v_j+s_j x_i\). Use all integers \(k\) satisfying
\[
        2^k s_j \ge C_0 m_j,\qquad
        2^k s_j m_j^{-B}\le 1/4,
\]
where \(C_0\) is a fixed sufficiently large constant. There are at least \(c_B\log m_j\) such integers. For \(x\in B(2^k z_i,1/4)\), the corresponding blob is wholly in the positive plateau of \(f(x-\cdot)\). All other parts of \(\mu_{2^k}\) are disjoint from both bump supports of that function: centers in the same block are separated by at least \(2^k s_j/(10m_j)\), their blob radii are at most \(1/4\), and all other blocks have support distance at least \(c 2^k s_j\) from the entire block. Thus
\[
        \mu_{2^k}*f(x)\ge c w_j m_j^{-t}.
\]
These balls are disjoint at fixed \(k\) by separation, and across the allowed \(k\)'s by the annulus \(1\le |z_i|\le 9/8\) and large minimum \(k\). There are at least \(c m_j^t\log m_j\) balls. Setting \(\lambda_j\) to half the preceding lower bound yields
\[
          \lambda_j|\{M_\mu f>\lambda_j\}|\gtrsim w_j\log m_j.
\]
As \(\log(2+1/\lambda_j)\lesssim\log m_j\), our choice of \(m_j\) and geometric \(w_j\) prove (1) for every fixed \(0\le\beta<1\), with the same \(\mu,f\).

## 5. Strictly beyond the ambient threshold: weak \(L^1\) (optional)

The Fourier condition of order \(\epsilon>d/2\) even yields weak \(L^1\), by a standard compact-kernel Calderón–Zygmund argument. In detail, Plancherel gives a compactly supported density \(h\in L^2\) and \(\|h(\cdot-y)-h\|_2\lesssim |y|^\theta\) for \(0<\theta<\min(1,\epsilon-d/2)\). Use the ordinary \(L^1\) decomposition at \(\lambda\), with \(g=O(\lambda)\) and mean-zero \(b_Q\) on disjoint-interior cubes, \(\|b_Q\|_1\lesssim\lambda |Q|\), \(\sum\|b_Q\|_1\lesssim\|f\|_1\). Outside enlarged bad cubes, only \(Q\) with \(\ell(Q)\lesssim 2^k\) contribute at scale \(2^k\). At any given \(x\), these supporting cubes are inside \(B(x,C2^k)\), so the sum of their \(\|b_Q\|_1\) is \(O(\lambda 2^{kd})\). Weighted Cauchy–Schwarz in the cube sum, followed by integration, bounds its squared \(L^2\) norm by
\[
 C\lambda 2^{kd}\sum_{\ell(Q)\lesssim2^k}
              \|h_{2^k}*b_Q\|_2^2/\|b_Q\|_1 .
\]
Cancellation and the translation bound give \(\|h_{2^k}*b_Q\|_2\lesssim 2^{-kd/2}(\ell(Q)/2^k)^\theta\|b_Q\|_1\). Sum in \(k\), use the geometric series, and apply Chebyshev to the supremum, bounded by the square function. The exceptional cubes and \(g\) satisfy the ordinary weak-\(L^1\) bounds. This standard upper argument does not address \(\epsilon=d/2\) for \(L^1\); the critical positive conclusion here is exactly the Hardy-space one.
