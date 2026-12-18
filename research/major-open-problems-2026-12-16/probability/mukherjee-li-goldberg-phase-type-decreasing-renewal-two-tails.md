# Exact two-sided QED tails at every abandonment rate for phase-type laws with decreasing renewal density

Research draft, 18 December 2026. Proof draft, independently checked by a second internal reader.

## 1. Statement

This is a scope extension of the [positive-hazard-range phase-type theorem](mukherjee-li-goldberg-phase-type-qed-exact-right-tail.md) and [all-abandonment hyperexponential theorem](mukherjee-li-goldberg-hyperexponential-all-abandonment-two-tails.md) in the [2018 Mukherjee–Li–Goldberg §7](https://people.orie.cornell.edu/dag369/ftp/Large_Dev_H2_Services_HW_Regime_Abandonments_ARXIV.pdf#page=52) package. Both stationary logarithmic Gaussian exponents retain their respective linear OU coefficients for every \(\alpha>0\) when the service law is phase type and its ordinary renewal density \(r\) is nonincreasing. This allows non-hyperexponential laws, even some with a nonmonotone hazard. The [Erlang obstruction](mukherjee-li-goldberg-erlang-no-hazard-counterexample.md) shows that the unrestricted phase-type right OU formula is false.

Use [Dai–He (2.26)](https://cde.nus.edu.sg/isem/wp-content/uploads/sites/12/2019/04/SSY13.pdf#page=13) with the conventions of the [left-tail companion](dai-he-phase-type-qed-exact-left-tail.md): \(R\) is the negative transpose of the transient service generator, \(p\) is the initial phase column, \(e\) is all ones, \(S(t)=e^\mathsf T e^{-Rt}p\), \(\mu=(\int_0^\infty S)^{-1}\), \(\gamma=\mu R^{-1}p\), \(D=\operatorname{diag}\gamma\), \(a=c_a^2\), and \(N=e^\mathsf TX\). Retain only phases reachable from \(p\); the others vanish in stationarity. The results hold for all \(\beta\in\mathbb R\), \(\alpha>0\), \(a\ge0\) in this diffusion:
\[
 \lim_{z\to\infty}z^{-2}\log\mathbb P(N_\infty>z)=-\frac1{2v_+},
 \quad v_+=\frac{\mu(a+1)}{2\alpha}
       +\frac{\mu}{\alpha}\int_0^\infty e^{-\alpha t}(r(t)-\mu)\,dt;
 \tag{1}
\]
\[
 \lim_{z\to\infty}z^{-2}\log\mathbb P(N_\infty<-z)=-\frac1{2v_-},
 \quad v_-=1+\mu(a-1)\int_0^\infty S(t)^2\,dt .
 \tag{2}
\]
The right variance has a rational Laplace expression from \(\widehat r(s)=1/(s\widehat S(s))-1\). The same exponents pass to the actual queue in the iterated stationary limit under the existing Dai–Dieker–Gao hypotheses as in §4 of the right-tail companion. No uniform joint limit is asserted.

## 2. Two linked signs from the ordinary renewal density

Set \(d=R^\mathsf T e\), \(P=I-pe^\mathsf T\), \(A_0=PR\), \(H=\ker e^\mathsf T\), \(A=A_0|_H\), \(g=A_0p\), and \(m=d^\mathsf Tp\). The reset chain with generator \(-A_0^\mathsf T\) replaces each completed job's phase by a fresh draw from \(p\), counting a completion even when its phase stays the same. The reset chain is irreducible on the retained phases: each phase can reach a positive exit, can then reset to any phase in the support of \(p\), and these reach all retained phases. Its stationary phase vector is \(\gamma\). Thus \(A\) is exponentially stable, and its renewal intensity starting from \(p\) is
\[
 r(t)=d^\mathsf T e^{-A_0 t}p,\qquad r(t)\longrightarrow\mu=d^\mathsf T\gamma .
\]
In particular \(r\) is the usual renewal density, and \(r'(t)=-d^\mathsf T e^{-At}g\). The equations for \(Y=PX\) and \(N=e^\mathsf TX\) are
\[
 dY=(-AY+gN^-)\,dt+dB_H,\qquad
 dN=(-\beta\mu-d^\mathsf TY+mN^--\alpha N^+)\,dt+dB_N .
 \tag{3}
\]
Consequently the scalar memory of past \(N^-\) in the \(N\) drift enters with a minus sign:
\[
 j(t)=d^\mathsf Te^{-At}g=-r'(t)\ge0,\qquad
 \int_0^\infty j(t)\,dt=m-\mu .
 \tag{4}
\]

The independent-shock decomposition special to hyperexponentials cannot just be reused here. Instead use the exact covariance of the **combined** driving noise. In original coordinates
\(\Sigma=RD+DR^\mathsf T+\mu(a-1)pp^\mathsf T\) by (2) of the left companion. Therefore
\[
 P\Sigma P^\mathsf T=A_0D+DA_0^\mathsf T,\qquad
 s_0=P\Sigma e=PDd,\qquad e^\mathsf T\Sigma e=\mu(a+1).
\]
The first identity follows from \(A_0De=A_0\gamma=0\), and the second from \(R\gamma=\mu p\). In the unforced stationary phase OU \(dY^0=-AY^0dt+dB_H\), the stationary covariance on \(H\) is \(\Gamma=D-\gamma\gamma^\mathsf T\), by its Lyapunov equation. Use a two-sided common Brownian driver for \(Y^0,B_N\), with their actual cross covariance \(s_0\); define the centered Gaussian forcing \(d\eta(t)=dB_N(t)-d^\mathsf T Y^0_tdt\). For disjoint times \(t>s\), its off-diagonal covariance density is
\[
 d^\mathsf T e^{-A_0(t-s)}(\Gamma d-s_0)
 = \mu d^\mathsf T e^{-A_0(t-s)}(p-\gamma)
 =\mu(r(t-s)-\mu)\ge0 .
 \tag{5}
\]
Indeed the \(Y^0\)-\(Y^0\) term gives \(\Gamma d\), the earlier \(B_N\) increment's contribution to the later \(Y^0\) gives \(-s_0\), and the later \(B_N\) increment is independent of the earlier phase. This can equivalently be calculated by Itô isometry and Fubini for two compactly supported deterministic integrands. The diagonal covariance measure is \(\mu(a+1)\delta_{t=s}\,ds\), solely from \(B_N\); the time-integrated OU terms have ordinary densities. Thus every term of the joint covariance measure is nonnegative despite the possible nonzero individual cross covariance. On the one-phase space \(H=0\), the same assertions have zero memory and just the diagonal term.

## 3. Right tail for every \(\alpha>0\)

In a stationary start of the true process at time 0, use the same joint future Brownian increments and an independent joint past for the comparison phase \(Y^0\). Variation of constants gives
\[
 -d^\mathsf T Y_t\le -d^\mathsf T Y^0_t+C e^{-ct}\|Y_0-Y^0_0\|,
\]
because the memory \(j*N^-\) is subtracted. On the last positive excursion ending at \(T\), use the integrating factor \(e^{\alpha t}\) in (3): if it starts at the last zero the initial total is zero, and if it extends back to time 0 the exponentially decaying initial term is \(e^{-\alpha T}N_0^+\). Variable interval integrals mean differences of the same continuous integral path; the last zero need not be a stopping time. The integrated phase residual is at most
\(C\|Y_0-Y^0_0\|\int_0^T e^{-\alpha(T-s)}e^{-cs}\,ds\), tending to zero almost surely. By stationarity of the increments of the combined forcing, the resulting bound in stationary distribution is
\[
 N_\infty^+\ \preceq_{\rm st}\ \sup_{\ell\ge0}G_\ell,\qquad
 G_\ell=\int_{-\ell}^0 e^{\alpha s}(d\eta(s)-\beta\mu\,ds).
\]
For clarity, compare bounded increasing Lipschitz test functions before \(T\to\infty\); the comparison on intervals of length at most \(T\) has the stationary past law written above and the initial residual vanishes. The supremum has finite expectation: the weighted time integral of \(|d^\mathsf T Y^0_s|+|\beta|\mu\) has finite expectation, and the reversed Brownian integrals form a Gaussian martingale in law with bounded total quadratic variation. No independence between the two parts is needed for this bound. By (5) and the nonnegative diagonal measure, the variances of \(G_\ell\) increase to \(v_+\) in (1) (integrate the off-diagonal kernel over ordered pairs and double). Borell–TIS therefore gives the right upper exponent.

The all-on Gaussian stationary process is the causal exponential filtering of \(d\eta-\beta\mu\,dt\). Its time covariance is positive at every finite lag: the nonnegative off-diagonal kernel contributes nonnegatively and the diagonal mass contributes the strictly positive scalar OU covariance. Its stable vector drift in (3) is triangular when \(N^-=0\). Therefore the standard matching all-on controlled path from §3 of the hyperexponential companion lies entirely on the true positively loaded side. Explicitly, with \(C_+\) the all-on stationary covariance in original coordinates and \(R_+=R-(R-\alpha I)pe^\mathsf T\), the path is \(C_+e^{R_+^\mathsf Ts}e/v_+\) for \(s\le0\); its total is the positive all-on time covariance divided by \(v_+\). Its action to end at total 1 is \(1/(2v_+)\). A slight upward scaling, a one-unit join from zero at a distant starting time, and the fixed-initial-ball Cameron–Martin argument of the companions give the lower exponent. The source \(\Sigma\) is positive definite: for the service contribution, a vector in its kernel must agree on each retained positive transition and vanish at every positive exit, hence vanish on every retained phase. This also justifies that there are no projected atoms for stationary interchange.

## 4. Left tail at high rates, then all rates

Set \(U=-N\) and \(f_\alpha(t)=e^{-\alpha t}\) for nonnegative \(t\). For \(\alpha\ge m\) the scalar feedback equation from (3) is
\[
 U=H_\alpha+\big[(\alpha-m)f_\alpha+f_\alpha*j\big]*U^+ ,
\]
where \(H_\alpha\) is the stationary exponential filter of \(-d\eta+\beta\mu\,dt\). It has nonnegative time covariance by (5); the feedback kernel is nonnegative of mass \(1-\mu/\alpha<1\). The [positive Volterra lemma](mukherjee-li-goldberg-phase-type-qed-exact-right-tail.md) applies with this correlated combined noise, since its Gaussian input has finite expected compact-interval suprema by the finite-dimensional OU representation. Its stationary solution lifts to (3) with \(Y=Y^0+(e^{-A\cdot}g)*U^+\), and its all-on linear comparator is precisely the everywhere-underloaded OU with variance \(v_-\). This is the lift in §4 of the hyperexponential companion and needs no independence between \(Y^0\) and \(B_N\).

There is a positive small-\(\alpha\) anchor from the left-tail companion: the service hazard has a positive infimum. In fact \(m=r(0)\ge\mu>0\), so for bounded \(t\le1\) the service density has a positive lower bound from holding in a starting phase with positive exit rate. Also \(d^\mathsf T e^{-R}\) has every entry positive, since from each retained phase there is a positive-rate path to an exit (with positive probability density of exiting at time 1). For \(t\ge1\) this gives \(-S'(t)\ge c S(t-1)\ge c S(t)\). Thus (2) holds at all sufficiently small positive \(\alpha\).

Between the anchors, from common deterministic initials and joint Brownian noises eliminate the \(Y\) equation. The \(U\) drift is a common external term plus \(-mU^++\alpha U^-+j*U^+\), with nonnegative \(j\). For \(\alpha_1\le\alpha_2\), the derivative of the positive difference \(D=(U_{\alpha_1}-U_{\alpha_2})^+\) is bounded by \(LD+j*D\) a.e., by monotonicity of the drift in \(\alpha\) at a fixed state and the 1-Lipschitz positive part; here the symbol \(D\) is local to this comparison. Integrate with Tonelli and use \(D(0)=0\) and Grönwall to get \(U_{\alpha_1}\le U_{\alpha_2}\) pathwise. Dieker–Gao exponential ergodicity transfers this to stationary laws. The matching small- and high-rate coefficients squeeze the intermediate rates.

## 5. A phase-type law outside even decreasing-hazard service

Take \(d_0=1/100\) and
\[
 S(t)=(1/2+d_0)e^{-t}-d_0 e^{-5t/2}+(1/2)e^{-3t}.
\]
This is a mixture with weights \(1/2-3d_0/2,\ 3d_0/2,\ 1/2\) of an exponential of rate 1, a sum of independent exponentials of rates 1 and \(5/2\), and an exponential of rate 3. The negative coefficient of the second-slowest term makes \((\log S)''\) eventually negative, because the leading nonzero term of \(SS''-(S')^2\) is the negative cross term between rates 1 and \(5/2\). Thus the hazard is eventually increasing, and this is not hyperexponential.

In the Laplace transform \(\widehat S(s)=L(s)/[(s+1)(s+5/2)(s+3)]\), the numerator is
\[
 L(s)=(s+2)(s+5/2)+(3d_0/2)(s+3).
\]
Its two simple roots \(-\lambda_1,-\lambda_2\) lie in \((-9/4,-2)\) and \((-5/2,-9/4)\), respectively, by signs at the three endpoints. The ordinary renewal transform \(1/(s\widehat S(s))-1\) thus gives \(r(t)=\mu+c_1 e^{-\lambda_1t}+c_2e^{-\lambda_2t}\) with \(c_1>0>c_2\): the numerator product is negative at both roots, while \((-\lambda_i)L'(-\lambda_i)\) is negative for \(i=1\) and positive for \(i=2\). Writing \(f=-S'\), the renewal equation gives \(r'(0)=f'(0)+f(0)^2=-1-3d_0/4+9d_0^2/4<0\). As \(\lambda_1<\lambda_2\), the faster term cannot change the derivative sign at later times. Both theorems apply.

[Brown 1980](https://doi.org/10.1214/aop/1176994773) already proves that decreasing hazard implies decreasing renewal density; [Yu 2011](https://arxiv.org/abs/1009.2463) disproves its converse for general non-PH examples. The classical equilibrium renewal covariance appears in the original [Mukherjee–Li–Goldberg §8.3, (26)](https://people.orie.cornell.edu/dag369/ftp/Large_Dev_H2_Services_HW_Regime_Abandonments_ARXIV.pdf#page=61) in integrated form for their \(H_2\) Gaussian input. We do not claim those renewal facts. The new ingredient is that the same renewal density controls both the signed phase memory and the correlated forcing of the source PH diffusion, giving the exact two-sided coefficients without any abandonment bound in this class. Searches for the general-PH two-sided coefficients and this decreasing-renewal hypothesis located no overlapping exact result.
