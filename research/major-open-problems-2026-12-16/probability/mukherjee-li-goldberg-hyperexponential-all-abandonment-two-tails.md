# Exact two-sided QED exponents for every hyperexponential law and every positive abandonment rate

Research draft, 18 December 2026. Proof draft, independently checked by a second internal reader.

## 1. Result and scope

[Mukherjee–Li–Goldberg, *Large deviations analysis for the \(M/H_2/n+M\) queue in the Halfin–Whitt regime*](https://people.orie.cornell.edu/dag369/ftp/Large_Dev_H2_Services_HW_Regime_Abandonments_ARXIV.pdf#page=52), §7 item 2, asks to extend their exact right-tail theorem beyond their small-abandonment hazard restriction. We remove that restriction completely for their original \(H_2\) service class, and in fact for every finite hyperexponential law, with arbitrary renewal arrival variance. We also remove the hazard restriction for the corresponding left-tail coefficient. The earlier [left](dai-he-phase-type-qed-exact-left-tail.md) and [right](mukherjee-li-goldberg-phase-type-qed-exact-right-tail.md) companions treat general phase-type service in the nonnegative-kernel range. No unrestricted-abandonment result for arbitrary phase-type service is asserted here.

Let \(p_i>0\), \(\sum_i p_i=1\) be the mixing probabilities and \(r_i>0\) the exponential rates. Let \(R=\operatorname{diag}(r_i)\), \(e=(1,\ldots,1)^\mathsf{T}\), \(S(t)=\sum_i p_i e^{-r_i t}\), and let \(\mu=(\sum_i p_i/r_i)^{-1}\) be the inverse service mean. Write \(a=c_a^2\ge0\) for the finite renewal interarrival squared coefficient of variation, \(\beta\in\mathbb R\) for staffing and \(\alpha>0\) for the abandonment slope. Use Dai–He's limiting QED diffusion (2.26):
\[
 dX=\big[-\beta\mu p-RX+(R-\alpha I)p(e^\mathsf{T}X)^+\big]\,dt+\sigma\,dW,\qquad
 \Sigma=\sigma\sigma^\mathsf{T}=2\mu\operatorname{diag}(p)+\mu(a-1)pp^\mathsf{T}.
\]
The covariance is (2) of the left companion specialized to hyperexponential service. Set \(N=e^\mathsf{T}X\) and let \(N_\infty^\alpha\) be its stationary law. On the hyperplane \(H=\{y:e^\mathsf{T}y=0\}\) use the weighted inner product \(\langle x,y\rangle=\sum_i x_i y_i/p_i\). With \(P_0=I-pe^\mathsf{T}\), put
\[
 M=P_0R|_{H},\qquad g=P_0Rp,\qquad m=e^\mathsf{T}Rp.
\]
The quantities involving \(H\) are zero when there is only one phase. For every \(\alpha>0\), the two exact coefficients are
\[
 \begin{split}
 \lim_{z\to\infty} z^{-2}\log\mathbb P(N_\infty^\alpha<-z)&=-\frac{1}{2v_-},
 &v_-&=1+\mu(a-1)\int_0^\infty S(t)^2\,dt,\\
 \lim_{z\to\infty} z^{-2}\log\mathbb P(N_\infty^\alpha>z)&=-\frac{1}{2v_+(\alpha)},
 &v_+(\alpha)&=\frac{\mu(a+1)}{2\alpha}
 +\frac{\mu}{\alpha}\left\langle g,M^{-1}(\alpha I+M)^{-1}g\right\rangle .
 \end{split}
 \tag{1}
\]
The right variance is that of the linear everywhere-overloaded OU. In particular the right coefficient in Mukherjee–Li–Goldberg's Theorem 1 remains valid for all \(\alpha>0\) in their mean-one \(M/H_2\) setting, by the explicit \(H_2\) calculation in the right companion; the small-\(\alpha\) theorem is theirs. The two-sided result passes to the stationary queue in the iterated order (queue size first, deviation second) under Dai–Dieker–Gao's existing interchange theorem and its hypotheses spelled out in §4 of the right companion. For positive \(z\) the right total-count and waiting-count exceedances agree. This does not prove the original prelimit coupling or a joint-limit theorem.

## 2. The positive memory in the phase coordinate

The projection \(P_0\) is orthogonal in the weighted metric; \(p\) has norm 1 and \(e^\mathsf{T}x=\langle p,x\rangle\). The diagonal \(R\) is self-adjoint and strictly positive, so \(M\) on \(H\) is self-adjoint and strictly positive as well. For \(y\in H\), \(e^\mathsf{T}Ry=\langle g,y\rangle\). In coordinates \(Y=P_0X,\ N=e^\mathsf{T}X\), write \(N^-=\max(-N,0)\), \(N^+=\max(N,0)\). The equations become
\[
 \begin{split}
 dY&=(-MY+gN^-)\,dt+dB_H,\\
 dN&=(-\beta\mu-\langle g,Y\rangle+mN^- -\alpha N^+)\,dt+dB_N .
 \end{split}
 \tag{2}
\]
Here \(B_N\) is a scalar Brownian motion of variance rate \(\mu(a+1)\), independent of the \(H\)-valued Brownian motion \(B_H\), whose covariance is \(2\mu I\) in the weighted metric. Indeed, conjugating the covariance by \(\operatorname{diag}(p)^{-1/2}\) gives the isotropic term \(2\mu I\) and rank-one term \(\mu(a-1)\) times the projection onto the unit vector with entries \(\sqrt{p_i}\). This is respectively the total and orthogonal phase decomposition after conjugacy.

In particular the memory kernel and scalar noise from the unforced stationary phase coordinate \(Y^0\) are
\[
 j(t)=\langle g,e^{-Mt}g\rangle\ge0,\quad t\ge0,\qquad
 Z^0_t=-\langle g,Y^0_t\rangle,\quad
 K_Z(t)=\operatorname{Cov}(Z^0_t,Z^0_0)
   =\mu\langle g,M^{-1}e^{-M|t|}g\rangle\ge0 .
 \tag{3}
\]
Here \(dY^0=-MY^0\,dt+dB_H\). Both signs follow in an orthonormal eigenbasis for \(M\), and \(Z^0\) is independent of \(B_N\). Finally
\[
 m-\int_0^\infty j(t)\,dt
   =m-\langle g,M^{-1}g\rangle=\mu.
 \tag{4}
\]
Indeed the block matrix of \(R\) in the orthogonal decomposition \(\mathbb Rp\oplus H\) has diagonal blocks \(m,M\) and off-diagonal blocks \(g^\ast,g\). The reciprocal Schur complement is the upper left entry of its inverse, namely \(\langle p,R^{-1}p\rangle=\sum_i p_i/r_i=1/\mu\).

## 3. Right tail: last-positive-excursion comparison and matching lower bound

Start \(X\) in stationarity at time 0 and use independent future Brownian noise. Drive \(Y^0\) by the same \(B_H\) after 0, using an independent past to start \(Y^0\) in stationarity and independent of the \(B_N\) noise. Variation of constants in (2) gives
\[
 -\langle g,Y(t)\rangle\le Z^0_t+
 \|g\|e^{-\lambda_{\min}(M)t}\|Y(0)-Y^0(0)\|
\]
because the memory correction to this scalar is \(-\int_0^t j(t-s)N_s^-\,ds\le0\). For \(H=\{0\}\), take the error term identically zero.

At time \(T\), if \(N(T)>0\), consider the interval back to its last zero in \([0,T]\), or start at 0 if there is no zero. On this interval \(N^-=0\) and \(N^+=N\), so solve (2) by the integrating factor \(e^{\alpha t}\). The integrated identity is an equality between continuous paths, usable at the last zero without requiring it to be a stopping time: the stochastic integral over a variable interval means the difference of two values of the fixed continuous integral process. This gives
\[
 N(T)^+\le \sup_{0\le t\le T}
   \left\{\int_{T-t}^T e^{-\alpha(T-s)}(-\beta\mu+Z^0_s)\,ds
         +\int_{T-t}^T e^{-\alpha(T-s)}\,dB_N(s)\right\} +\varepsilon_T ,
\]
where \(\varepsilon_T\) is bounded by \(e^{-\alpha T}N(0)^+\) plus \(\|g\|\|Y(0)-Y^0(0)\|\int_0^T e^{-\alpha(T-s)}e^{-\lambda_{\min}(M)s}\,ds\), tending to zero almost surely. If \(N(T)\le0\) the inequality holds from the \(t=0\) value. By stationarity of \(Z^0\) and the independent stationary increments of \(B_N\), the supremum without this error has the same law as \(\sup_{0\le t\le T}G_t\) where, using independent two-sided noise,
\[
 G_t=\int_{-t}^0 e^{\alpha s}(-\beta\mu+Z^0_s)\,ds+
                    \int_{-t}^0e^{\alpha s}\,dB_N(s).
\]
Thus \(N_\infty^{\alpha,+}\) is dominated by \(\sup_{t\ge0}G_t\) in the stochastic order (first test bounded increasing Lipschitz functions, use the vanishing error, then let \(T\to\infty\)). The expected supremum is finite: the absolute time integral against \(|\beta|\mu+|Z^0|\) on \((-\infty,0]\) is integrable, and the backward Brownian integrals as a process indexed by \(t\) have the law of a Gaussian martingale of bounded total quadratic variation, hence finite expected supremum by Doob. The variances of \(G_t\) are increasing in \(t\) by nonnegativity of \(K_Z\) and independence of the scalar Brownian noise. Their limit, from (3), is
\[
 \frac{\mu(a+1)}{2\alpha}+
   2\int_0^\infty\int_0^\infty e^{-\alpha(2u+s)}K_Z(s)\,ds\,du
 =v_+(\alpha).
\]
The means are bounded by \(|\beta|\mu/\alpha\). Borell–TIS (applied on rational times by continuity) now gives the upper exponent in (1).

For the matching lower bound, the Gaussian \(G_\infty\) above is the total coordinate of the stationary everywhere-overloaded OU, whose drift matrix \(R_+=R-(R-\alpha I)p e^\mathsf{T}\) is stable in the triangular coordinates of (2). Let \(C_+\) be its stationary vector covariance. The total time covariance is strictly positive for every finite lag: the direct scalar Brownian OU part has covariance \(\mu(a+1)e^{-\alpha|t|}/(2\alpha)>0\), while the independent filtered \(Z^0\) part has nonnegative covariance by (3) and the positive exponential kernel. Therefore the optimal Gaussian control path
\[
 x_\star(s)=C_+e^{R_+^\mathsf{T}s}e/v_+,\quad
 u_\star(s)=\sigma^\mathsf{T}e^{R_+^\mathsf{T}s}e/v_+,\qquad s\le0,
\]
satisfies \(e^\mathsf{T}x_\star(s)>0\), ends at total 1, and has energy \(\frac12\int|u_\star|^2=1/(2v_+)\). It solves \(\dot x_\star=-R_+x_\star+\sigma u_\star\) by the Lyapunov equation. The control therefore follows precisely the correct side of the homogeneous nonlinear drift. As in §4 of the left companion, first scale by \(1+\eta\), join from 0 to the truncated initial state by a one-unit straight segment of vanishing energy as its starting time tends to \(-\infty\), and use Cameron–Martin translation from a fixed positive-mass stationary initial ball. The noise matrix is invertible since the two covariance eigenvalues in weighted coordinates above are positive. This gives the lower cost \((1+\eta)^2/(2v_+)+o(1)\); send truncation to infinity and then \(\eta\downarrow0\). No assumption on the sign of the original service-hazard kernel is used.

## 4. Left tail: positive feedback at high abandonment and monotonicity at intermediate rates

Put \(U=-N\). For \(\alpha\ge m\) define the stationary Gaussian process \(H_\alpha\) by
\[
 dH_\alpha=-\alpha H_\alpha\,dt+(\beta\mu - Z^0_t)\,dt-dB_N .
\]
Its covariance is nonnegative, as for \(G_\infty\) above. Write \(f_\alpha(t)=e^{-\alpha t}\) for \(t\ge0\) and define
\[
 w_\alpha=(\alpha-m)f_\alpha+f_\alpha*j .
\]
This kernel is nonnegative, of mass \(1-\mu/\alpha<1\) by (4). Apply the positive Volterra lemma (right companion, §2) to
\[
 U=H_\alpha+w_\alpha*U^+ .
\]
Lift this stationary solution using \(Y=Y^0+(e^{-M\cdot}g)*U^+\), \(N=-U\), \(X=Y+pN\). The convolutions are absolutely integrable locally uniformly, by the same local supremum expectation estimates as in that lemma and the exponential kernels. The scalar feedback equation can be written \(U=H_\alpha+f_\alpha*[(\alpha-m)U^++j*U^+]\). Its mild equation, together with the lifted \(Y\), is (2), since \(-\alpha U+(\alpha-m)U^+=-mU^++\alpha U^-\). Uniqueness of the stationary diffusion law identifies the lift with the source. The all-on solution in the lemma replaces \(U^+\) by \(U\) in both equations, hence is exactly the everywhere-underloaded linear OU projected onto \(-N\). Its variance is \(v_-\) by §2 of the left companion. This proves the left assertion when \(\alpha\ge m\).

For \(0<\alpha\le \min_i r_i\) the hazard bound holds and the left companion proves the same coefficient. To bridge the interval, couple any \(\alpha_1\le\alpha_2\) from a common deterministic initial state with common Brownian noise. Eliminating \(Y\) on \([0,t]\) in (2) gives for \(U\) common additive noise and external forcing independent of \(\alpha\) (the freely decaying \(Y(0)\) plus its linear Brownian integral), with the remaining drift
\[
 -m U^+ +\alpha U^-+\int_0^t j(t-s)U(s)^+\,ds .
\]
The positive part \(D(t)=(U^{\alpha_1}(t)-U^{\alpha_2}(t))^+\) is absolutely continuous. Since the scalar instantaneous drift is nondecreasing in \(\alpha\) at each fixed \(U\), and since \(x^+-y^+\le(x-y)^+\), for almost every \(t\)
\[
 D'(t)\le L D(t)+\int_0^t j(t-s)D(s)\,ds,
\]
where \(L\) is a Lipschitz constant for the higher-rate instantaneous drift. This follows on the positive-difference set by subtraction, and off that set the derivative of \(D\) is zero almost everywhere. \(D(0)=0\), and integration and Tonelli give \(D(t)\le(L+\|j\|_1)\int_0^t D(s)\,ds\). Thus \(U^{\alpha_1}\le U^{\alpha_2}\) pathwise. By Dieker–Gao's positive-abandonment exponential ergodicity (Theorem 3, with the hypotheses checked in the left companion), both marginal laws converge to their stationary laws from this common initial state, and the stochastic order passes to the limit. Consequently the equal lower-tail coefficients at \(\min_i r_i\) and \(m\) squeeze every intermediate rate. This proves (1) on the entire range.

**Closest prior.** Besides the exact \(M/H_2\) small-abandonment theorem and the explicit open §7 item 2, [Gamarnik–Stolyar](https://arxiv.org/pdf/1105.0635#page=9), Lemma 7, already give a prelimit monotonic comparison for multiclass Markov models, allowing a modified preemptive service policy in the comparison system. This does not compare the two fixed FCFS limiting diffusions with a shared Brownian driver, or imply the sharp exponents above. Searches for the exact high-abandonment extension in §7 and for all-hyperexponential rate formulas found no overlapping primary result. No conclusion for non-hyperexponential laws outside the hazard scope follows from this proof.
