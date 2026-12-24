# Erlang service defeats the all-on Gaussian right-tail formula without a hazard bound

Research draft, 18 December 2026. Proof draft, independently checked by a second internal reader.

## 1. Model and exact scope

[Mukherjee–Li–Goldberg, *Large deviations analysis for the \(M/H_2/n+M\) queue in the Halfin–Whitt regime*](https://people.orie.cornell.edu/dag369/ftp/Large_Dev_H2_Services_HW_Regime_Abandonments_ARXIV.pdf#page=52), §7, separately ask about phase-type services under a hazard bound and about removing the hazard assumption. The companions give the all-on Gaussian coefficient under the hazard bound for arbitrary phase type, and without that bound for hyperexponential service. The same formula is **false** for general phase-type service without the bound.

Take Poisson arrivals, mean-one Erlang service (two consecutive exponential stages of rate 2), abandonment rate \(\alpha=4\), and any staffing parameter \(\beta\). Let \(N_\infty\) be the stationary total coordinate of the phase-type QED diffusion. The Gaussian variance obtained by extrapolating the overloaded linear drift to the whole space is \(V_+=7/32\). We prove the strict inequality
\[
 \liminf_{x\to\infty}x^{-2}\log\mathbb P(N_\infty>x)>-\frac1{2V_+}=-\frac{16}{7}.
 \tag{1}
\]
Thus the overloaded Ornstein–Uhlenbeck formula is not a general answer outside the hazard range. This is a strict larger-probability result, not an identification of the new optimal coefficient.

## 2. An all-on optimal control with an early negative excursion

In [Dai–He (2.26)](https://cde.nus.edu.sg/isem/wp-content/uploads/sites/12/2019/04/SSY13.pdf#page=13), use coordinates \(N=X_1+X_2\) and \(B=X_2\). The transient service matrix is \(R=\begin{pmatrix}2&0\\-2&2\end{pmatrix}\), initial phase vector \(p=(1,0)^\mathsf T\), and stationary service phase proportions are \((1/2,1/2)\). In \((N,B)\) the arrival, phase-switch and completion jumps at fluid rate 1 each have vectors \((1,0),(0,1),(-1,-1)\). Thus the diffusion covariance and drift are
\[
 \Sigma=\begin{pmatrix}2&1\\1&2\end{pmatrix},\quad
 b(N,B)=(-\beta,0)^\mathsf T-M(N,B)^\mathsf T+q\,N^-,
 \qquad M=\begin{pmatrix}4&2\\0&4\end{pmatrix},\quad q=(-4,-2)^\mathsf T,
 \tag{2}
\]
where \(r^-=\max(-r,0)\). Indeed the two drift coordinates before rewriting are \(-\beta-2B-4N^+\) and \(-4B+2N-2N^+\). Dropping the \(N^-\) term gives the all-on drift, with stationary covariance \(C=\begin{pmatrix}7/32&1/16\\1/16&1/4\end{pmatrix}\) by \(MC+CM^\mathsf T=\Sigma\). Write \(V=C_{11}=V_+\), \(e_1=(1,0)^\mathsf T\), and \(\sigma=\Sigma^{1/2}\).

For times \(s\le0\) the unit-target, minimum-action all-on control and its centered trajectory are
\[
 u(s)=V^{-1}\sigma^\mathsf T e^{M^\mathsf Ts}e_1,\qquad
 y(s)=V^{-1}C e^{M^\mathsf Ts}e_1 .
\]
The covariance identity gives \(\dot y=-My+\sigma u\); its action is \(\frac12\int_{-\infty}^0|u|^2=1/(2V)\). In particular its total trajectory is
\[
 g(s)=y_1(s)=e^{4s}(1+4s/7).
 \tag{3}
\]
It is negative before \(s=-7/4\). This is precisely where the all-on optimizer is not compatible with the overloaded side.

## 3. The same control reaches strictly higher after the true switching

In the homogeneous controlled version of (2), without the constant drift, the same control gives the scalar lag equation
\[
 N(s)=g(s)+\int_0^\infty v(t)N(s-t)^-\,dt,
 \qquad v(t)=e_1^\mathsf T e^{-Mt}q=4(t-1)e^{-4t}.
 \tag{4}
\]
The equation has a unique solution in the space of continuous functions on \((-\infty,0]\) vanishing at \(-\infty\). Indeed convolution by \(v\) preserves this space by dominated convergence, and the positive/negative-part map is 1-Lipschitz there; \(\int|v|=3/4+e^{-4}/2<1\). The vector \(X(s)=y(s)+\int_0^\infty e^{-Mt}q\,N(s-t)^-\,dt\) has first coordinate \(N(s)\), is continuously differentiable by splitting the absolutely convergent convolution over any finite time interval, and solves the controlled equation with homogeneous drift. It vanishes at \(-\infty\).

The negative part of \(g\) has maximum \(e^{-8}/7\), attained at \(s=-2\). Since \(\int v_-=3/4+e^{-4}/4\), (4) gives
\[
 \|N^-\|_\infty\ \le\ \frac{4e^{-8}}{7(1-e^{-4})}.
 \tag{5}
\]
On \([-1,0]\) we have \(g\ge 3e^{-4}/7>\|N^-\|_\infty\), so (4) gives \(N>0\) there. Moreover \(N^-\) is not identically zero, because otherwise \(N=g\), contradicting (3). Since \(v(t)>0\) for \(t>1\), continuity gives
\[
 N(0)=1+\int_1^\infty v(t)N(-t)^-\,dt>1 .
 \tag{6}
\]
For an optional explicit margin, on \(2\le t\le9/4\) one has \(g(-t)\le-e^{-9}/7\), while the positive correction in (4) is at most \(\|N^-\|_\infty\int v_+=e^{-12}/[7(1-e^{-4})]<e^{-9}/14\). Hence \(N(-t)^->e^{-9}/14\) there and \(v(t)\ge4e^{-9}\), so the gain in (6) exceeds \(e^{-18}/14\).

Take a fixed \(1/N(0)<\theta<1\). The homogeneous path \(\theta X\) reaches beyond 1 with action \(\theta^2/(2V)<1/(2V)\). Join 0 to \(\theta X(-T)\) in one time unit by a line and then follow \(\theta X\) from \(-T\) to 0. The joining action is \(O(\|X(-T)\|^2)=o(1)\): the drift is globally Lipschitz and homogeneous, and \(\sigma\) is invertible. The remaining action is at most \(\theta^2/(2V)\). For sufficiently large fixed \(T\) the total action \(I\) is therefore still strictly below \(1/(2V)\).

## 4. Stationary lower bound and prior boundary

Start in stationarity and restrict the starting value to a fixed ball of positive stationary probability, independently of the future Brownian increments. In the equation for \(X/x\), the initial displacement and the constant drift \((-\beta,0)/x\) tend uniformly to zero on this event. For the fixed horizon \(T+1\), Grönwall's inequality for the additive driving-path integral equation shows that a sufficiently small uniform neighborhood of the control integral for \(W/x\) implies terminal \(N>x\). The Cameron–Martin lower bound for this neighborhood has logarithmic cost at most \(Ix^2+o(x^2)\): after translation by the deterministic integral times \(x\), restrict the Brownian supremum and its stochastic integral against the fixed control to a common fixed bound on an event of positive probability. Stationarity gives \(\liminf x^{-2}\log\mathbb P(N_\infty>x)\ge-I> -1/(2V)\).

[Dai–Dieker–Gao, Theorem 1 and Corollary 1](https://arxiv.org/pdf/1306.5346#page=8), apply to the corresponding \(M/E_2/n+M\) systems, giving the same strict inequality for the iterated limit (queue size first, then threshold), not a uniform joint limit. Their stationary diffusion has no projected atoms, since the additive covariance in (2) is positive definite and localization with bounded-drift Girsanov makes every positive-time transition law absolutely continuous. The 2018 Mukherjee–Li–Goldberg result is for hyperexponential services under its hazard restriction, and this counterexample does not concern that theorem. A targeted search for the Erlang-2/phase-type stationary right large-deviation coefficient and for failure of the all-on formula found no earlier instance of (1). The novelty here is the explicit sign-switching control, not the stochastic stationary interchange or the general Cameron–Martin lower bound.
