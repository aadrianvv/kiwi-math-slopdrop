# Exact Brownian prepend cost for arbitrary, including singular, target laws

Same-package companion to the [Brownian optimal prepending manuscript](PROOF.md) for [Burdzy–Scheutzow 2014, Problem 7.5](https://arxiv.org/pdf/1302.6958#page=26). Research proof, 19 December 2026. The literal question assumes equivalence to Wiener; here the real-time finite-mean criterion extends to arbitrary target laws and even yields an explicit sharp singular example. It uses the checked absolutely continuous criterion and its classical stopping/occupation antecedents, not a new general embedding theorem.

Let \(\nu\) be Wiener measure on \(E=C_0([0,\infty),\mathbb R^d)\), \(\theta_t w=w(t+\cdot)-w(t)\), and let \(P_t\) be its L¹ measure transfer operator. For any target probability \(\mu\) on E, define the signed measure
\[
  \mathcal G_t=\int_0^t[(\theta_s)_*\mu-\nu]\,ds.
\]
There exists a standard Brownian W and a nonnegative random time \(\tau\) with \(\theta_\tau W\sim\mu\) and finite mean **if and only if** (i) every \(\mathcal G_t\ll\nu\), (ii) their densities \(g_t\) converge in \(L^1(\nu)\) to G as \(t\to\infty\), and (iii) \(\operatorname{ess\,sup}G<\infty\). The minimum mean is attained and is exactly \(\operatorname{ess\,sup}G\). No adaptedness is assumed or asserted; this criterion is for finite mean, not just almost sure finiteness of the prepended piece.

**Necessity.** The nonnegative occupation density \(q\,d\nu=\mathbb E[\int_0^\tau\delta_{\theta_sW}\,ds]\) exists by stationarity at deterministic times and has integral \(\mathbb E\tau\). For any bounded test function, subtract the integrals over [0,\(\tau\)] and [t,\(\tau+t\)] to get \( (P_tq-q)\nu=\mathcal G_t\); at the upper endpoint use only the law of \(\theta_\tau W\), not strong Markov. As \(P_t q\to\int q\) in L¹, necessarily \(G=\mathbb E\tau-q\) and the essential sup gives the lower bound.

**Sufficiency.** The cocycle identity is \(g_{a+b}=g_a+P_a g_b\) in L¹; send b to infinity to get \(g_a=G-P_a G\). In particular s↦\(g_s\) is strongly continuous in L¹. For \(\epsilon>0\) smooth the target only by a small shift:
\[
 \mu_\epsilon=\epsilon^{-1}\int_0^\epsilon(\theta_s)_*\mu\,ds
                 = (1+g_\epsilon/\epsilon)\nu .
\]
Its finite-horizon transfer potential is \(\epsilon^{-1}\int_0^\epsilon(g_{T+s}-g_s)\,ds\), by Fubini on the original signed measures. The L¹ limit is \(\epsilon^{-1}\int_0^\epsilon P_s G\,ds\), with essential sup at most \(\operatorname{ess\,sup}G\) by positivity and preservation of constants. The absolutely continuous theorem therefore realizes each \(\mu_\epsilon\) with mean at most this bound. The corresponding joint laws of W and the delay are tight in the compact-open path space times \([0,\infty)\). As \(\epsilon\downarrow0\), \(\mu_\epsilon\Rightarrow\mu\) by continuity of the re-rooting map at zero. A weak joint limit gives exactly \(\mu\) by joint continuity of that map and preserves the upper mean bound by lower semicontinuity. Necessity proves equality and attainment.

**A singular target with exact positive minimum.** In dimension one, let M be the unique minimum time of standard Brownian W on [0,1], and define \(\mu=\mathcal L(\theta_M W)\). The minimum time is strictly inside the interval almost surely (by immediate sign changes at either deterministic endpoint), so the output path is nonnegative for a nonzero initial interval; under Wiener measure this is a null property. Thus \(\mu\) is singular. Selecting M gives mean 1/2 by Brownian time reversal. Moreover this is optimal. To see it, compute the occupation density of that particular selection by conditioning on the re-rooted future at deterministic s. The draw-up from the past minimum, \(W_s-\min_{u\le s}W_u\), is independent of the shifted future and has law \(|N(0,s)|\), by ordinary Brownian reversal over [0,s] and reflection. The event M>s is that the remaining path up to duration 1−s falls farther than this draw-up. Hence the occupation density of M is
\[
 q_M(w)=\int_0^1 \mathbb P\!\left(|N(0,s)|<-\min_{0\le u\le1-s}w(u)\right)\,ds.
\]
On the positive-Wiener-probability event \(\min_{[0,1]}w>-\delta\), this is at most \(\int_0^1\min(1,C\delta/\sqrt s)\,ds\le C'\delta\) for \(0<\delta<1\). Its essential infimum is zero. The potential of this target is consequently \(G=1/2-q_M\), of essential supremum exactly 1/2, by the necessity identity. No alternative finite-mean realization, even randomized and anticipating, improves it. Rescaling gives optimum \(H/2\) for the corresponding minimum-time target on any fixed interval of length H.