# Sharp parity constants for the return-time hazard

Same Gurel-Gurevich–Nachmias project as the half-line return-tail comparison. Their [2013 Theorem 1.2 and §4](https://arxiv.org/pdf/1009.1438#page=8) prove the order \(\log t/t\) for each fixed root degree and exhibit sharpness up to constants, even in bounded degree; our contribution is the exact parity gap and sharp leading constants. The expansion-trap principle is already theirs. No exact leading constants in this model were located in targeted literature searches. We do not claim a single graph simultaneously attains these constants as \(t\to\infty\).

For every fixed integer \(d\ge1\), let \(H_d(t)\) be the supremum of \(\Pr_o(\tau=t\mid\tau\ge t)\) for discrete-time first return \(\tau\) over infinite connected locally finite simple graphs with a root of degree \(d\) and \(\Pr_o(\tau\ge t)>0\). Then
\[
 \lim_{t\to\infty,\ t\ {\rm even}}\frac{t}{\log t}H_d(t)=1,\qquad
 \lim_{t\to\infty,\ t\ {\rm odd}}\frac{t}{\log t}H_d(t)=\frac12.
\tag{1}
\]
The lower bounds already hold over recurrent graphs of maximum degree at most \(\max(4,d)\).

## 1. Upper bounds

Write \(a_t=\Pr_o(\tau=t)\) and \(S_t=\Pr_o(\tau\ge t)\), including escape in the latter. Gurel-Gurevich–Nachmias Lemma 2.2 gives \(a_t=\int_{[-1,1]}\lambda^{t-2}\,d\mu(\lambda)\) for \(t\ge2\) by using the self-adjoint transition operator killed at \(o\). In particular \(\nu(d\lambda)=\mu(d\lambda)/(1-\lambda^2)\) has mass at most 1 by summing the even atoms, so \(\mu\) has no endpoint atoms. Their Theorem 1.1 gives \(S_t\ge c/(d\sqrt t)\); the exact companion strengthens it but is not needed here.

For even \(t\ge4\), set \(m=(t-2)/2\), \(u=\lambda^{2m}\) and \(b=\int u\,d\nu\le S_t\). The inequality \(1-u^{1/m}\le -(\log u)/m\), after multiplication by \(u\) and continuous extension at zero, and concavity of \(-u\log u\), with missing mass placed at \(u=0\), give \(a_t\le b\log(1/b)/m\). If \(S_t\le e^{-1}\) use that \(b\log(1/b)\) is increasing there; otherwise use \(b\log(1/b)\le 1/e\). Thus
\[
 a_t/S_t\le m^{-1}\max(1,\log(1/S_t))\le (1+o(1))\log t/t
\]
uniformly at fixed \(d\).

For odd \(t\ge5\), put \(b_+=\int_{(0,1)}\lambda^{t-2}\,d\mu/(1-\lambda)\). The negative-spectrum term in the sum of all finite atoms from \(t\) onwards has magnitude \(\int_{(-1,0)}|\lambda|^{t-2}\,d\mu/(1+|\lambda|)\le a_{t-1}\), hence \(b_+\le S_t+a_{t-1}\). The interchange is valid by absolute domination by \(2\,d\nu\). The even bound gives \(a_{t-1}/S_t=O(\log t/t)\). The positive measure \(\mu|_{(0,1)}/(1-\lambda)\) has mass at most 2, so the same concavity, now with \(u=\lambda^{t-2}\), gives
\[
 a_t\le \frac{b_+\log(2/b_+)}{t-2}.
\]
If \(S_t\le 1/2\), then \(b_+\le S_t(1+O(\log t/t))\) lies in the increasing range of \(b\log(2/b)\) for all sufficiently large \(t\), and the ratio is at most \((1+o(1))\log(2/S_t)/(t-2)\). Otherwise the ratio is \(O(1/t)\). The lower tail estimate gives the second upper constant in (1).

## 2. Calibrating a bounded-degree trap

For the odd lower bound take simple cubic graphs \(B_N\) (\(N\) even) with a fixed absolute gap off the constant and with the rooted balls about a selected \(g_N\) converging to the cubic tree. Such graphs at all sufficiently large even orders follow from [Friedman's theorem, precise simple model as Theorem 1 in Bordenave](https://arxiv.org/pdf/1502.04482#page=2) and the elementary fixed-radius tree property of the random regular configuration model (finitely many revealed pairings, each with \(O(1/N)\) probability of hitting an already exposed half-edge; simplicity has probability bounded away from zero). For even times take their bipartite double covers, now \(N\) a multiple of four; these have the same local limit, and uniform absolute gap off their two extremal modes.

Attach a vertex \(v\) to \(g_N\), and two leaves \(o,w\) to \(v\). In this finite reference graph call \(\tau^{(0)}\) the first return to \(o\), and \(Q_0\) the walk killed at \(o\). The graph \(G_N\) for the actual lower bound is obtained by replacing leaf \(w\) by a ray \(v,w_1,w_2,\dots\). It is simple, recurrent, rooted at the leaf \(o\) and of maximum degree 4. We also use \(Q_L\) on this graph killed at \(o\) or \(w_L\), restricted to the finite remaining network, with \(L=\lfloor N^{1/4}\rfloor\). Degrees at live vertices are always their full degrees.

Let \(\lambda_i=1-\gamma_i\) be the positive Perron root of \(Q_i\), \(i=0,L\). The full reference walk has a uniform positive gap: compare its squared deviations from the cubic-core average to the core edge energy and the finitely many graft edges. In the nonbipartite case there is also a uniform gap from \(-1\), since the sign-sum energy \(\sum_{\{a,b\}}(f(a)+f(b))^2\) controls the squared norm on the core, and then on the three extra vertices by tracing their short paths to the core. In the bipartite case its spectrum is symmetric. Interlacing with the killed operator therefore gives a uniform absolute gap off \(\lambda_0\) (off \(\pm\lambda_0\) in the bipartite case). The constant Dirichlet trial off the root gives \(\gamma_0=O(1/N)\).

For calibration, let \(\sigma_N\) be the diagonal spectral probability measure at \(o\) of the full reference walk, and \(\pi_o=1/(3N+6)\) its mass at 1. The cofactor formula says that the diagonal resolvent at \(\lambda_0\) is zero, since its numerator is the characteristic polynomial of \(Q_0\), and \(\lambda_0\) lies in the full-walk gap. Thus
\[
 \gamma_0=\frac{\pi_o}{\int(\lambda_0-s)^{-1}\,d(\sigma_N-\pi_o\delta_1)(s)}.
\tag{2}
\]
All measures in the denominator have support in a fixed \([-1,1-c]\). Local rooted convergence gives weak convergence of these diagonal measures by convergence of each return-probability moment. The denominator tends to the infinite local-limit diagonal Green function \(g_*=8/3\), using \(\lambda_0\to1\); the measure integral at 1 equals the Green function by Abel convergence. Indeed in the local cubic tree a first step from the gateway into one of its three tree neighbors returns to the gateway with probability \(1/2\), so starting at the gateway the probability of escape before hitting \(v\) is \(3/5\). From \(v\), a trial goes to \(o,w,\) or the gateway with probabilities \(1/3\); \(w\) returns immediately and a gateway trial escapes with probability \(3/5\). Thus the local-limit chance of never returning to \(o\) is \(3/8\), giving the Green function. In particular \(\gamma_0\sim 1/(8N)\).

## 3. Long-ray contribution, local atom and tailoring to time

The short-ray reference and the actual walk can share all excursions from \(v\) except replacing each ray excursion by an excursion of duration two in the dummy leaf. The number of ray excursions before the return to the root has mean one, independent of their iid durations, whose tails are \(O(s^{-1/2})\) by the half-line law. Consequently
\[
 \Pr(\tau\ge t)\le \Pr(\tau^{(0)}\ge t-h)+O(h^{-1/2})\qquad (h\ge 1).
\tag{3}
\]
Indeed the probability that the extra time exceeds \(h\) is bounded by the expected sum of the durations truncated at \(h\), divided by \(h\). This estimate does not depend on the durations of the core excursions.

For an atom lower bound, restrict to walks that have not hit \(w_L\). Normalize the Perron eigenfunctions \(f_0,f_L\ge0\) to \(\sum_{\rm live}d(z) f_i(z)^2=3N\). The Dirichlet energy of \(f_i\) is \(3N\gamma_i\), with energy the unnormalized sum of squared edge differences and killed values zero. The test which is one on the core and hub, with a linear decline along the truncated ray, yields \(\gamma_L=O(1/N)\); both energies are therefore bounded. The root edge gives \(f_i(v)=O(1)\). On the truncated ray the recurrence is solved by
\[
 f_L(w_j)=f_L(v)\frac{\sin((L-j)\theta)}{\sin(L\theta)},\qquad \cos\theta=\lambda_L .
\]
Here \(L\theta=o(1)\); the path values are bounded and \(f_L(w_{L-1})/f_L(v)=O(1/L)\). Extending \(f_0\) by a linear ramp along the truncated ray adds \(O(1/L)\) energy and loses at most \(O(1)\) squared norm (the removed dummy leaf has value \(f_0(v)/\lambda_0\)). Conversely replace the clipped ray of \(f_L\) by the dummy leaf at value \(f_L(v)\), reducing energy and losing at most \(O(L)\) squared norm. The two Rayleigh comparisons show
\[
 \gamma_L/\gamma_0=1+O(1/L+L/N).
\tag{4}
\]
The core Poincaré inequality and bounded energies make the sum of squared deviations from each core average \(O(1)\). The graph has \(N\) cubic-core sites, an extra incidence at \(g_N\) (of bounded value by its hub edge), and \(O(L)\) bounded path and hub values. Positivity and the normalization then give \(\sum d f_i/(3N)\to1\) for each \(i\). Summing the eigen-equation over live vertices gives \(\gamma_0\sum d f_0=f_0(v)\) and \(\gamma_L\sum d f_L=f_L(v)+f_L(w_{L-1})\). By (2) and (4), \(f_0(v),f_L(v)\to 3/8\).

In the return-atom spectral representation the weight at \(\lambda_i\) is \(b_i=f_i(v)^2/(3N)\), as the boundary vector is \(1/d(v)\) at \(v\), zero elsewhere. In the bipartite construction the weight at \(-\lambda_i\) is the same. In the nonbipartite construction all negative eigenvalues of \(Q_L\) have absolute value at most \(1-c/L^2\): the core absolute gap controls \(\sum_{B_N} f^2\) by the sign-sum energy, the killed root edge controls \(f(v)^2\), and the path bound follows by telescoping the alternating values \((-1)^j f(w_j)\), giving an \(O(L^2)\) bound for its squared norm in terms of that energy. At \(t\asymp N\log N\) these negative terms are exponentially negligible. Other positive terms only help the lower bound. Equations (2)–(4) with the reference gap give, uniformly in this range and \(h=o(N)\),
\[
 \Pr(\tau=t)\ \ge\ (c_{\rm par}-o(1)) b_0\lambda_0^{t-2},\qquad
 \Pr(\tau^{(0)}\ge t-h)=(1+o(1))\frac{b_0}{\gamma_0}\lambda_0^{t-2},
\tag{5}
\]
where \(c_{\rm par}=2\) for the even bipartite construction and \(1\) for the odd nonbipartite one. In the bipartite tail the geometric denominator is \(1-\lambda_0^2\), with numerator multiplier \(2\) and a possible shift by one to reach the next even integer; the same equivalent follows. The factor \(\lambda_L^{t-2}/\lambda_0^{t-2}\to1\) by (4).

Fix \(0<\epsilon<1\). Given each large time of the designated parity, choose the order \(N\sim t/[4(1-\epsilon)\log t]\) in the appropriate even or multiple-of-four sequence. Then \(t\gamma_0\sim(1-\epsilon)\log N/2\). Choose \(h=\lfloor N^{1-\epsilon/2}\rfloor\); the error in (3) is \(o(\lambda_0^{t-2})\). By (3) and (5), the scaled hazard has liminf at least \(c_{\rm par}(1-\epsilon)/2\). Let \(\epsilon\downarrow0\). For any prescribed \(d>1\), add \(d-1\) leaves to \(o\). Each first step to an added leaf forces return at time two, and otherwise the previous return law applies, so both numerator and denominator at \(t\ge3\) are multiplied by \(1/d\). This proves the matching lower bounds at fixed root degree and completes (1).
