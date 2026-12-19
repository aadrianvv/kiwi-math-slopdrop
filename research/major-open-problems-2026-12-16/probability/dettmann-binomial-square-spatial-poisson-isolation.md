# Spatial Poisson approximation for binomial-square isolates

Use the product Bernoulli measure \(\mu\) and a connection profile from the [infinite-range isolation theorem](dettmann-binomial-square-infinite-range-poisson-isolation.md), which includes the finite-range case. As there, \(r_n\downarrow0\) and the isolate means stay bounded. Let \(\Xi_n\) be the entire finite counting measure of isolate locations. Write \(J(x)=\int h(|x-y|/r_n)\,\mu(dy)\) and let \(\nu_n=\mathbb E\Xi_n\), explicitly
\[
 d\nu_n(x)=
 \begin{cases}
 n e^{-nJ(x)}\,d\mu(x) &\text{for mean-\(n\) Poisson input},\\
 n (1-J(x))^{n-1}\,d\mu(x) &\text{for exactly \(n\) points}.
 \end{cases}
\]
Then \(d_{\mathrm{TV}}(\mathcal L(\Xi_n),\operatorname{PPP}(\nu_n))\to0\), on the space of finite configurations with its counting-measure sigma field. This answers the spatial approximation question in [Dettmann (2018), §4.3, p. 692](https://link.springer.com/content/pdf/10.1007/s10955-018-2059-0.pdf#page=14) for the binomial square and the stated profiles. It is an approximation to an \(n\)-dependent intensity, not a claim that \(\nu_n\) has a specific spatial limit.

Here is the point-process form of the same proof. For a finite point process \(\Xi\) of intensity \(\nu\), and a coupling with its reduced Palm process \(\Xi^x\) for \(\nu\)-almost every \(x\), the [Barbour–Brown (1992), §§2–3](https://user.math.uzh.ch/barbour/pub/Barbour/BBrown_PointProcess.pdf#page=4) argument gives
\[
 d_{\mathrm{TV}}(\mathcal L(\Xi),\operatorname{PPP}(\nu))
 \le\int \mathbb E\|\Xi-\Xi^x\|_{\mathrm{var}}\,\nu(dx),              \tag{1}
\]
where the norm is the total mass of the variation measure (the number of individual additions/deletions needed). Indeed for any measurable configuration event with indicator \(f\), let \(P_t f(\xi)\) evolve \(\xi\) by independent \(e^{-t}\)-thinning and adding \(\operatorname{PPP}((1-e^{-t})\nu)\). The immigration-death Stein solution is \(g=-\int_0^\infty(P_t f-\operatorname{PPP}(\nu)(f))\,dt\), convergent at each configuration by coupling to stationarity, with a bound \(\xi(\mathsf X)+\nu(\mathsf X)\). The semigroup and its generator give
\[
 f(\xi)-\operatorname{PPP}(\nu)(f)=
 \int \Delta_x g(\xi)\,\nu(dx)
 -\int\Delta_x g(\xi-\delta_x)\,\xi(dx), \qquad
 \Delta_xg(\xi)=g(\xi+\delta_x)-g(\xi).
\]
For measurable tests this identity follows by differentiating \(P_tg-g=\int_0^t(P_s f-\operatorname{PPP}(\nu)(f))\,ds\) at zero, using the single-birth/death rates; the linear bound on \(g\) and the binomial/Poisson jump count give an \(O(t^2)\) contribution from multiple changes at each fixed \(\xi\). The mixed second difference of \(P_t f\) is at most \(2e^{-2t}\) in absolute value: in the common coupling both added atoms must survive to have a noncanceling term, and a mixed difference of four values in \([0,1]\) has absolute value at most two. Hence \(|\Delta_y\Delta_xg|\le1\); the first difference likewise has absolute value at most one. Taking expectations, applying the reduced Campbell formula to the second integral, and telescoping along additions/deletions proves (1).

For Poisson input, the reduced Palm configuration is exactly the isolate set among the retained old vertices in the independent thinning of §2 of the infinite-range theorem. In that coupling the two terms of its (8) count the expected *actual* lost old isolates and gained new isolates. Their sum bounds \(\mathbb E\|\Xi_n-\Xi_n^x\|_{\mathrm{var}}\), not just an absolute difference of counts. The same near and far estimates thus give (1) with right side \(o(1)\).

For fixed count, the same-radius coupling in §4 of the [finite-range theorem](dettmann-binomial-square-hard-poisson-isolation.md), valid also at infinite range, bounds the expected number of lost and new isolates in the common iid location list, uniformly over the Poisson-size window. With probability \(1-o(1)\) no isolate changes at all, so the two point configurations agree, including positions. Moreover the two displayed first moment measures differ in variation by \(o(1)\): on \(nJ\le D_0\log n\) the density ratio is \(1+O((\log n)^2/n)\) and the total mass is bounded, while the two tails have negligible mass. Poisson point processes can be coupled by keeping the smaller common part of their intensities and adding independent discrepancy processes, so the TV error from changing the first moment measure is at most its variation difference. This proves the fixed-count statement.