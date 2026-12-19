# Last–Thorisson 7.4: marginal window invariance, infinite-measure obstruction and finite-measure converses

**The original question.** In [Last–Thorisson, Ann. Probab. 37 (2009), 790–813, printed p.811, Problem 7.4](https://arxiv.org/pdf/0906.2062#page=23), let \(Q\) be the sigma-finite measure of §6, and assume (7.2): moving the root by a mass-sample from a uniformly displaced compact window preserves its ambient law, for every admissible window. Does this already imply mass-stationarity, which in Definition 6.1 additionally preserves the joint law of the new root and the new position of the origin in the window? The same question appeared as Problem 8.4 in the [authors' November 2007 preprint, p.19](https://publikationen.bibliothek.kit.edu/1000010936/1010653#page=19). The answer in the printed sigma-finite setting is **no**, even for a smooth positive density on \(\mathbb R\). For finite \(Q\), it is **yes** on every countable discrete abelian group, and on \(\mathbb R^d\) whenever \(\xi\) is absolutely continuous, with no density lower bound, continuity, moment, or ambient standard-Borel hypothesis. For finite \(Q\) on \(\mathbb R^d\), it is also yes for arbitrary finite-total-mass \(\xi\), including singular measures. No assertion is made for infinite-total-mass singular measures with a finite root law.

These are narrower *tests* than in Problem 7.3. That broader-testing problem was addressed by [Alec Kriebel, 6 October 2026](https://doi.org/10.5281/zenodo.23180194), which is exact prior work for P7.3, not a competing proof for P7.4. The [Last–Thorisson 2015 positive-density result, Theorem 6](https://doi.org/10.1016/j.spa.2015.07.006) tests preserving allocations and makes extra hypotheses on a density field; it does not assume just the marginal window identities. A targeted search for the marginal compact-window question and an exponential counterexample did not locate an earlier answer.

## 1. Notation and sigma-finite counterexample

Use additive \(G\), a jointly measurable action \(\theta_t\) on \((\Omega,\mathcal F)\), and a nonzero \(Q\)-almost surely covariant Radon measure \(\xi_{\theta_t\omega}(B)=\xi_\omega(t+B)\). For relatively compact Borel \(C\) of positive Haar measure with Haar-null boundary, let \(K_C\) be the kernel on rooted environments obtained by sampling \(r\) uniformly in \(C\), then \(t\) from \(\xi_\omega|_{C-r}/\xi_\omega(C-r)\) and outputting \(\theta_t\omega\). Use the source's arbitrary probability fallback if the window is empty; it is irrelevant in the counterexample and at the good roots in the positive proofs. Hypothesis (7.2) is precisely \(QK_C=Q\) for all these \(C\). The [joint Mecke identity (2.7), p.7 of the author PDF](https://arxiv.org/pdf/0906.2062#page=7), together with Theorem 6.3, identifies mass-stationarity with invariance of \(Q(d\omega)\xi_\omega(dt)\) under \(J(\omega,t)=(\theta_t\omega,-t)\). The original setup and Definition 6.1 explicitly allow sigma-finite \(Q\).

Take \(\Omega=G=\mathbb R\), \(\theta_t a=a+t\), \(Q(da)=da\), and \(\xi_a(dt)=e^{a+t}\,dt\). These satisfy covariance and every admissible window has positive finite mass. For a fixed \(r\), the displacement law is proportional to \(e^t\mathbf 1_{C-r}(t)\,dt\), independent of \(a\). Hence \(QK_C=Q\) by translation invariance and Tonelli, for *every* \(C\). But the Campbell measure is \(e^{a+t}\,da\,dt\) and its \(J\)-image is \(e^a\,da\,dt\). For example these are unequal finite measures on the rectangle \(0<a<1,\ 1<t<2\). This is already a measure-only example, since \(a\mapsto\xi_a\) is injective with a measurable inverse on its image. The same proof with counting measure on \(\mathbb Z\) and \(\xi_a\{t\}=e^{a+t}\) gives a discrete counterexample.

## 2. Finite stationary laws cannot carry a two-point current

Let \(\theta\) be a bimeasurable bijection on a measurable space, \(Q\) a finite measure, and \(u\) a finite nonnegative measurable function positive \(Q\)-almost everywhere. Set \(v=u\circ\theta\). Consider the root kernel that jumps by \(\theta\) with probability \(v/[2(u+v)]\), by \(\theta^{-1}\) with probability \((u\circ\theta^{-1})/[2(u+u\circ\theta^{-1})]\), otherwise holds. Only its definition \(Q\)-almost everywhere is needed. If \(Q\) is invariant for this kernel, then
\[
                        v\,Q=u\,(\theta^{-1})_*Q.                         \tag{1}
\]
Indeed, write \(\mu=(v/(u+v))Q\) and \(\nu=(u/(u+v))(\theta^{-1})_*Q\), with zero ratio where both masses vanish. These are finite and supported on \(\{u>0,v>0\}\). The stationarity equation is \(\theta_*(\mu-\nu)=\mu-\nu\) (the actual signed transported mass has an immaterial factor \(1/2\)). Thus each Jordan part of \(\mu-\nu\) is a finite \(\theta\)-invariant measure. If its positive part \(\alpha\) were nonzero, decompose \(Q=h\alpha+Q_\perp\). The shifted singular part stays \(\alpha\)-singular, and the density of \(\mu-\nu\) relative to \(\alpha\) gives
\[
 \frac{v h-u(h\circ\theta)}{u+v}=1,\qquad
 \frac h u-\left(\frac h u\right)\circ\theta=\frac1u+\frac1v>0
                    \quad \alpha\text{-a.e.}
\]
The two finite-valued functions on the left have identical distributions under the finite invariant measure \(\alpha\). Applying a bounded strictly increasing function contradicts strict ordering. The negative part is ruled out with the reversed inequality. Hence \(\mu=\nu\); multiplication by \(u+v\) proves (1). This works also for an involution and does not assume that \(Q\) is quasi-invariant for \(\theta\).

## 3. Countable discrete groups

Assume \(Q\) is finite. Let \(D=\{\xi_\omega\{0\}>0\}\). Once rooted at a state in \(D\), every window centered as in the test includes a positive root atom, and mass-sampling lands at a positive atom. Thus under each \(K_C\), \(D\) is absorbing. For any state with nonzero \(\xi\) and outside \(D\), some finite \(C\ni 0\) gives a positive chance to enter \(D\): use \(r=0\) and a positive atom in \(C\). A countable increasing exhaustion of finite \(C\)'s suffices. For each such \(C\), finite stationarity cancels the contribution of \(D\) in \(QK_C(D)=Q(D)\), so the probability of entering from outside it integrates to zero. Consequently \(Q(D^c)=0\).

For each \(t\ne0\) use the actual admissible window \(C=\{0,t\}\). The two possible offsets \(r=0,t\) yield exactly the two-point kernel of §2 with \(u(\omega)=\xi_\omega\{0\}\) and \(\theta=\theta_t\). In (1), \(v(\omega)=\xi_\omega\{t\}\), so
\[
 \int F(\omega)\xi_\omega\{t\}\,Q(d\omega)
   =\int F(\theta_{-t}\omega)\xi_\omega\{-t\}\,Q(d\omega)
\]
for each nonnegative test \(F\). The displacement \(0\) is tautological; sum over \(t\), using arbitrary sections \(F(\omega)=g(\omega,t)\), to obtain Mecke reversal. This proves the claimed finite converse on every countable discrete abelian group.

## 4. Arbitrary absolutely continuous measures on \(\mathbb R^d\)

Use the canonical Borel density representative \(w_\omega(s)=\lim_{n\to\infty}\xi_\omega(B(s,1/n))/|B(0,1/n)|\) where that limit exists finitely and zero otherwise. On the invariant absolutely continuous class this is a density, and \(w_{\theta_t\omega}(s)=w_\omega(s+t)\) exactly. Let \(D=\{w_\omega(0)>0\}\) there. These roots are in the support, hence every ball window \(C=B_R\) is nonempty for its admissible offsets, and \(\xi_\omega\)-almost every sampled point \(s\) has \(w_\omega(s)>0\). Thus \(D\) is absorbing. At any other nonzero root, take an integer \(R\) so large that \(\xi_\omega(B_{R/2})>0\); every \(r\in B_{R/2}\) gives a nonempty \(B_R-r\), hence positive entrance probability into \(D\). The finite cancellation used in §3 gives \(Q(D^c)=0\).

No continuity of the ambient action in a topology or pointwise smoothness of \(w\) is required to pass from small windows to exact jumps. Choose a strictly positive probability density \(g\) on \(\mathbb R^d\) and set \(Q'=\int g(s)(\theta_s)_*Q\,ds\). Then \(Q'\) is equivalent to each of its fixed translates by strict positivity. Also \(Q\ll Q'\): if \(Q'(A)=0\), for \(Q\)-almost every \(\omega\) the set \(\{s:\theta_s\omega\in A\}\) is Lebesgue-null. The sample distribution for any fixed ball test \(K_C\) from a good root is absolutely continuous in \(s\), so \(Q(A)=QK_C(A)=0\). Therefore \((\theta_t)_*Q\ll Q'\) for every fixed \(t\). Lebesgue differentiation along each orbit in the defining integral for \(Q'\) shows that the origin is a Lebesgue point of the density at \(Q'\)-almost every state. Consequently \(0,t,-t\) are Lebesgue points of \(w_\omega\) for \(Q\)-almost every \(\omega\), for each fixed \(t\).

Fix \(t\ne0\), take \(B_\epsilon=B(0,\epsilon)\), \(\epsilon<|t|/3\), and \(C=B_\epsilon\cup(t+B_\epsilon)\). Each ball carries exactly half the offset probability. If \(r\in B_\epsilon\), the target balls are \(B_\epsilon-r\) and \(t+B_\epsilon-r\). At a Lebesgue point \(s\in\{0,t\}\),
\[
 \sup_{r\in B_\epsilon}\left|\frac{\xi_\omega(s+B_\epsilon-r)}{|B_\epsilon|}
                  -w_\omega(s)\right|
 \le 2^d\fint_{B(s,2\epsilon)}|w_\omega(v)-w_\omega(s)|\,dv\longrightarrow0.
\]
Thus the target-mass probabilities converge uniformly over this offset ball, with positive limiting denominator from \(w_\omega(0)>0\). The other offset ball gives the same conclusion for \(s=-t,0\). The output shifts lie within \(2\epsilon\) of their relevant centers \(s\).

For a bounded measurable \(F\) and smooth compactly supported probability density \(\phi\), use \(F_\phi(\omega)=\int\phi(z)F(\theta_z\omega)\,dz\). Its orbit modulus is bounded by \(\|F\|_\infty\|\phi(\cdot-y)-\phi\|_1\) for shift \(y\), uniformly in \(\omega\). The preceding estimates and bounded convergence give \(Q\)-invariance for the two-point kernel with \(u=w_\omega(0)\), \(v=w_\omega(t)\), tested against \(F_\phi\). Now choose ordinary smooth approximate identities \(\phi\): for each original state the convolution along its bounded measurable orbit converges at almost every Lebesgue point, so these tests converge to \(F\) \(Q'\)-almost everywhere and in \(L^1\) of \(Q,(\theta_t)_*Q,(\theta_{-t})_*Q\). All pair jump probabilities are bounded by one; invariance thus extends to \(F\). Formula (1) gives
\[
 \int F(\omega)w_\omega(t)\,Q(d\omega)
  =\int F(\theta_{-t}\omega)w_\omega(-t)\,Q(d\omega).
\]
This holds as an identity of measures on \(\Omega\) for every fixed \(t\ne0\), including cases of zero target density. Integrate with \(F(\omega)=g(\omega,t)\) for any nonnegative measurable \(g\), and change \(t\) to \(-t\) on the right. This is the joint Mecke identity.

## 5. Arbitrary measures of finite total mass

For completeness, on \(\mathbb R^d\) the finite-root-law converse also holds whenever \(0<\xi_\omega(G)<\infty\) almost surely. For \(C=B_R\), all but a proportion tending to zero of the uniform offsets have \(B_L\subset B_R-r\) for any fixed \(L\). For these offsets the normalized mass-sample in \(B_R-r\) differs in total variation from the normalized full measure by at most \(1-\xi_\omega(B_L)/\xi_\omega(G)\) once \(\xi_\omega(B_L)>0\). First \(R\to\infty\), then \(L\to\infty\), and finite \(Q\) with bounded convergence imply \(QK_{\rm all}=Q\), where \(K_{\rm all}\) simply reroots by a full mass-sample. At the new root the mass-sampling rule is the pushforward of the old one by subtracting the first sample. Two successive mass-samples are therefore obtained by taking two conditionally i.i.d. positions \(v,u\) in the original environment. The two orientations of the exchange identity under \(QK_{\rm all}\) are identical by swapping \(v,u\) in
\[
 Q(d\omega)\frac{\xi_\omega(dv)\xi_\omega(du)}{\xi_\omega(G)}.
\]
This proves Mecke by Tonelli. The same two-sample argument gives the converse for any compact \(G\) even with sigma-finite \(Q\), since \(C=G\) is itself an admissible test and \(K_C=K_{\rm all}\).