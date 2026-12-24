# The natural total-lifetime scale and sharp impossibility at the endpoints

Companion to [the relative-age criterion](PROOF.md), with the same renewal notation and infinite-mean assumption. These statements do not infer regular variation from an unproved conclusion about other possible scales.

**Natural linear scale.** The normalized total lifetime \(D_t/t\) converges weakly on the compact extended half-line \([0,\infty]\) if and only if the relative age \(V_t=A_t/D_t\) converges, equivalently if and only if \(\Phi(s)=1-\mathbb E e^{-sX_1}\) is regularly varying at zero. The index \(\alpha\) of \(\Phi\) gives the classical proper positive total-lifetime limit for \(0<\alpha<1\), the point mass at zero for \(\alpha=1\), and the point mass at infinity for \(\alpha=0\). In particular a proper nondegenerate limit at the specific scale \(t\) is possible exactly for a regularly varying interarrival tail of index \(-\alpha\), \(0<\alpha<1\). This is a converse with the **total interval length alone** in place of the forward or backward recurrence time.

**Prior natural-scale converse.** [Thaler (1998), Theorem 1(4), pp. 4595–4596](https://doi.org/10.1090/S0002-9947-98-02312-5) already gives a converse from convergence of the normalized total waiting time on the extended half-line for uniform sets of measure-preserving transformations, including discrete iid renewal towers. We give a direct renewal proof and do not claim first priority for the natural-scale converse. This is separate from the arbitrary-scale hypotheses in the later [multiplicative](MULTIPLICATIVE.md) and [affine](AFFINE.md) companions. The real-time converse also follows by independently observing at rate-one Poisson epochs: the counts in successive renewal intervals are iid mixed Poisson, and retaining the positive counts gives a discrete renewal tower. Its normalized total waiting time has the same limit on the extended half-line by the Poisson law of large numbers and independence of the inspection time. If the original interarrival Laplace deficit is \(\Phi\), the deficit of a positive count at argument \(s\) is \(\Phi(1-e^{-s})/\mathbb P(J>0)\), where \(J\) is the interval count. Thus Thaler's regular-variation criterion transfers back. The proof below is an alternative.

**Affine impossibility at the endpoints.** If \(\alpha=0\) or \(\alpha=1\), there are no deterministic \(a_t>0,b_t\in\mathbb R\) for which \((D_t-b_t)/a_t\) has a proper nondegenerate weak limit on \(\mathbb R\). This extends the multiplicative-scale impossibility of [PROOF.md](PROOF.md) and is distinct from its nonlinear probability-integral transformations.

## 1. Recovering the renewal index from the total interval length

The exponential-inspection law below is classical; see [Song–Karon–White–Goldbaum (2006)](https://doi.org/10.1111/j.1541-0420.2006.00536.x) and [Rauwolf, thesis §5.1](https://publications.rwth-aachen.de/record/976316/files/976316.pdf#page=114). The new use is the deterministic total-length converse, not the identity or the forward law, which follows from [Dynkin's Theorem 4](https://www.mathnet.ru/eng/im3572).

At a clock \(T_s\) of exponential rate \(s\) independent of the ordinary renewal sequence, the exact law is
\[
       \mathbb P(D_{T_s}\in dx)=
             \frac{(1-e^{-sx})F(dx)}{\Phi(s)} .
\tag{1}
\]
Indeed, integrate the exponential clock over each complete renewal interval and sum the factors \(\mathbb E e^{-sS_n}\). In particular for each \(q>0\),
\[
  \frac{\Phi(qs)}{\Phi(s)}
    =\mathbb E\,\frac{1-e^{-q sD_{T_s}}}{1-e^{-sD_{T_s}}}.
\tag{2}
\]
The displayed function of \(sD_{T_s}\) extends continuously at zero and infinity with values \(q\) and one respectively, and is bounded between \(\min(1,q)\) and \(\max(1,q)\).

Suppose \(D_t/t\Rightarrow Z\) on \([0,\infty]\). Write \(T_s=E/s\) with \(E\sim\mathrm{Exp}(1)\) independent. By conditional integration over each \(E=e>0\), \((E,D_{E/s}/(E/s))\) tends to \((E,Z)\) with independence. Equivalently, for the bounded continuous functions in (2), \(sD_{T_s}=E(D_{E/s}/(E/s))\) converges to \(E Z\) with the natural extended-half-line convention. Thus the ratio in (2) has a positive finite limit at every \(q>0\), forcing regular variation by the multiplicative limit law. A finite independent delay changes the numerator inspection law by a factor \(\mathbb E e^{-sS_0}\to1\) and on the event of inspecting before the initial delay (whose probability vanishes) can be omitted in the bounded expectation. The converse and the classification by index are exactly the deterministic limits already proved in [PROOF.md](PROOF.md), with \(D_t/t\to0\) at index one by (7) of that note.

The classical Dynkin–Lamperti theorem gives joint and separate age/residual scaling, including its usual converse for those individual variables. The sum then automatically converges in the classical domain of attraction. Formula (2) gives the converse starting instead from convergence of the sum alone. It does not use [Kevei's November 2026 converse](https://arxiv.org/abs/2611.37249) from a product of the renewal function and the interarrival tail.

## 2. Separation of all positive quantile levels

For \(p\in(0,1)\), let \(q_p(t)\) be the lower \(p\)-quantile of \(D_t\). At either endpoint \(\alpha\in\{0,1\}\),
\[
              \frac{q_v(t)}{q_u(t)}\longrightarrow\infty
              \qquad(0<u<v<1).
\tag{3}
\]

At index one, \(m(D_t)/m(t)\Rightarrow\mathrm{Uniform}[0,1]\) by [PROOF.md](PROOF.md). Since \(m\) is continuous strictly increasing and unbounded, convergence of its transformed quantiles gives \(m(q_p(t))/m(t)\to p\). Both quantiles in (3) tend to infinity, and any bounded ratio along a subsequence would force \(m(q_v(t))/m(q_u(t))\to1\) by uniform slow variation, contradicting its limit \(v/u>1\).

At index zero, \(q_p(t)/t\to\infty\) by \(D_t/t\to\infty\) in probability. The tail identity above \(t\) is \(\mathbb P(D_t>x)=U([0,t])\overline F(x)\), and for \(x>t\), \(\mathbb P(D_t\ge x)=U([0,t])\overline F(x-)\). With a finite independent delay the same identities hold for the delayed renewal function; its asymptotic is unchanged. The left and right tails of the interarrival law are asymptotically equal, since \(\overline F(x-)/\overline F(x)\le\overline F(x/2)/\overline F(x)\to1\). The quantile inequalities, together with \(U([0,t])\overline F(t)\to1\), give \(\overline F(q_p(t))/\overline F(t)\to1-p\). A bounded quantile ratio in (3) would again contradict uniform slow variation, this time of \(\overline F\).

Now suppose \((D_t-b_t)/a_t\Rightarrow Y\) for a proper nondegenerate real \(Y\). Choose three continuity points \(p_1<p_2<p_3\) of the quantile function of \(Y\) in \((0,1)\) such that its quantiles at \(p_1,p_2\) are distinct. All three quantiles are finite. Quantile convergence for the normalized laws would make
\[
 \frac{q_{p_3}(t)-q_{p_1}(t)}{q_{p_2}(t)-q_{p_1}(t)}
 \longrightarrow
 \frac{q_{p_3}(Y)-q_{p_1}(Y)}{q_{p_2}(Y)-q_{p_1}(Y)}<\infty.
\]
But (3) makes the left side diverge, a contradiction. This argument places no monotonicity or smoothness conditions on \(a_t,b_t\), and covers laws \(Y\) with atoms.

The index-one transformed marginal under a regularly varying tail of index \(-1\) already follows from [Erickson, §9, Theorem 6](https://doi.org/10.1090/S0002-9947-1970-0268976-9); in that restricted setting the quantile obstruction follows directly from it. In the companion theorem it holds under the full slowly varying integrated-tail condition without a regularly varying survival function. In either endpoint, nonlinear transformations can still have proper nondegenerate limits, exactly as in [PROOF.md](PROOF.md).
