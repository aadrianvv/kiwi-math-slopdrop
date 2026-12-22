# The relative age of a null-recurrent renewal process: exact limit classification

Research manuscript, 18 December 2026.

Let the renewal gaps have a fixed nonlattice distribution \(F\) on \((0,\infty)\) of infinite mean, and let the initial delay be almost surely finite and independent of the gaps. Write \(A_t\) for the age, \(D_t\) for the whole interval length containing \(t\), and \(U_t=A_t/D_t\) (at a renewal epoch use the new interval). Put
\[
 \overline F(x)=1-F(x),\qquad m(t)=\mathbb E(X_1\wedge t)=\int_0^t\overline F(x)\,dx .
\]
The following are equivalent: \(U_t\) converges in distribution; its mean \(\mathbb E U_t\) converges; and \(m\) is regularly varying at infinity. More exactly, if \(m\in \mathrm{RV}_{1-\alpha}\), \(0\le\alpha\le1\), the limit has CDF \(u^\alpha\) on \(0<u<1\) (a mass at \(0\) for \(\alpha=0\)). In particular the limit is uniform if and only if \(m\) is slowly varying.

In the slowly varying case the endpoint also admits a uniform size-bias description:
\[
 \sup_{\substack{B\subset(0,\infty)\ {\rm Borel}\\0\le u\le1}}
 \left|\mathbb P(D_t\in B,\ U_t<u)
       -u\,\frac{\mathbb E[X_1;X_1\in B,\ X_1\le t]}{m(t)}\right|\longrightarrow0. \tag{1}
\]
Consequently \((m(D_t)/m(t),U_t)\) converges to two independent uniforms, but **no** deterministic positive function \(\phi(t)\) makes \(D_t/\phi(t)\) converge to a nondegenerate finite random variable. This last assertion does not require \(\phi\) to be nondecreasing.

**Original questions and prior.** [Thorisson, *Coupling, Stationarity, and Regeneration* (2000), Chapter 2 Remark 10.2, p.74](https://djvu.online/file/nGo51NDsqpbl6) asked whether the relative age remains asymptotically uniform in the infinite-mean case. [Thorisson, *Open problems in renewal, coupling and Palm theory*, Queueing Systems 68 (2011), 313–319](https://doi.org/10.1007/s11134-011-9241-2), [author preprint §1 Problems 1.1–1.3, pp.1–2](https://cms.dm.uba.ar/depto/public/Some%20Open%20Problems-preprint.pdf#page=1), asks uniformity, existence of a deterministic multiplicative scaling of \(D_t\) (specifically including \(m(t)\)), and the conditional combination of uniformity and such a scale.

The negative answer to the unrestricted uniformity question is known: [Blanchet–Glynn–Thorisson (2015), Theorem 1](https://arxiv.org/abs/1503.08374) obtained the \(u^\alpha\) forward law for \(0<\alpha<1\) with additional gap-density assumptions, and [Angus–Ding (2020), pp.1–5 and concluding discussion](https://doi.org/10.1016/j.spl.2020.108745) obtained it for all regularly varying **survival functions** of index \(-\alpha\), \(0\le\alpha\le1\), using the direct last-renewal approach behind (3). [Rauwolf, *Renewal Processes with Random Time* (2023), §4.6, Corollary 4.18](https://publications.rwth-aachen.de/record/976316/files/976316.pdf#page=108) transfers their forward limit to suitable independent random inspection times, under the same gap-tail hypothesis. In Section 1 we instead use exponential observation in the reverse direction and recover regular variation from the convergence of one bounded moment.

[Erickson (1970), Theorem 6](https://doi.org/10.1090/S0002-9947-1970-0268976-9) already obtains the joint \(m\)-normalized age/residual limits assuming \(t\overline F(t)\) slowly varying; this implies the \(m\)-normalized total-length marginal and its no-multiplicative-scale consequence in that regime, which includes the Pareto example in Section 4. At the index-one endpoint, slow variation of the truncated mean \(m\) is strictly weaker than regular variation of the survival function. We use [Uchiyama (2020), Corollary 2](https://arxiv.org/pdf/1911.10889#page=4) to obtain the stronger size-bias estimate (1) throughout this endpoint. Together with the converse it implies that the two premises of Thorisson's Problem 1.3 cannot occur together for any one null-recurrent nonlattice law. [Kevei, arXiv:2611.37249 (Nov. 2026), pp.1–2](https://arxiv.org/pdf/2611.37249#page=2) proves a regular-variation converse for the distinct statistic \(\mathbb P(D_t>t)=\overline F(t)\mathcal R([0,t])\), not for the relative age. A targeted search did not locate the one-moment converse or (1); priority for these precise claims is provisional.

## 1. An independent exponential observation makes the converse exact

First take zero delay. Let \(E_s\) be independent exponential time of rate \(s>0\), write \(S_n=\sum_{j=1}^n X_j\), and \(g(s)=1-\mathbb E e^{-sX_1}\). For \(0<u\le1\), integrate the exponential density over the first fraction \(u\) of each interval:
\[
 \mathbb P(U_{E_s}\le u)
 =\sum_{n\ge0}\mathbb E\!\left[e^{-sS_n}(1-e^{-suX_{n+1}})\right]
 =\frac{g(su)}{g(s)}. \tag{2}
\]
There is no endpoint atom in this integration. For a finite independent delay the contribution prior to the first renewal is at most \(1-\mathbb E e^{-sS_0}=o(1)\), and the right side is multiplied by \(\mathbb E e^{-sS_0}\) on the remaining event.

Suppose even just \(\mathbb E U_t\to\mu\). Since \(0\le U_t\le1\), integration at the independent exponential clock gives \(\mathbb E U_{E_s}\to\mu\). Set \(G(s)=\int_0^s g(v)\,dv\). Integrating the CDF in (2), and ignoring the \(o(1)\) delay correction, gives
\[
 1-\mu=\lim_{s\downarrow0}\frac{G(s)}{s g(s)}.
\]
The concavity of \(g\), monotonicity, and \(g(0)=0\) give \(u\le g(su)/g(s)\le1\), so \(0\le\mu\le1/2\). As \(G'=g\) and \(G>0\), the logarithmic derivative \(sG'(s)/G(s)\) tends to \(r=1/(1-\mu)\). Integrating the logarithmic derivative between \(s\) and \(\lambda s\) for each fixed \(\lambda>0\) shows \(G(\lambda s)/G(s)\to\lambda^r\). Then \(g(s)\sim rG(s)/s\), so that \(g\) is regularly varying at zero with index \(\alpha=r-1=\mu/(1-\mu)\in[0,1]\). Thus convergence of this single bounded moment already implies the necessary regular variation.

Since \(g(s)/s=\int_0^\infty e^{-sx}\,dm(x)\), the Karamata Laplace–Stieltjes theorem for the nondecreasing \(m\) gives the equivalence
\[
 g(s)\in\mathrm{RV}_{\alpha}\ (s\downarrow0)
 \quad\Longleftrightarrow\quad m(t)\in\mathrm{RV}_{1-\alpha}\ (t\to\infty).
\]
In this case \(g(s)\sim \Gamma(2-\alpha)\,s\,m(1/s)\). Notice that every possible regular variation index of \(m\) belongs to \([0,1]\), since \(m\) is increasing, concave and zero at zero.

## 2. The forward limit below index one

Assume \(0\le\alpha<1\). The monotone density theorem gives \(\overline F(x)\sim(1-\alpha)m(x)/x\), hence \(\overline F\in\mathrm{RV}_{-\alpha}\). For zero delay let \(\mathcal R=\sum_{n\ge0} F^{*n}\) denote the renewal measure. By conditioning on the last renewal and then on its fresh gap, for \(0<u<1\),
\[
 \mathbb P(U_t<u)
 =\int_{[0,t]}\overline F((t-y)/u)\,\mathcal R(dy)
 =\mathbb E\!\left[\frac{\overline F(A_t/u)}{\overline F(A_t)}\right]. \tag{3}
\]
For the second identity, the age law is the pushforward of \(\overline F(t-y)\mathcal R(dy)\) by \(y\mapsto t-y\); every gap is strictly positive and the strict inequality in (3) uses the strict tail. The infinite-mean Blackwell theorem gives \(A_t\to\infty\) in probability, since \(A_t\le M\) requires a renewal in \([t-M,t]\), of expected count tending to zero (or take a slightly larger half-open interval). The ratio in (3) is at most 1 and tends to \(u^\alpha\) as its age argument tends to infinity. This recovers the Angus–Ding forward statement for these exponents, including the degenerate \(\alpha=0\).

## 3. Slowly varying truncated mean: the endpoint product law

Now \(m\) is slowly varying and tends to infinity. By Uchiyama's Corollary 2, \(m(s)\mathcal R([s,s+h))\to h\) for each fixed \(h>0\). In particular, for \(s\in[t/2-2,t+2]\), every unit interval starting at \(s\) has measure \((1+o(1))/m(t)\) uniformly, by slow variation and the definition of convergence at infinity. Partition into such intervals and bound the endpoint fragments (including atoms) by at most two extra intervals. For \(0\le L\le t/2\) this gives
\[
 \mathcal R((t-L,t])=\frac{L+O(1)+o(1)L}{m(t)} \tag{4}
\]
with errors uniform in \(L\). Here \(L=0\) simply denotes an empty interval.

For any Borel \(B\) and \(0<u\le1\), by summing over the last-renewal position,
\[
 \mathbb P(D_t\in B,\ U_t<u,\ D_t\le t/2)
 =\int_{B\cap(0,t/2]}\mathcal R((t-uz,t])\,F(dz). \tag{5}
\]
The interval condition \(0\le t-y<uz\) guarantees \(t-y<z\), so the selected gap straddles \(t\) and its left endpoint is indeed the last renewal. Formula (5) also holds at \(u=0\) with both sides zero. Apply (4) at \(L=uz\): the error after integrating is \(O(1)/m(t)+o(1)\) uniformly in \(B,u\), because \(\int_{(0,t/2]} zF(dz)\le m(t)\).

We have \(x\overline F(x)=o(m(x))\), since \(m(x)-m(x/2)\ge(x/2)\overline F(x)\). Hence \(M_1(x):=\mathbb E[X_1;X_1\le x]=m(x)-x\overline F(x)\sim m(x)\). Taking \(u=1\) and \(B=(0,\infty)\) in (5) gives \(\mathbb P(D_t\le t/2)\to1\) since \(U_t<1\) always and \(m(t/2)/m(t)\to1\). Also \([M_1(t)-M_1(t/2)]/m(t)\to0\). Thus replace the cutoff \(t/2\) by \(t\) in the comparison measure and remove it from the probability, proving (1).

For \(0<a<1\), define \(x_t=m^{-1}(a\,m(t))\) (strict increase and continuity follow from the unbounded support). Then \(x_t\to\infty\) and \(x_t/t\to0\), since \(m(\varepsilon t)/m(t)\to1\) for each \(\varepsilon>0\). Formula (1) with \(B=(0,x_t]\) gives
\(\mathbb P(m(D_t)/m(t)\le a,\ U_t<u)\to au\), for \(0\le u\le1\); these distribution identities yield independent uniform limits. This settles the remaining forward case of the classification.

The delay does not affect these conclusions. At deterministic time \(t\ge S_0\), conditional on the realized finite delay, restart at its first renewal and observe at \(t-S_0\). This preserves the \(U_t\) limits by bounded convergence, including (3). For (1) the comparison measures \(x{\bf 1}_{x\le t-s}F(dx)/m(t-s)\) and \(x{\bf 1}_{x\le t}F(dx)/m(t)\) differ by \(o(1)\) in total variation for fixed \(s\): their numerator measures are nested, the numerator masses are asymptotic to \(m(t-s),m(t)\) respectively, and \(m(t-s)/m(t)\to1\). The errors are uniformly bounded and can be averaged over \(S_0\); the event \(S_0>t\) has probability \(o(1)\) and can be assigned any convention. The converse already included the delay in (2).

## 4. The obstruction to every multiplicative normalization

Let \(W_t=m(D_t)/m(t)\); in the endpoint regime \(W_t\Rightarrow {\rm Unif}[0,1]\). For any fixed \(0<a<b<\infty\) and any sequence \(t\to\infty\) along which \(\phi(t)\to\infty\), the set \(a\phi(t)\le D_t\le b\phi(t)\) requires
\[
 W_t\in[\ell_t,r_t],\qquad \ell_t=\frac{m(a\phi(t))}{m(t)},\quad
 r_t=\frac{m(b\phi(t))}{m(t)},\qquad r_t/\ell_t\to1.
\]
If \(\ell_t>2\) its probability tends to zero by tightness and the support of the limit. Otherwise the interval length tends to zero, and because the limit is continuous the supremum of \(W_t\)-probabilities over intervals of this length tends to zero (e.g. uniform convergence of the distribution functions). If \(\phi\) is bounded on a subsequence, the event likewise has probability tending to zero there, since \(D_t\to\infty\) in probability; this last fact also follows directly from the \(W_t\) limit and \(m(t)\to\infty\). Taken together, for every positive \(\phi\) the probability of any fixed compact subinterval of \((0,\infty)\) for \(D_t/\phi(t)\) tends to zero. Any nondegenerate finite nonnegative limit would give positive mass to some such interval. This is impossible. Moreover \(m(c m(t))/m(t)\to0\) at every fixed \(c>0\) because \(m(y)/y=\mathbb E[(X_1/y)\wedge1]\to0\), so \(D_t/m(t)\to\infty\) in probability at the endpoint. For example, the continuous law \(\overline F(t)=(1+t)^{-1}\) has \(m(t)=\log(1+t)\); then \(\log(1+D_t)/\log(1+t)\) is asymptotically uniform but no deterministic linear-in-\(D_t\) scaling works.
