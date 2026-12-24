# When a null-recurrent renewal interval has a limiting relative age

Research draft. This addresses the exact relative-age question in [Thorisson, *Some Open Probability Problems*, §1, Problem 1.1](https://cms.dm.uba.ar/depto/public/Some%20Open%20Problems-preprint.pdf#page=1), published as [*Open problems in renewal, coupling and Palm theory* (2011)](https://doi.org/10.1007/s11134-011-9241-2). The universal uniform-limit assertion was already known to be false from regularly varying examples. The scope here is the necessary and sufficient condition for **any** deterministic-time limit, including the full integrated-tail endpoint, and a joint nonlinear limit at that endpoint.

## 1. Statements

Let \(X_i>0\) be i.i.d., with law \(F\), tail \(\overline F(x)=\mathbb P(X_1>x)\), and \(\mathbb E X_1=\infty\). Take the ordinary renewal sums \(S_0=0,\ S_n=X_1+\cdots+X_n\); a finite independent initial delay has the same conclusions. Write \(\nu(t)=\max\{n:S_n\le t\}\) and
\[
 A_t=t-S_{\nu(t)},\qquad D_t=X_{\nu(t)+1},\qquad
 V_t=A_t/D_t,\qquad
 m(t)=\int_0^t\overline F(x)\,dx,\qquad
 \Phi(s)=1-\mathbb E e^{-sX_1}.
\]
Both non-arithmetic and arithmetic laws are permitted; limits are for real \(t\to\infty\). The normalization of Thorisson's \(U_t\) is our \(V_t\).

**Theorem.** The following are equivalent:
1. \(V_t\) has a weak limit on \([0,1]\) as \(t\to\infty\).
2. \(\Phi\) is regularly varying at zero, necessarily with index \(\alpha\in[0,1]\).

If \(0<\alpha\le1\), the limiting cumulative distribution function is \(u^\alpha\) for \(u\in[0,1]\); if \(\alpha=0\) the limit is the point mass at zero. In particular **the limit is uniform if and only if \(m\) is slowly varying at infinity**. For \(\alpha<1\), condition 2 is equivalent to regular variation of \(\overline F\) at infinity with index \(-\alpha\); at \(\alpha=1\), regular variation of the tail itself is not required.

**Endpoint joint law.** In the infinite-mean case with \(m\) slowly varying,
\[
 \left(\frac{m(D_t)}{m(t)},\,V_t\right)\ \Longrightarrow\
       (\mathsf U_1,\mathsf U_2),
\tag{1}
\]
where \(\mathsf U_1,\mathsf U_2\) are independent uniforms on \([0,1]\). No positive deterministic multiplicative normalization \(D_t/\phi(t)\) then has a proper nondegenerate weak limit. This holds even without assuming \(\phi\) nondecreasing. The obstruction relevant to Thorisson Problem 1.2 extends here to every slowly varying integrated tail with infinite mean; its regularly varying survival subclass already follows from Erickson, as detailed below. (1) uses a **nonlinear** transformation, not normalization by a multiplicative scale. Finite-mean renewal processes are not included in (1): \(m(t)\) remains bounded there, and the first coordinate is instead determined by the finite-mean size-biased total lifetime when that classical limit applies.

At \(\alpha=0\) there is a second nonlinear marginal:
\[
      D_t/t\longrightarrow\infty\quad\text{in probability},
      \qquad \frac{\overline F(D_t)}{\overline F(t)}
                \Longrightarrow \mathsf U_1 .
\tag{2}
\]
No proper nondegenerate multiplicative limit exists at that endpoint either. At \(0<\alpha<1\), the known \(D_t/t\) and \(V_t\) have the classical non-independent joint scaling, and replacing \(t\) by \(\phi(t)\) gives a proper nondegenerate limit exactly when \(\phi(t)/t\) tends to a finite positive constant. Thus all multiplicative possibilities are classified within the class where \(V_t\) has a limit. No classification of a multiplicative limit for arbitrary laws without a relative-age limit is asserted.

## 2. Exponential observation gives the necessary condition

Let \(T_s\sim\mathrm{Exp}(s)\) be independent of the renewal process. The contribution of each interval \([S_n,S_{n+1})\) to \(V_{T_s}\le u\), \(0<u\le1\), is its first fraction \(u\) in that interval. Consequently
\[
 \mathbb P(V_{T_s}\le u)
    =\sum_{n\ge0}\mathbb E\left[e^{-s S_n}(1-e^{-su X_{n+1}})\right]
    =\frac{\Phi(su)}{\Phi(s)}.
\tag{3}
\]
This is exact; the random inspection has a density so renewal endpoints introduce no convention in this calculation. With finite independent delay \(S_0\), take \(D_t=V_t=0\) before the delay, and on \(T_s\ge S_0\) the right side is multiplied by \(\mathbb E e^{-sS_0}\). The omitted probability tends to zero as \(s\downarrow0\).

If \(V_t\) has a weak limit, randomizing \(t=T_s\to\infty\) in probability preserves the limit by bounded integration. Accordingly the ratios in (3) converge at every continuity point of the limiting distribution in \((0,1)\). Each function \(u\mapsto\Phi(su)/\Phi(s)\) is increasing concave, zero at zero, one at one, and bounded by \(\max(1,u)\) for \(u>0\), by concavity of \(\Phi\). On compact subintervals of \((0,\infty)\) these functions are therefore equi-Lipschitz. The convergences on a dense set give convergence to a continuous function on \((0,1)\), and the bounds \(u\le\Phi(su)/\Phi(s)\le1\) for \(0<u\le1\) give limit one at \(u=1\). For \(u>1\) use the reciprocal identity at \(1/u\) with the base \(su\). Thus the ratio has a finite positive limit \(L(u)\) for every \(u>0\). Applying the ratio twice gives \(L(uv)=L(u)L(v)\); continuity gives \(L(u)=u^\alpha\). The bounds on \(u\in(0,1)\) give \(0\le\alpha\le1\). These ratios characterize the limiting CDF there, including the possible mass at zero when \(\alpha=0\); no mass at one remains because \(u^\alpha\to1\) as \(u\uparrow1\).

The transform identity
\[
       \Phi(s)/s=\int_0^\infty e^{-s x}\overline F(x)\,dx
                =\int_{[0,\infty)}e^{-s x}\,dm(x)
\]
and Karamata's theorem show that \(\Phi\) has index \(\alpha\) at zero exactly when \(m\) has index \(1-\alpha\) at infinity. If \(\alpha<1\), monotone density for \(\overline F\) then gives the stated tail regular variation, including index zero. Conversely the same Tauberian theorem shows that \(\alpha=1\) needs only slow variation of \(m\). An explicit strictly larger infinite-mean, non-arithmetic class at this endpoint is obtained by mixing equally a variable with tail \(2^{-k}\) on \(2^k\le x<2^{k+1}\), \(k\ge0\), and an independent uniform-law component on \([1/2,1]\). The tail is not regularly varying because multiplicative ratios of the dyadic steps oscillate. Yet \(m(t)\sim\frac12\log_2 t\).

## 3. The subcritical indices

For \(0<\alpha<1\), the joint Dynkin–Lamperti limit has density for \((A_t/t,D_t/t)\) tending in law to the density
\[
   \frac{\alpha\sin(\pi\alpha)}{\pi}\,
   (1-a)^{\alpha-1}d^{-1-\alpha}\,
   \mathbf1_{\{0<a<1,\ d>a\}}\; da\,dd .
\tag{4}
\]
Here \(a,d\) are the limiting scaled age and total lifetime, not parameters of the renewal law. This is the classical joint age/residual formula after adding the coordinates. To check it without an endpoint continuity assumption, before taking limits the joint law of \((1-A_t/t,D_t/t)\) is the product \(U(t\,dx)F(t\,dd)\) restricted to \(0\le x\le1<x+d\), by summing the candidate last renewals. On compact regions away from zero and the crossing boundaries, \(\overline F(t)U(t\,dx)\) tends to the measure with density \((\sin(\pi\alpha)/\pi)x^{\alpha-1}\) by Karamata, and \(F(t\,dd)/\overline F(t)\) tends to \(\alpha d^{-1-\alpha}\,dd\). The resulting density (4) integrates to one, so compact exhaustion gives the full distributional limit, in both the arithmetic and non-arithmetic cases. The transformation \(u=a/d\) yields CDF \(u^\alpha\) for \(V\), as in [Blanchet–Glynn–Thorisson](https://arxiv.org/abs/1503.08374) and [Angus–Ding](https://www.sciencedirect.com/science/article/abs/pii/S0167715220300481). For direct integration of (4), fix \(a\) and integrate over \(d\ge a/u\); the integral is \((a/u)^{-\alpha}/\alpha\), giving \(u^\alpha\) by the Beta identity. The scaled \(D\) is finite and strictly positive with unbounded support. On \(D>d_0>1\) one has \(V\le1/d_0\), while the marginal \(V\) has positive mass above this threshold. Thus the two coordinates are not independent. Any deterministic positive \(\phi\) giving a proper nondegenerate limit of \(D_t/\phi(t)\) in this regime must satisfy \(\phi(t)/t\to k\in(0,\infty)\): subsequences tending to zero or infinity are excluded by the positive, finite \(D\) limit, and two different finite positive subsequential ratios would give different dilates of that law.

If \(\alpha=0\), Karamata applied to the Laplace transform of \(U(dx)=\sum_{n\ge0}\mathbb P(S_n\in dx)\), namely \(1/\Phi(s)\), gives \(U([0,t])\overline F(t)\to1\). For any \(x\ge t\) the exact tail identity is
\[
     \mathbb P(D_t>x)=U([0,t])\,\overline F(x).
\tag{5}
\]
In fact a renewal before or at \(t\) followed by a jump greater than \(x\ge t\) automatically spans the observation, and the candidate events for different renewals are disjoint. With the slowly varying tail, (5) gives \(D_t/t\to\infty\) in probability, hence \(V_t\to0\). For \(u\in(0,1)\) choose a tail quantile \(x_t\ge t\) with \(\overline F(x_t)\sim u\overline F(t)\). Such asymptotic quantiles exist since the relative tail jumps vanish: \(\overline F(x-)/\overline F(x)\le \overline F(x/2)/\overline F(x)\to1\); also \(x_t/t\to\infty\) by slow variation. Formula (5), with negligible mass at a tail jump, gives (2). A hypothetical proper nondegenerate limit of \(D_t/\phi(t)\) would require \(\phi(t)/t\to\infty\) by \(D_t/t\to\infty\). At finite positive \(x<y\), the probability \(D_t/\phi(t)\in(x,y]\) then tends to zero by (5) and \(\overline F(y\phi(t))/\overline F(x\phi(t))\to1\). This rules out any proper nondegenerate limit.

## 4. The full index-one endpoint

Assume \(m(t)\uparrow\infty\) slowly varies. [Uchiyama, *A renewal theorem for relatively stable variables*](https://arxiv.org/pdf/1911.10889#page=4), Corollary 2, gives
\[
           m(t)\,U([t,t+h))\ \longrightarrow\ h
\tag{6}
\]
for fixed \(h>0\) in the non-arithmetic case; the cited [arithmetic analog, Appendix (B), Lemma 67](https://arxiv.org/pdf/1802.09832#page=57), gives the same statement for \(h\) a multiple of the span. This is the renewal-measure input, not a joint statement about \(V_t,D_t\). The same Tauberian argument as above gives \(U([0,t])\sim t/m(t)\). Monotonicity of the tail and slow variation of \(m\) imply \(x\overline F(x)=o(m(x))\), by comparing \(m(x)-m(x/2)\) with \((x/2)\overline F(x)\). In particular, \(\mathbb E[X_1\mathbf1_{\{X_1\le x\}}]=m(x)-x\overline F(x)\sim m(x)\). These implications also appear in Uchiyama's proof of Corollary 2.

For every fixed \(\varepsilon\in(0,1)\),
\[
   \mathbb P(D_t>\varepsilon t)\le U([0,t])\,\overline F(\varepsilon t)\to0 ,
\tag{7}
\]
by counting all renewals at \(s\le t\) followed by a jump longer than \(\varepsilon t\); the bound need not be an equality here. For a fixed \(b\in(0,1)\) choose \(h_t\) with \(m(h_t)=b\,m(t)\). The continuous function \(m\) is strictly increasing and unbounded because \(F\) has unbounded support. We have \(h_t\to\infty\) and \(h_t/t\to0\), by the uniform slow-variation theorem or comparison with \(m(\varepsilon t)\) for each \(\varepsilon>0\). For \(0<u<1\), conditioning on the crossing jump gives exactly
\[
 \mathbb P(D_t\le h_t,\ V_t\le u)=
       \int_{(0,h_t]} U([t-u x,t])\,F(dx).
\tag{8}
\]
Here \(t-u x>0\) for large \(t\); \(u<1\) assures the age is strictly less than \(x\) and hence the interval truly spans \(t\). At \(u=1\) use \((t-x,t]\) instead, excluding a renewal interval ending exactly at \(t\).

Partition each interval in (8) into fixed-length blocks, using a span multiple in the arithmetic case. Both endpoints lie in \([t-h_t,t]\). By (6) and \(m(y)/m(t)\to1\) uniformly on \([t-h_t-O(1),t+O(1)]\), the mass of each complete block of length \(h\) is \((1+o(1))h/m(t)\), uniformly over its position. At most two boundary blocks account for all leftovers and endpoint inclusions, so
\[
  U([t-u x,t])=(1+o(1))\,\frac{ux}{m(t)}
                  +O\!\left(\frac1{m(t)}\right)
       \qquad (0<x\le h_t),
\]
uniformly with the error in the multiplicative term interpreted as an absolute bound by \(o(1)\,ux/m(t)\). The same estimate applies to \((t-x,t]\). Inserting this into (8) gives the limit \(ub\) and at \(u=1\) gives \(b\). By (7) the chance that \(m(D_t)/m(t)>1\) tends to zero. Letting \(b\uparrow1\) now gives the uniform marginal for \(V_t\), and the two-coordinate CDFs prove (1).

Finally let \(\phi(t)>0\) be any multiplicative normalization. A proper nondegenerate weak limit would entail a positive limiting probability in some interval \((x,y]\) with \(0<x<y<\infty\) and continuity endpoints. Along any subsequence where \(\phi(t)\) stays bounded this is impossible since \(D_t\to\infty\) in probability by (1). Otherwise pass to \(\phi(t)\to\infty\). Slow variation gives \(m(y\phi(t))/m(x\phi(t))\to1\). If \(m(x\phi(t))/m(t)\) is unbounded, take a further subsequence where it tends to infinity; on that subsequence the event \(D_t>x\phi(t)\) has vanishing probability by tightness in (1). Along any remaining subsequence with that ratio bounded, the image interval for \(m(D_t)/m(t)\) has length tending to zero, and its continuous uniform limiting distribution again gives probability tending to zero. This contradiction works for nondecreasing or arbitrary deterministic positive \(\phi\). In particular \(D_t/m(t)\to\infty\), since \(m(Cm(t))/m(t)\to0\) for every \(C>0\). We do not assert anything about affine centering and scaling here.

A finite independent initial delay leaves the deterministic-time limits above unchanged: condition on each finite realized delay, replace \(t\) by \(t-S_0\), and use the regular-variation ratios of the deterministic transforms and bounded convergence. The event \(S_0>t\) is negligible. For the no-normalization conclusions the transformed joint laws or the delayed analogue of (5) (with the delayed renewal function, whose scale is unchanged) give the same arguments.

## 5. Exact prior boundaries

- [Blanchet–Glynn–Thorisson 2015](https://arxiv.org/abs/1503.08374) prove the \(0<\alpha<1\) relative-age law. [Angus–Ding 2020](https://www.sciencedirect.com/science/article/abs/pii/S0167715220300481) give the relative-age assertion for regularly varying survival throughout \(0\le\alpha\le1\). These already disprove the universal uniform-limit conjecture. The converse via (3), the general α=1 class without regularly varying survival, and its joint law (1) are the relevant additions.
- [Erickson 1970, §9, Theorem 6](https://doi.org/10.1090/S0002-9947-1970-0268976-9) already gives the diagonal uniform joint law for the two **transformed** backward and forward recurrence times when the survival is regularly varying of index \(-1\), which in particular yields the marginal \(m(D_t)/m(t)\Rightarrow {\rm Uniform}\) in that class, and therefore the no-multiplicative-scale conclusion there. Independence in (1) instead concerns this transformed size and the **untransformed ratio** \(A_t/D_t\). Uchiyama's broader strong renewal theorem is the direct input for (8).
- [Kesseböhmer–Slassi, *Critical waiting time processes in infinite ergodic theory*, Theorems 2.3–2.4](https://arxiv.org/pdf/math/0607681#page=7) already establish the respective transformed total-waiting marginals for uniform or uniformly returning sets under their wandering-rate hypotheses, including renewal-tower antecedents and logarithmic uniform examples. The raw transformed marginals are not the claimed addition here. The distinctions are the deterministic relative-age converse and, at the index-one endpoint, its joint independence from the transformed total interval.
- [Rauwolf, *Limit theorems for renewal processes with infinite mean interarrival time under random inspection*](https://d-nb.info/1376232030/34) and [the thesis, §§3.2.6 and 4.6, Corollary 4.18](https://publications.rwth-aachen.de/record/976316/files/976316.pdf#page=108) give the relative-age integral at a general random clock and the forward limit under assumed regular variation. The exponential specialization (3) follows from that integral by Tonelli; the addition is using the specialization to obtain the deterministic-time converse. The later [*Dynkin–Lamperti problem*](https://arxiv.org/abs/2611.37249) addresses the converse from a renewal-product asymptotic, not the relative-age or nonlinear joint-size statements here.

## Reviewed companion from the December campaign

Full cold proof PASS for precise increments: incumbent already gives stronger arithmetic+nonarithmetic relative-age distribution classification, nonlinear independent uniforms at index one, no affine scaling. New convergence of sole mean suffices: exponential law CDF g(su)/g(s), ratio integral G/(sg)→1−μ gives log-derivative and regular variation g via Karamata. Nonlattice endpoint strong renewal theorem yields uniform interval approximation (L+O(1)+o(1)L)/m(t), then marked-gap integration yields uniform error over Borel length sets and u thresholds against truncated size-bias product. Finite delay handled by nested comparison measures. Valid sharper rectangle metric (not full joint TV, since ratio can be atomic). See [thorisson-null-renewal-relative-age-classification](supporting/thorisson-null-renewal-relative-age-classification.md).
