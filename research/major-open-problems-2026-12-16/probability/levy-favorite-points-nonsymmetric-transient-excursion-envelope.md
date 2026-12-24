# Favourite points of real Lévy processes: no symmetric or recurrent assumption

Same-package companion to the [Eisenbaum–Khoshnevisan Open Problem 1.5 note](eisenbaum-khoshnevisan-favorite-points-singleton-polarity.md). It answers a strictly larger real Lévy question without relying on a Gaussian isomorphism. The preceding note remains the separate direct argument in the original jointly continuous Hunt setting with symmetric killed kernel, including the isolated-point distinction.

**Theorem.** Let \(X\) be a real Lévy process that is not compound Poisson and for which \(0\) is regular for itself. Use the canonical nonnegative occupation-density point local times \(L^x_t\), continuous in \(t\) at each fixed \(x\), not arbitrary point modifications of an a.e. density. No joint continuity in \(x,t\), symmetry or recurrence is assumed. There are deterministic nonzero \(x_n\to0\) and \(b_n>0\) such that, under \(\mathbb P_0\), almost surely simultaneously for every \(t>0\),
\[
 \limsup_n \frac{\pm(L_t^{x_n}-L_t^0)}{b_n}=\sqrt{2L_t^0}
 \quad\text{for both signs}.                                        \tag{1}
\]
In the transient case the statement includes \(t=\infty\), with total local times. In particular every fixed singleton is polar for the favourite-point set, from every start. This is the canonical point-regular class; it does not assert an analogue for irregular drift-crossing densities or lattice-based occupation counts.

## 1. The killed diagonal and dual hitting

Write \(r_q(x)\) for the \(q\)-resolvent density from zero, \(H_x\) for a hit of \(x\), and \(\widehat X=-X\) for the reflected Lévy process. The hypotheses here are precisely (A1) and (A2) in [Takeda–Yano, Local time penalizations with various clocks for Lévy processes, §2](https://arxiv.org/pdf/2203.08428#page=7). Their Lemmas 2.1–2.2, (2.1)–(2.2) give the continuous bounded resolvent, \(\int_{\mathbb R}\Re[(q+\psi(\xi))^{-1}]\,d\xi<\infty\), and the time-continuous canonical point local times. Their stronger assumption (A), absolute integrability of the complex resolvent transform, is **not** used. See also Bertoin, *Lévy Processes*, §II.5 and Chapter V.

For \(x,y\ne0\), the \(q\)-discounted killed point kernel is
\[
 g_q(x,y)=\mathbb E_x\int_0^{H_0} e^{-qt}\,dL_t^y
 =r_q(y-x)-\frac{r_q(-x)r_q(y)}{r_q(0)}.                            \tag{2}
\]
This follows from strong Markov at \(H_0\) and the hitting Laplace transform \(r_q(-x)/r_q(0)\), itself obtained by applying the same identity to \(L^0\). Since the dual has resolvent \(r_q(-x)\), (2) gives exact transposition, \(\widehat g_q(x,y)=g_q(y,x)\). The Markov split at \(H_y\) gives \(0\le g_q(x,y)\le g_q(y,y)\), and applying it to the dual gives \(g_q(x,y)\le g_q(x,x)\) as well.

Put \(a_q(x)=r_q(0)-r_q(x)\ge0\), using the hitting transform for the reflected start. Write \(\psi\) for the possibly complex Lévy exponent. Inverting only the even resolvent, whose Fourier transform is the integrable real part, gives
\[
 0\le g_q(x,x)=a_q(x)+a_q(-x)-\frac{a_q(x)a_q(-x)}{r_q(0)}
 \le S_q(x):=\frac1\pi\int_{\mathbb R}(1-\cos(x\xi))\,
           \Re\frac1{q+\psi(\xi)}\,d\xi .                           \tag{3}
\]
Here is a uniform \(q\in(0,1]\) domination. Lévy–Khintchine and Cauchy–Schwarz give
\[
 |\psi(\xi+\eta)-\psi(\xi)-\psi(\eta)|
 \le 2\sqrt{\Re\psi(\xi)\,\Re\psi(\eta)};
\]
the Gaussian bilinear term and the integral of
\((e^{i\xi z}-1)(e^{i\eta z}-1)\) are combined by Cauchy–Schwarz. If \(|\psi|\) stayed bounded along an unbounded separated sequence, it would stay uniformly bounded on the unit intervals about that sequence, contradicting integrability of the real resolvent at \(q=1\). Thus \(|\psi|\to\infty\) at infinity. A nonzero zero of \(\psi\) would give zeros at all its integer multiples by the same inequality, so none exists. Near zero, \(\Re\psi(\xi)\ge c\xi^2\), from either a nonzero Gaussian coefficient or a bounded jump annulus of positive Lévy measure. Consequently the integrand in (3), for \(|x|\le1\), is bounded by a constant near zero; on intermediate compact frequency sets use \(|q+\psi|\ge|\psi|\); and on \(\{|\psi|\ge1\}\) in the tail,
\[
 0\le\Re\frac1{q+\psi}
 \le\frac{1+\Re\psi}{|\psi|^2}\le4\Re\frac1{1+\psi}.
\]
Dominated convergence uniformly in \(0<q\le1\) gives \(\sup_{q\le1}S_q(x)\to0\) as \(x\to0\). For any fixed \(x\), the same majorant with constants depending on \(|x|\) makes the bound finite. Monotone convergence in the killed local-time integrals gives a finite transposed pair \(g,\widehat g\) at \(q=0\). Let \(v_x=g(x,x)\). It is positive for \(x\ne0\): the canonical \(x\)-clock starts immediately from \(x\), and \(H_0>0\) there by right continuity. We have proved
\[
 v_x\longrightarrow0,\qquad 0\le g(x,y)\le\min(v_x,v_y).             \tag{4}
\]
The transport step only uses the even resolvent, not existence of an individually renormalized nonsymmetric zero resolvent. For the recurrent setting a close prior even-covariance identity is [Eisenbaum (2003), §5 equation (7)](https://link.springer.com/content/pdf/10.1007/s00440-002-0245-z.pdf#page=10).

## 2. Finite and infinite excursions and a two-point overlap estimate

Let \(\mathsf n\) be Itô excursion measure away from 0, with excursion duration \(\zeta\). Let \(A_x\) be the total local time at \(x\ne0\) during an excursion; write \(A_x(ds)\) for its time measure within the excursion. Excursions are marked along the \(L^0\)-clock. Put \(\kappa=\lim_{q\downarrow0}1/r_q(0)=\mathsf n(\zeta=\infty)\) and \(U=L_\infty^0\). In the recurrent case \(\kappa=0,U=\infty\); otherwise \(U\) is the exponential first infinite-excursion mark, of rate \(\kappa\), independent of the full Poisson process of finite marks on \((0,\infty)\). The actual finite marks are its restriction before \(U\); one may extend it beyond \(U\) with independent marks. These are the standard Itô construction, inverse-clock formula and compensation identity; see [Takeda–Yano, §2.2, (2.2)–(2.5), Lemma 2.5](https://arxiv.org/pdf/2203.08428#page=9) and Bertoin §§IV.3–4. A fixed off-origin point time measure is the sum of its restrictions to excursions: it is carried by visits to that point, those visits are within excursions apart from their countably many endpoints (right continuity), and continuity in \(t\) gives no endpoint atoms.

Set \(h(x)=\mathbb P_x(H_0<\infty)\), \(\widehat h(x)=\widehat{\mathbb P}_x(H_0<\infty)\). Compensation, weighting the \(x\)-local time in each excursion by \(e^{-qs}\) relative to its start, gives
\[
 r_q(x)=r_q(0)\mathsf n\left[\int_0^\zeta e^{-qs}A_x(ds)\right],
 \qquad
 \mathsf n(A_x)=\widehat h(x).
\]
Indeed the predictable excursion-start factor is the discounted \(0\)-clock, of mean \(r_q(0)\); the second equality uses monotone convergence and \(r_q(x)/r_q(0)=\widehat{\mathbb E}_x e^{-qH_0}\). At a time charged by \(A_x(ds)\), the chance of returning to zero is \(h(x)\), by the excursion Markov property. More formally, integrate over deterministic levels of the inverse \(x\)-local time in the excursion and use strong Markov at each finite inverse time (then \(X=x\)); these inverse times are positive for positive levels. Thus with \(\mathsf n_f=\mathsf n(\cdot;\zeta<\infty)\),
\[
 f_x:=\mathsf n_f(A_x)=\widehat h(x)h(x)=1-\kappa v_x.              \tag{5}
\]
The last equality follows from (2) at \(x=y\) divided by \(r_q(0)\), then \(q\downarrow0\) and (4). In particular \(f_x>0\) near zero.

Under \(\mathbb P_x\) the \(x\)-local time before \(H_0\) is exponential of mean \(v_x\): for any positive clock level \(a\), on survival to its inverse \(x\)-local time the process is at \(x\), and strong Markov makes the remaining clock an independent copy. There is no zero atom (the clock starts immediately and \(H_0>0\)), and its finite mean is \(v_x\). The identical exponential law holds conditioned on reaching zero eventually when \(h(x)>0\): the conditional survival indicator at every such inverse time receives the same factor \(h(x)\), which cancels. Strong Markov inside an excursion at its first hit of \(x\) now gives
\[
 \mathsf n(H_x<\zeta)=\widehat h(x)/v_x,\qquad
 \mathsf n_f(H_x<\zeta)=f_x/v_x,                                    \tag{6}
\]
where the intra-excursion \(H_x\) means a visit to \(x\) before the excursion ends. Conditional on the latter, \(A_x\) is exponential of mean \(v_x\).

For distinct \(x,y\ne0\), split the \(x\)-local time of a \(y\)-hitting excursion before and after its first hit of \(y\). After that hit the expected contribution is \(\mathsf n(H_y<\zeta)g(y,x)\). Before it, apply strong Markov at the inverse \(x\)-local time as in (5), now requiring the inverse time strictly before \(H_y\wedge\zeta\). Multiply its \(\mathsf n\)-mass by the success probability \(\mathbb P_x(H_y<H_0)=g(x,y)/v_y\) and bound the whole pre-hit integral by \(\mathsf n(A_x)\). Equations (4), (6), and \(h,\widehat h\le1\) then give
\[
 \mathsf n_f(A_x;H_y<\zeta)\le\mathsf n(A_x;H_y<\zeta)
 \le \frac{g(x,y)+g(y,x)}{v_y}\le\frac{2v_x}{v_y}.                  \tag{7}
\]
The whole-\(\mathsf n\) bound is useful: it does not presume conditional independence of returns or an exchangeable excursion shape.

## 3. Sparse exclusive marks and the fixed-level envelopes

Choose distinct \(x_n\to0\) with \(\sigma_n=\sqrt{v_{x_n}}>0\), \(f_{x_n}>0\), and
\[
 \sigma_n\left(1+\sum_{j<n}v_{x_j}^{-1}\right)\le 2^{-n}.
\]
By (4) this is possible at each finite stage. Use \(b_n=\sigma_n\sqrt{2\log n}\), \(n\ge2\). Let \(B_x(u)\) be the sum of \(A_x\) over all finite excursions in the full Poisson process with marks at most \(u\). For fixed \(u>0\), \(B_{x_n}(u)\) is compound Poisson of intensity \(u f_{x_n}/v_{x_n}\) with exponential jumps of mean \(v_{x_n}\). Thus its mean is \(u f_{x_n}\), and its variance is \(2u f_{x_n}v_{x_n}\).

Here the usual Berry–Esseen error for its centered/standardized law is \(O_u(\sigma_n)\). Indeed write a Poisson sum of intensity \(\lambda\ge1\) as a sum of \(\lceil\lambda\rceil\) independent equal-intensity compound Poisson sums. After dividing a jump by its mean, each summand is a compound Poisson sum of unit exponentials with intensity in \([1/2,1]\); its variance is bounded away from zero and its third absolute central moment is uniformly bounded. Berry–Esseen gives \(O(\lambda^{-1/2})\). By (5), for \(W_n=(B_{x_n}(u)-u)/\sigma_n\), the mean correction is \(-u\kappa\sigma_n\), and the limiting variance is \(2u\).

Restrict the marks for coordinate \(n\) to those that hit \(x_n\) but hit none of \(x_2,\dots,x_{n-1}\); these are pairwise disjoint measurable mark classes. The corresponding normalized sums \(C_n\), still centered by \(u\) before division by \(\sigma_n\), are independent between \(n\). The difference \(D_n=W_n-C_n\) is nonnegative, and by (7)
\[
 \mathbb E D_n\le 2u\sigma_n\sum_{j<n}v_{x_j}^{-1}\le 2u\,2^{-n}.
\]
Thus \(D_n\to0\) a.s. and \(\sum_n\mathbb P(D_n\ge1)<\infty\). For any \(c>\sqrt{2u}\), Gaussian tails and the summable Berry–Esseen errors give a finite sum of \(\mathbb P(\pm W_n>c\sqrt{2\log n})\). For \(0<c<\sqrt{2u}\) the sum diverges even with threshold \(c\sqrt{2\log n}+1\), by comparison to a strictly intermediate Gaussian-tail exponent; the small mean and variance corrections do not change this. For the independent \(C_n\) the lower positive-tail estimate loses at most \(\mathbb P(D_n\ge1)\) and the shift \(+1\); the negative-tail estimate needs neither because \(C_n\le W_n\). The two Borel–Cantelli lemmas and \(D_n\to0\) therefore give, for both signs,
\[
 \limsup_n\frac{\pm(B_{x_n}(u)-u)}{b_n}=\sqrt{2u}\quad\text{a.s.}
                                                                         \tag{8}
\]

## 4. Every chronological time and the terminal excursion

The full finite-mark vector \(Y_u=(B_{x_n}(u)-u)_n\) is a càdlàg Lévy process in a countable product, each coordinate an ordinary compound Poisson plus linear drift. The simultaneous-time argument from the original companion applies verbatim; to recall it, Fubini gives (8) for a.e. \(u\) pathwise. If a right-level signed envelope differs from \(\sqrt{2u}\), the optional section theorem selects a stopping time \(\rho\) where it does with positive probability. Independent future increments have both normalized envelopes bounded by \(\sqrt{2v}\) for a.e. future length \(v\), by strong Markov and Fubini. The discrepancy at \(\rho\) would persist on a positive-length interval of sufficiently small future \(v\), a contradiction. A predictable section of any left-level bad set gives a predictable stopping time; there is no jump of \(Y\) there, contradicting the right-level result. All these assertions use only the natural filtration of \(Y\), before adjoining the independent infinite-mark process. Consequently (8) holds simultaneously at both left and right versions of every \(u>0\).

For \(L_t^0=u<U\) the local times at \(t\) lie coordinatewise between those at the left and right inverse times of \(u\), so their envelopes equal \(\sqrt{2u}\). The clock starts immediately at the regular starting point, hence \(u>0\) for every \(t>0\). In the transient case the last excursion begins at the finite left inverse time of \(U\), whose off-origin profile is \(B_x(U-)\). The actual future comes from the unique infinite mark, independent of the full finite marks. Its expected total contribution at \(x\), by (5) and the mark law \(\mathsf n(\cdot;\zeta=\infty)/\kappa\), is
\[
 \frac{\mathsf n(A_x;\zeta=\infty)}{\kappa}
 =\frac{\widehat h(x)(1-h(x))}{\kappa}\le v_x.
\]
Thus that excursion contributes only \(o(\sigma_n)\) at \(x_n\), simultaneously throughout it and at infinity, by Tonelli and \(\sum_n\sigma_n<\infty\). This proves (1) at all transient terminal times as well. Translation proves the polarity assertion from the queried point. From a different start use the strong Markov property on first hitting the point: its accumulated inherited local time is zero and the fixed nearby competitors' inherited local times are nonnegative. Before that hit (or if never hit), a positive occupation mass gives a strictly better point at all positive times.

## 5. Priority and exact comparison

[Eisenbaum–Khoshnevisan (2002), OP1.5](https://www.math.utah.edu/~davar/PPT/ARCHIVES/MVSITE.pdf#page=3) specifically asks the real **symmetric recurrent** case. Their Theorem 5.2 and [Li–Xiao–Yang, J. Theoret. Probab. 32 (2019), Theorem 1.4](https://bura.brunel.ac.uk/bitstream/2438/24551/3/FullText.pdf#page=4) concern additional symmetric small-scale conditions. Li–Xiao–Yang §6.1 discusses **symmetric transient** ultimate favourite points and proposes a different isomorphism tool for their escape/asymptotic location. That asymptotic location problem is not asserted here. For the present theorem, the extension to nonsymmetric and transient processes, the exclusive-mark estimate (7), and the exact fixed-start envelopes including at a terminal excursion are the contributions; basic duality, the resolvent and excursion identities, and the one-coordinate exponential law are inputs. A targeted search for asymmetric or transient singleton polarity did not locate the same conclusion.