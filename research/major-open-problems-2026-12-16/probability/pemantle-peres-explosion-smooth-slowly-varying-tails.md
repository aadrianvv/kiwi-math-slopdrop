# Explosion for smooth slowly varying lower tails: the logarithmic-slope correction

*Companion to [the Pemantle–Peres explosion criterion](pemantle-peres-explosion-double-convexification.md). Independently checked; no external peer review. This treats arbitrary spherical growth for the stated smooth slowly varying laws.*

For a rooted spherically symmetric tree, let each level-\((i-1)\) vertex have \(f_i\) children, where the \(f_i\) are arbitrary positive integers. Give the edges independent, identically distributed finite nonnegative lengths \(X\) with distribution function \(G\). Write \(M_n\) for the least weight of a root-to-level-\(n\) path. Explosion means that some infinite ray has finite total weight. Since the tree is locally finite and the weights are nonnegative, this is equivalent to \(\sup_n M_n<\infty\), by applying König's lemma to bounded-weight prefixes. It is a tail event: altering a finite set of edge lengths changes every path weight by at most the sum of the absolute changes.

Write \(H(n)=\sum_{i\le n}\log f_i=\log|T_n|\), with \(H(0)=0\), and let \(\widetilde H\) be its lower convex envelope. The convexified degrees \(q_i=\exp(\widetilde H(i)-\widetilde H(i-1))\) are nondecreasing real numbers and are not rounded.

**Theorem.** Suppose that eventually
\[
 G(e^{-t})=e^{-A(t)},\qquad A(t)\longrightarrow\infty,
\]
where \(A\) is \(C^1\), \(\varepsilon(t)=A'(t)>0\) is regularly varying at infinity, and \(\varepsilon(t)\to0\). If \(q_i\) is bounded there is no explosion. Otherwise, for all sufficiently large \(i\) let \(t_i=A^{-1}(\log q_i)\), \(a_i=e^{-t_i}=G^{-1}(1/q_i)\), and \(b_i=a_i\varepsilon(t_i)\). The tree explodes almost surely if and only if \(\sum_i b_i<\infty\). In the divergent case, with \(B_n^*=\sum_{i\le n}b_i\) (omit finitely many undefined terms),
\[
 e^{\gamma_E-1}\ \le\ \limsup_{n\to\infty}\frac{M_n}{B_n^*}\ \le\ 1
 \qquad\text{almost surely}.
\tag{1}
\]
Here \(\gamma_E\) is Euler's constant. The same lower bound holds for the limit inferior along all envelope contact levels, and in particular along all levels for nondecreasing \(f_i\). No optimality claim is made for either comparison constant.

The factor \(\varepsilon(t_i)\) cannot be discarded in a necessary criterion throughout this class. For each such law in the nondecreasing-degree setting \(q_i=f_i\), \(\sum a_i<\infty\) suffices for explosion, but there is a nondecreasing integer sequence giving explosion with \(\sum a_i=\infty\). To see this, choose increasing integers \(d_j\) with \(t(d_j)=A^{-1}(\log d_j)\) in the defining tail and \(\varepsilon(t(d_j))\le2^{-j}\); repeat each \(d_j\) for \(\lceil e^{t(d_j)}\rceil\) consecutive levels. Each block contributes at least one to \(\sum a_i\), and at most \(2\cdot2^{-j}\) to \(\sum b_i\). For \(A(t)=\gamma\log t\), \(\gamma>0\), the criterion uses \(b_i=\gamma f_i^{-1/\gamma}e^{-f_i^{1/\gamma}}\); for \(A(t)=t^\alpha\), \(0<\alpha<1\), it uses \(b_i=\alpha(\log f_i)^{(\alpha-1)/\alpha}e^{-(\log f_i)^{1/\alpha}}\).

## 1. One-edge asymptotics

The uniform convergence theorem for regular variation gives \(\varepsilon(t+h)/\varepsilon(t)\to1\) for fixed \(h\) and a uniform bound \(C\) for that ratio whenever \(t+h\in[t/2,3t/2]\), for all large \(t\). Potter bounds give \(\varepsilon(t)\ge c t^{-K}\) for some finite \(K\). For \(a=e^{-t}\), \(d=e^{A(t)}\) and fixed \(s>0\), integration against an independent \(Y\sim\operatorname{Exp}(s)\) gives
\[
 d\,\mathbb E e^{-sX/a}
 =\mathbb E\frac{G(aY)}{G(a)}
 =1-(\gamma_E+\log s)\varepsilon(t)+o(\varepsilon(t)).
\tag{2}
\]
Indeed, for each fixed \(y>0\), the scaled difference \([G(ay)/G(a)-1]/\varepsilon(t)\) tends to \(\log y\). For \(|\log y|\le t/2\), the logarithm of the ratio is \(A(t)-A(t-\log y)\), of magnitude at most \(C\varepsilon(t)|\log y|\). When \(y\le1\) the scaled difference is bounded in absolute value by \(C|\log y|\); when \(y\ge1\) it is bounded by \(C\log y\,y^C\), since \(\varepsilon(t)\le1\) eventually. Both bounds are integrable against the exponential law. On \(0<y<e^{-t/2}\) the scaled difference is at most \(1/\varepsilon(t)\); the region has probability \(O(e^{-t/2})\). On \(y>e^{t/2}\) it is at most \((e^{A(t)}+1)/\varepsilon(t)\), which is negligible after multiplication by the exponential tail, since \(A(t)=O(t)\). This proves (2) using \(\mathbb E\log Y=-\gamma_E-\log s\).

The mean conditional on an edge passing a short threshold is
\[
 \mu(u):=\mathbb E[X\mid X\le e^{-u}]
 =e^{-u}\int_0^\infty e^{-r}\bigl[1-e^{-(A(u+r)-A(u))}\bigr]\,dr
 \ \sim\ e^{-u}\varepsilon(u).
\tag{3}
\]
The equality follows by integrating the conditional survival function over \([0,e^{-u}]\) and setting \(x=e^{-u-r}\). For each fixed \(r\), the integrand in brackets divided by \(\varepsilon(u)\) tends to \(r\); for \(0\le r\le u/2\) it is bounded by \(Cr\). For \(r>u/2\) the integral is at most \(e^{-u/2}/\varepsilon(u)=o(1)\) after scaling. The limiting integral of \(re^{-r}\) is one.

## 2. Growth contacts and the weighted path martingale

The function \(H\) is nonnegative, so \(\widetilde H(0)=0\) and its slopes on consecutive unit intervals are nonnegative. If \(H(n)/n\) is bounded along an unbounded subsequence, so are the slopes of its convex minorant: the minorant's average slopes are nondecreasing and dominate each earlier unit slope on taking the limit. Conversely, if \(H(n)/n\to\infty\), construct the envelope by starting with contact \(n_0=0\) and taking \(n_{j+1}\) to be the last minimizer of
\[
   \frac{H(m)-H(n_j)}{m-n_j},\qquad m>n_j,\quad m\text{ integer}.
\]
A minimum exists at a finite level by superlinearity. The successive minimum slopes increase, because a later slope at most as small would contradict the choice of the last minimizer at the preceding step. The connecting line segments lie below \(H\) at all intermediate integers. Every convex minorant is also below each of these segments (its endpoint values are at most the two contact heights), so these segments are exactly \(\widetilde H\). Its slopes tend to infinity, since otherwise \(H(n_j)/n_j\) would be bounded at these contacts. Thus bounded \(q_i\) is equivalent to an unbounded subsequence of bounded \(H(n)/n\); unbounded \(q_i\) gives the contact construction just described.

In the bounded case, write \(|T_{n_j}|\le C^{n_j}\) on such a subsequence and choose fixed \(\lambda>0\) with \(C\mathbb E e^{-\lambda X}<1\), possible since \(G(0)=0\). For fixed \(t\), \(\mathbb P(M_{n_j}\le t)\le e^{\lambda t}[C\mathbb E e^{-\lambda X}]^{n_j}\) by the union bound. Summing and taking integer \(t\) proves nonexplosion. In the rest of the proof \(q_i\to\infty\).

Set \(s=e^{1-\gamma_E}\) and \(\lambda_i=s/a_i\) for all sufficiently large \(i\). Use one common positive \(\lambda_i\) equal to the first of these late values at the finitely many earlier levels; thus the entire sequence \(\lambda_i\) is nondecreasing. Put \(L_i=\mathbb E e^{-\lambda_i X}\), \(\phi_i=-\log(f_i L_i)\), and \(\psi_i=-\log(q_i L_i)\) at **every** level, including the early ones. Relative to the full edge filtration up to level \(n\),
\[
 Z_n=\exp\!\left(\sum_{i=1}^n\phi_i\right)
     \sum_{|v|=n}\exp\!\left(-\sum_{i=1}^n\lambda_i X(v_i)\right)
\]
is a nonnegative mean-one martingale with \(Z_0=1\): a new generation has conditional multiplier \(f_i L_i e^{\phi_i}=1\). Here \(X(v_i)\) is the edge length into the level-\(i\) ancestor of \(v\). In particular \(K=\sup_n Z_n<\infty\) almost surely. Because each summand is nonnegative, simultaneously for every prefix \(v\) at depth \(j\),
\[
 S_j^*(v):=\sum_{i\le j}\lambda_i X(v_i)\ \ge\ \sum_{i\le j}\phi_i-\log K.
\]
At every contact \(j\) the sum of \(\phi_i\) through \(j\) equals the sum of \(\psi_i\), because \(H(j)=\widetilde H(j)\). Abel summation along any path to a **contact** level \(n\) uses the coefficients \(\lambda_n^{-1}\) and \(\lambda_j^{-1}-\lambda_{j+1}^{-1}\ge0\), whose sum is \(\lambda_1^{-1}\). The latter coefficients vanish off contact depths: \(q_i\), hence the late \(\lambda_i\), is constant along each affine envelope segment, and the early assignments do not introduce a jump either. Therefore at these \(n\),
\[
 M_n\ \ge\ \sum_{i\le n}\frac{\psi_i}{\lambda_i}-\frac{\log K}{\lambda_1}.
\tag{4}
\]
By (2), \(\psi_i=(1+o(1))\varepsilon(t_i)\); hence \(\psi_i/\lambda_i\sim b_i/s\). If \(\sum_i b_i=\infty\), (4) proves nonexplosion and the claimed lower bound along contacts. When \(f_i\) is nondecreasing, \(H=\widetilde H\) and every integer is a contact, whether or not chosen by the last-minimizer procedure. There is no separate summability hypothesis for the martingale or its perturbations.

## 3. Upper bound: retained rays and the conditional strong law

Fix \(\delta>0\). For all sufficiently large \(i\) set
\[
 u_i=\min\{t_i-\delta,\ 2\log(i+1)\},\qquad r_i=e^{-u_i}.
\]
At the finitely many earlier levels choose any finite positive thresholds \(r_i\) with \(G(r_i)>0\). Retain the edges of level \(i\) with \(X\le r_i\). Both arguments defining \(u_i\) tend to infinity, and \(t_i\ge u_i+\delta\). Let \(m_i=f_iG(r_i)\) be the actual mean retained offspring and \(\widetilde m_i=q_iG(r_i)\) its convexified counterpart. Eventually
\[
 \log\widetilde m_i=A(t_i)-A(u_i)
       \ge\int_{u_i}^{u_i+\delta}\varepsilon(y)\,dy
       \ge c_\delta\varepsilon(u_i)
       \ge c_\delta'(\log(i+1))^{-K}.
\]
The actual expected population \(P_n=\prod_{i=1}^n m_i=\exp(H(n))\prod_{i=1}^nG(r_i)\) is at least \(\exp(\widetilde H(n))\prod_{i=1}^nG(r_i)=\prod_{i=1}^n\widetilde m_i\), so \(\sum_n P_n^{-1}<\infty\), irrespective of whether some individual actual means are below one. For completeness, if \(N_n\) counts retained connected vertices at level \(n\), then \(N_n/P_n\) is a mean-one martingale; the second-moment increment at level \(i\) is \(\operatorname{Var}(\mathrm{Bin}(f_i,G(r_i)))/(m_i^2P_{i-1})\le1/P_i\). Cauchy–Schwarz bounds \(\mathbb P(N_n>0)\) away from zero uniformly in \(n\). The events are decreasing, so there is an infinite retained ray with positive probability.

On retention survival, select the lexicographically first infinite retained ray, using edge indicators only. A child admits such a continuation precisely when there are connected retained descendants at every finite depth, so the selection is measurable. Given the entire indicator field, the independent edge laws condition coordinatewise; this follows first on finite-coordinate cylinder functions and then by a monotone class. In particular, conditional on the indicators and on survival, the selected edge lengths \(Y_i\) are independent with the respective laws \(X\mid X\le r_i\). The conditional means \(\mu_i\) are deterministic: only level \(i\) enters their definition, not the particular selected vertex. At indices \(u_i=t_i-\delta\), (3) gives \(\mu_i\sim e^\delta b_i\). At the other indices, \(\mu_i\le(i+1)^{-2}\) and \(b_i\le e^{-\delta}(i+1)^{-2}\) for all sufficiently large \(i\). Thus if \(\sum b_i<\infty\), the expected total length of this ray conditional on the indicators is finite on survival. It follows that explosion has positive probability and hence probability one.

If \(\sum b_i=\infty\), write \(B_i=1+\sum_{j\le i}\mu_j\), so \(B_n\sim e^\delta B_n^*\). Eventually \(r_i\le1\), giving conditional variance \(\operatorname{Var}(Y_i)\le\mu_i\). The finitely many early variables are bounded as well. Since
\[
 \sum_i\frac{\mu_i}{B_i^2}
 \le \sum_i\int_{B_{i-1}}^{B_i}x^{-2}\,dx\le1,
\]
the independent centered series \(\sum_i(Y_i-\mu_i)/B_i\) converges almost surely under the conditional law. Kronecker's lemma gives \(\sum_{i\le n}Y_i/B_n\to1\), where the division by \(B_n\) is on the full partial sum. Therefore \(\limsup M_n/B_n^*\le e^\delta\) with positive probability. Since changing finitely many weights changes each \(M_n\) by a uniformly finite additive amount and \(B_n^*\to\infty\), this inequality is itself a tail event. Its probability is one. Taking a countable sequence \(\delta\downarrow0\) proves the last bound of (1).

## Scope and primary literature

Pemantle–Peres, [*Domination between trees and application to an explosion problem* (1994), p. 193](https://arxiv.org/pdf/math/0404044#page=20), pose the original comparison; Amini–Devroye–Griffiths–Olver, [*Explosion and linear transit times in infinite trees* (published 2017), Definition 1.4 and Question 1.5, Theorems 1.7 and 1.9](https://arxiv.org/pdf/1411.4426#page=5), explicitly ask for which \(G\) raw quantile summability is equivalent to explosion for all nondecreasing integer growth sequences. In this annex \(G(cx)/G(x)\to1\) as \(x\downarrow0\) for every fixed \(c>0\), by \(A'(t)\to0\) and the mean value theorem. Thus neither the controlled-near-zero positive theorem nor the unequal-ratio hypotheses of their explosive-but-not-small theorem apply. Their Proposition 1.8 shows the qualitative failure in a different construction; it does not yield the slope-corrected criterion above. The proof here treats only the stated smooth slow class. For arbitrary growth, the coefficients use the real slopes of the lower growth envelope, but the path martingale and retained-ray population use the actual integer degrees. This avoids any assumption that replacing a real \(q_i\) by its floor changes the raw quantile negligibly. The related lower-controlled/doubly convexified result is a separate weight-law theorem.

