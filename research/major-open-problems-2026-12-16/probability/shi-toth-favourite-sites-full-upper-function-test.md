# The full upper-function test for favourite sites of simple symmetric random walk

Research draft, 18 December 2026. Proposed proof, independently checked internally; not externally refereed. This is the companion to the Brownian favourite-location tail, not another statement of that tail.

Let \(S_n\) be simple symmetric random walk on \(\mathbb Z\) from zero, and \(F_n\) the set of sites having maximum visit count by time \(n\). For every deterministic nondecreasing sequence \(a_n>0\), write
\[
 I(a)=\sum_{n\ge1}\frac{1}{n a_n}\exp(-a_n^2/2).
\]
If \(I(a)<\infty\), almost surely **no** favourite site is at least \(\sqrt n a_n\) for all sufficiently large \(n\). If \(I(a)=\infty\), almost surely **every** favourite site is above \(\sqrt n a_n\) at infinitely many common \(n\). This resolves [Shi–Tóth 2000, §2.2, Question 2.2 and Conjecture 2.4, equation (2.4)](https://arxiv.org/pdf/math/0006173#page=5), with \(\nu=3\) from the companion solution of their Conjecture 2.3. In particular no choice of tie-breaking is needed. The result refines the previously known existence of a boundary eventually avoided by the favourite site but not by the walk itself (their Theorem C). The search for the literal later integral-test result, including recent favourite-site papers, found no exact match; logarithmic escape rates and extrema of the local-time height far from the origin are distinct.

## 1. Two Brownian bounds in forms adapted to time dependence

Use standard Brownian motion \(B\), with local time \(L_s(y)\) and \(M_s=\sup_y L_s(y)\). We first record strengthened forms of the estimates in the companion *The sharp upper tail of the Brownian favourite location: exponent three*, §§1–3.

**Maximal upper bound.** For \(T>0,\ x\) sufficiently large, and \(0\le e x/\sqrt T\le1\),
\[
 \mathbb P\{\exists s\le T,\ y\ge x\sqrt T:\ 0<L_s(y),\
                                  L_s(y)\ge M_s-e\}
 \le C x^{-3}e^{-x^2/2}.
 \tag{1}
\]
It is enough to use the same stopped proof as for the deterministic horizon: scale space by \(x/\sqrt T\), time by \(x^2/T\), and hence local time by \(x/\sqrt T\). In the scaled horizon \(t=x^2\), first hit \(t\) before the alleged near-favourite observation, since the site \(y\ge t\) already has positive local time. The original Brownian continuation, up to the final horizon \(t\), must have produced a local time at least \(M_{\mathrm{half}}-1\); here \(M_{\mathrm{half}}\) is the maximum of the past up to the first hit of \(t/2\). This implication uses only monotonicity of local times in their time argument, so it holds for an observation at any time before the final horizon. Under the stopped drift-\(+1\) transform the weight is \(e^{-t/2}e^{-r/2}\) where \(r=t-\tau_t\). Conditional on the first half, the remaining crossing has a density bounded by \(C/\sqrt t\) as in the companion (7). Integrating the ordinary continuation over \(e^{-r/2}dr\) turns it into the independent rate-\(1/2\) exponential experiment. The companion (5) bounds its maximum's upper tail at \((M_{\mathrm{half}}-1)_+\) by \(C(1+M_{\mathrm{half}})e^{-M_{\mathrm{half}}}\), and (6) bounds this expectation by \(C/t\). This gives (1). It also bounds the usual favourite maximum at a fixed \(T\), with \(e=0\).

**A witness with controlled endpoint.** For \(a\) larger than an absolute constant, \(T>0\), put \(b=a+2/a\), \(y=b\sqrt T\). Define \(A(T,a)\) as the event that all three following conditions hold:
\[
 \begin{split}
 &\text{some }z\in[y+\sqrt T/b,\ y+2\sqrt T/b]\text{ has }
       L_T(z)\ge \sup_{v\le y}L_T(v)+\sqrt T/b,\\
 &B_T\in[y,y+3\sqrt T/b],\qquad
     \max_{s\le T}B_s\le 2y .
 \end{split}
 \tag{2}
\]
There are absolute constants bounding the probability of (2) below and above by positive multiples of
\[
 p(a)=a^{-3}e^{-a^2/2}.
 \tag{3}
\]
The upper bound follows from (1) at the level \(y\). For the lower bound scale with \(b/\sqrt T\) and \(t=b^2\). Apply the lower proof of the companion at this horizon, with \(m=\log t+\log\log t+C_*\). The good past has maximum at most \(m-1\); on the last \(g=2\log(m+2)\) spatial units before the hit it is at most \(m/6\), with uniform subprobability hitting density at least \(c/\sqrt t\) for \(t-m^2\le\tau_t\le t\). The ordinary post-hit exponential experiment has some local time at \(u\in[1,2]\) at least \(m\), all left-side local times at most \(2m/3\), none below \(-g\), and duration at most \(m^2\). Add one condition to this experiment: its final position is in \([0,3]\). This keeps probability at least \(c m e^{-m}\) by the same second-moment proof: for each \(u\in[1,2]\), conditional on \(L_E(u)\ge m\), after the inverse local time \(m\) the fresh exponential residual Brownian motion from \(u\) ends in \([0,3]\) with a uniform positive probability (its translated density is \(\frac12e^{-|v-u|}\)). The other three conditional constraints fail with probability \(o(1)\) uniformly in \(u\), as proved in the companion. Thus the expected Lebesgue measure of good high points is still bounded below by \(c e^{-m}\), and the unchanged two-point second moment is at most \(C e^{-m}/m\). Also require the post-hit running maximum to be at most \(t\) above its own starting point. Its failure probability is \(e^{-t}\) in the exponential experiment by the Brownian first-hit Laplace transform, negligible against \(m e^{-m}\). After the original first hit, the good past plus this experiment produce a local-time gap at least one over all points on or left of \(t\) (since \(5m/6\le m-1\) for large \(m\)). The endpoint and running maximum conditions in (2) hold after rescaling. Integrating with the same \(e^{-t/2}e^{-r/2}\) stopped-change weight against the lower hitting density proves
\( \mathbb P(A(T,a))\ge c b^{-3}e^{-b^2/2}\asymp p(a)\).

## 2. Uniform transfer to the walk

Use a coupling of the walk and Brownian motion with
\[
 \sup_{z\in\mathbb Z}|\xi(n,z)-L_n(z)|=o(n^{1/4+\epsilon})\quad\text{a.s.}
 \tag{4}
\]
for every \(\epsilon>0\), where \(\xi(n,z)\) is the walk's local time. This is the Révész strong approximation in [Shi–Tóth §3.5, (3.3)](https://arxiv.org/pdf/math/0006173#page=8), with a harmless possible difference of one visit at time zero. Fix \(0<\epsilon<1/8\). We also have almost surely
\[
 \sup_{v\in\mathbb R}|L_n(v)-L_n(\lfloor v\rfloor)|=O(n^{1/4+\epsilon}),
 \qquad \sup_v(L_{n+1}(v)-L_n(v))=O(\log(n+2)).
 \tag{5}
\]
Here are direct checks for these ancillary bounds. The distribution of the last supremum in (5) is that of \(M_1\), by independent increments and spatial translation; this variable has an exponential upper tail by the companion (5) at the independent exponential time, since \(E\ge1\) with probability \(e^{-1/2}\). Brownian scaling gives \(M_n\le n^{1/2+\epsilon}\) eventually a.s., by the same tail and Borel–Cantelli. The Brownian range through time \(n\) is within \([-n,n]\) eventually by the reflection principle. On \([-n-1,n+1]\), for every adjacent dyadic pair \(u,v\) at distance \(2^{-j}\), Tanaka's formula expresses \(L_n(u)-L_n(v)\) as a deterministic-in-size term of modulus at most \(2\cdot2^{-j}\) and a continuous martingale with bracket at most \(4 M_n 2^{-j}\). The exponential martingale bound gives
\[
 \mathbb P\left(
   |{\cal M}_n|>n^{1/4+\epsilon}2^{-j/4},\
   \langle{\cal M}\rangle_n\le4 n^{1/2+\epsilon} 2^{-j}\right)
 \le 2\exp(-c n^\epsilon 2^{j/2}).
\]
The sum over \(O(n 2^j)\) pairs at each \(n,j\) is finite. Telescoping each \(v\) along its dyadic approximations from \(\lfloor v\rfloor\), then using continuity, proves the first bound of (5). Outside the expanded range both local times are zero. The estimates above give deterministic constants on an almost surely eventual event.

It follows that for all sufficiently large \(n\), every walk favourite \(z\) satisfies \(L_n(z)\ge M_n-C n^{1/4+\epsilon}\), by (4) and by taking an integer near a Brownian maximizer in (5). Also \(L_n(z)>0\) eventually: e.g. the Brownian range is at most \(2n^{1/2+\epsilon}\) eventually by the reflection principle, hence \(M_n\ge \frac12 n^{1/2-\epsilon}\) by occupation, which dominates the error. Conversely, suppose at some large real \(T\), \(n=\lfloor T\rfloor\), there is a Brownian \(z\) at least \(\sqrt T a_n+ c\sqrt T/a_n\) with
\[
 L_T(z)\ge \sup_{v\le \sqrt T a_n}L_T(v)+c\sqrt T/a_n
 \tag{6}
\]
for a fixed \(c>0\), and \(a_n=O(\sqrt{\log\log(n+3)})\). The integer \(\lfloor z\rfloor\) is above \(\sqrt n a_n\) for large \(n\). Its walk local time, by (4)–(5) and the time-\([n,T]\) increment bound, strictly exceeds every walk local time at an integer \(v\le \sqrt n a_n\), because the gap \(c\sqrt T/a_n\) dominates \(O(n^{1/4+\epsilon})\). Thus all walk favourites are above the required boundary at that \(n\).

## 3. Convergence

The series \(I(a)\) is equivalent for finiteness to \(\int_0^\infty a_{\lfloor e^s\rfloor}^{-1}e^{-a_{\lfloor e^s\rfloor}^2/2}\,ds\), by the lengths \(\log(1+1/n)\asymp1/n\). Write \(J_k=\{s:k\le a_{\lfloor e^s\rfloor}^2<k+1\}\), an interval or empty set by monotonicity, and \(\ell_k=|J_k|\). When \(I(a)<\infty\), \(a_n\to\infty\); in particular for large \(n\) only large \(k\) matter. The equivalent series is \(\sum_k \ell_k k^{-1/2}e^{-k/2}\) after omitting small \(k\).

Partition each \(J_k\) into at most \(k\ell_k+1\) subintervals of length at most \(1/k\) (rounding by one is immaterial). A subinterval starting at \(\sigma\) has horizon \(T=e^{\sigma+1/k}\). A walk favourite at \(n\) with \(\log n\) in this subinterval and \(z\ge a_n\sqrt n\) lies above \(\sqrt{k}e^{\sigma/2}=x\sqrt T\) with \(x=\sqrt{k}e^{-1/(2k)}\). We may restrict to times \(a_n\le n^{1/8}\), since Hoeffding's maximal inequality and Borel–Cantelli rule out \( \max_{j\le n}S_j\ge n^{5/8}\) at all large \(n\). Ignore cells with no eligible integer \(n\). Otherwise \(x\le T^{1/8}\). The approximation in §2 and (1) with \(e=C T^{1/4+\epsilon}\) apply for all large \(T\), since \(ex/\sqrt T\le C T^{-1/8+\epsilon}\le1\). The resulting Brownian probability per cell is at most \(C k^{-3/2}e^{-k/2}\); the gap \(k-x^2\) is bounded. The sum of these probabilities is bounded by
\[
 C\sum_k(\ell_k k^{-1/2}+k^{-3/2})e^{-k/2}<\infty .
\]
Borel–Cantelli, (4)–(5), and the discarded large-threshold times prove the first claim.

## 4. Divergence: logarithmic time mesh and two-time estimates

It suffices to prove divergence with \(a_n\) larger than a fixed large \(A_0\) and \(a_n\le c_n=\sqrt{4\log\log(n+e^e)}\) eventually. In fact replace the sequence by \(\min(\max(a_n,A_0),c_n)\), which is nondecreasing and preserves divergence (if the lower truncation acts indefinitely the original sequence is bounded, and the truncated series still diverges). If the original threshold exceeds \(c_n\), an exceedance of the truncated threshold at such a time can occur only finitely often by the already proved convergence half at \(c_n\). At all other times the new threshold dominates the original one. Initial finite exceptions do not matter.

In each nonempty \(J_k\) discard its first \(D_k=10\log(k+2)\) units of logarithmic time (discard the whole interval if shorter), then take a mesh of spacing \(1/k\) inside the remainder. Endpoints can be excluded. Denote the resulting times \(s_i\) in increasing order, set \(T_i=e^{s_i}\), \(n_i=\lfloor T_i\rfloor\), \(\tilde a_i=a_{n_i}\), and let \(k_i\) be the corresponding \(k\). The capped growth implies distinct \(n_i\) eventually, since the observation time mesh within each group has ordinary spacings at least \(T_i/k_i\to\infty\); cross-group spacings are larger. The integral comparison in §3 gives
\[
 \sum_i p(\tilde a_i)=\infty .
 \tag{7}
\]
Indeed each unit of logarithmic time in \(J_k\) contributes comparable to \(k^{-1/2}e^{-k/2}\), and has \(k\) samples per unit with weight comparable to \(k^{-3/2}e^{-k/2}\). Group truncations and mesh rounding lose in total at most \(C\sum_k(D_k+1/k) k^{-1/2}e^{-k/2}<\infty\). The same reasoning applies if some group has infinite length. For different groups \(i<j\) we have \(s_j-s_i\ge D_{k_j}\).

Consider \(A_i=A(T_i,\tilde a_i)\) of (2), and abbreviate \(b_i=\tilde a_i+2/\tilde a_i\), \(y_i=b_i\sqrt{T_i}\). The function \(a+2/a\) is increasing on this range, so \(b_j\ge b_i\) for \(i<j\).

**Near pairs.** For fixed \(i\), consider \(j>i\) in the same group \(k\) with log separation \(s=s_j-s_i<D_k\). On \(A_i\), \(B_{T_i}\le (b_i+3/b_i)\sqrt{T_i}\); \(A_j\) requires \(B_{T_j}\ge b_j\sqrt{T_j}\). Conditional on \(\mathcal F_{T_i}\), independent Brownian increments therefore give the Gaussian tail at normalized threshold at least
\[
 \frac{\sqrt{k}(1-e^{-s/2})-3/\sqrt{k}}{\sqrt{1-e^{-s}}}.
\]
For \(s\le1\) and \(ks\) larger than an absolute constant this is at least \(c\sqrt{ks}\), using \(1-e^{-s/2}\ge c's\) and \(1-e^{-s}\le s\); for the remaining \(O(1)\) immediate neighbors use bound one. For \(1<s<D_k\) the threshold is at least \(c\sqrt k\) once \(A_0\) is large, and there are \(O(k\log(k+2))\) such neighbors. Summing \(e^{-c ks}\) along the mesh and \(O(k\log(k+2))e^{-ck}\) over the second range gives
\[
 \sum_{j\ \mathrm{near}\ i}\mathbb P(A_i\cap A_j)\le C\,\mathbb P(A_i).
 \tag{8}
\]

**Far pairs.** Every other \(i<j\) has \(s=s_j-s_i\ge D_{k_j}\), either by the within-group definition or by the discarded first group margin. On \(A_i\) the entire preceding Brownian maximum is at most \(2b_i\sqrt{T_i}\), hence
\[
 T_j^{-1/2}\max_{u\le T_i}B_u
 \le 2b_j e^{-s/2}\le C/b_j < b_j.
\]
The old path therefore supplies no local time to any point strictly above \(y_j\). If \(A_j\) then occurs, at least one full-path favourite lies strictly above \(y_j\), because the first condition in (2) strictly beats all left sites. Such a point remains a favourite of the future segment alone: all local-time scores only decrease when removing the old segment, and its score itself is unchanged. The normalized boundary for that independent future segment is
\[
 d_{ij}=\frac{y_j-B_{T_i}}{\sqrt{T_j-T_i}}\ge b_j-C/b_j .
\]
The ordinary fixed-time upper bound of §1 for that future Brownian motion then gives
\[
 \mathbb P(A_i\cap A_j)\le C\,\mathbb P(A_i)\,p(\tilde a_j).
 \tag{9}
\]
Here \( (b_j-C/b_j)^{-3}\exp(-(b_j-C/b_j)^2/2)\le C' p(\tilde a_j)\) for sufficiently large \(A_0\). There is no assumption that the short log-time trials are independent.

On any long finite range of indices, write \(H=\sum_i p(\tilde a_i)\) over the range. The mean of the count \(\sum_i\mathbf1_{A_i}\) is at least \(c H\) by (3), and its second moment is at most \(C(H+H^2)\) by (8), (9), and the corresponding single-event upper bound. Cauchy–Schwarz thus lower bounds the probability of at least one success by an absolute positive constant whenever \(H\ge1\). Taking arbitrary tails and then the limsup, (7) gives \(\mathbb P(A_i\text{ i.o.})\ge c_0>0\).

To upgrade to probability one for the robust witness property (6), fix any deterministic integer time \(s_0\) of the Brownian motion and condition on its entire past there. Apply the preceding second-moment proof to the independent future Brownian motion \(B_{s_0+\cdot}-B_{s_0}\), at the new deterministic horizons \(T_i'=T_i-s_0\) with the same \(\tilde a_i\) and group labels. Discard finitely many \(T_i\le2s_0\). The new logarithmic separations between two times are between the old separation and twice it (differentiate \(\log(e^s-s_0)\) for \(e^s>2s_0\)). Thus all far separations still meet the required bound, and the near sums in (8) remain bounded since their logarithmic spacings can only increase. Probabilities in (3) are uniform in the horizon. Consequently the future has successes infinitely often with conditional probability at least the same absolute \(c_0\). When added to any realized fixed prefix, these successes eventually give (6) with some absolute \(c>0\): the past's entire local time is bounded by \(M_{s_0}<\infty\); the starting-position offset \(B_{s_0}\) and horizon correction \(O(\tilde a_i s_0/\sqrt{T_i})\) are both \(o(\sqrt{T_i}/\tilde a_i)\). In particular
\[
 B_{s_0}+b_i\sqrt{T_i-s_0}
 \ge \tilde a_i\sqrt{T_i}+\sqrt{T_i}/\tilde a_i
\]
eventually, using \(b_i-\tilde a_i=2/\tilde a_i\). The future witness gap \(\sqrt{T_i-s_0}/b_i\) dominates the fixed prior maximum, so it gives (6) over all points to the left of \(\tilde a_i\sqrt{T_i}\). Let \(\mathcal E\) be the event that this robust witness (with, say, \(c=1/4\)) occurs at infinitely many of the deterministic horizons \(T_i\). It is measurable on the full Brownian path (the quenched maxima of the continuous profiles can be tested on compact intervals and rational grids). We have \(\mathbb P(\mathcal E\mid\mathcal F_{s_0})\ge c_0\) for each integer \(s_0\). Martingale convergence to \(\mathbf1_{\mathcal E}\) then gives \(\mathbb P(\mathcal E)=1\).

Finally apply the converse transfer in §2 at each of these infinitely many \(T_i\), with \(n_i=\lfloor T_i\rfloor\) and \(\tilde a_i=a_{n_i}\) for the capped sequence. All walk favourites satisfy the strict inequality at the same infinitely many \(n_i\). The preliminary cap reduction restores the original sequence. This proves the divergent implication and completes the two-sided test.
