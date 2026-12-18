# Online uniform tree sampling with regularly varying offspring: the exact Lévy window

This extends the [log-lookahead theorem](lyons-pemantle-peres-uniform-tree-log-lookahead.md) and [Gaussian critical profile](lyons-pemantle-peres-uniform-tree-critical-optimal-profile.md) for the precise online information model motivated by [Lyons–Pemantle–Peres (1997), Question 3.6](https://rdlyons.pages.iu.edu/pdf/opentree7.pdf#page=10). At depth \(j\) the sampler sees at most the tree through global depth \(\min(n,j+r+1)\), then chooses its next edge irreversibly. The target is uniform \(U_{T,n}\) on generation \(n\). The metric is expected conditional total variation over the random tree, and policies may be history-dependent and nonstationary. We do not address unrestricted queries or backtracking.

**Theorem.** Let the leafless offspring law \(Z\ge1\) have mean \(m>1\) and regularly varying tail \(\mathbb P(Z>x)=x^{-\alpha}\ell(x)\), with \(1<\alpha<2\) and slowly varying \(\ell\). Put
\[
 d(x)=x\,\mathbb P(Z>mx),\qquad
 C_\alpha=\mathbb E_{\rm GW} W^{\,2-\alpha},
 \quad W=\lim_{j\to\infty} Z_j/m^j ,
\]
where \(Z_j\) is the population in generation \(j\). The optimal expected error tends to 0 if \(n d(m^r)\to0\) and to 1 if \(n d(m^r)\to\infty\). Thus the leading threshold is \(r=(1/(\alpha-1)+o(1))\log_m n\), with the exact slowly varying calibration \(n d(m^r)\).

If \(n d(m^r)\to\tau\in(0,\infty)\), put \(\lambda=\tau C_\alpha\). With \(\nu(dy)=\alpha y^{-\alpha-1}dy\) on \(y>0\), define \(X_c^\pm\) for \(c>0\) by
\[
 \mathbb E e^{itX_c^\pm}=e^{c\,\Psi_\pm(t)},\qquad
 \Psi_\pm(t)=\int_0^\infty\!\left((1+y)^{a_\pm+it}-1-(a_\pm+it)y\right)\nu(dy),
 \quad a_-=0,\ a_+=1 .
 \tag{1}
\]
Then the exact optimal limiting error is
\[
 \mathbb P(X_\lambda^+>0)-\mathbb P(X_\lambda^->0)
   =\mathbb E(1-e^{-X_\lambda^+})_+.
 \tag{2}
\]
The policy taking probabilities proportional to short-frontier descendant counts attains the limit in the critical and upper regimes, and the lower statements apply to every allowed policy, uniformly along policy sequences. The ingredients of the phase are the branching clock \(C_\alpha\) and a non-Gaussian reveal likelihood; no finite offspring variance is used. The named problem and Sinclair–Jerrum priority are discussed in the main manuscript; a targeted search found no earlier instance of this threshold or Lévy window. Classical scalar one-big-jump theory includes [Denisov–Dieker–Shneer (2008)](https://arxiv.org/abs/math/0703265); the exact test-function version needed here is proved below.

## 1. One-big-jump expansion for the reveal law

For independent \(Z_i\), put \(U_N=(Z_1+\cdots+Z_N)/(mN)\), \(V_N=U_N-1\), \(d_N=d(N)\). For any continuous \(F\) on \([m^{-1}-1,\infty)\) with \(F(y)=O(y^2)\) at zero and \(F(y)=O(1+y^p)\) as \(y\to\infty\) for some \(p<\alpha\), we have
\[
 \frac{\mathbb E F(V_N)}{d_N}\longrightarrow\int_0^\infty F(y)\nu(dy).
 \tag{3}
\]
Here is a proof with the needed small- and large-value controls. Let \(X_i=Z_i-m\), \(x=mN\); then \(\mathbb EX_i=0\), \(X_i\ge1-m\), and \(\bar F_X(x)=\mathbb P(X_i>x)\sim\mathbb P(Z>x)\). The standard tail integration estimates are
\[
 \mathbb E[X_i1_{X_i>z}]\le C z\bar F_X(z),\qquad
 \mathbb E[X_i^2 1_{X_i\le z}]\le C z^2\bar F_X(z)
\]
for large \(z\). They follow by integrating the tail with Potter bounds, using \(\alpha>1\) in the first and \(\alpha<2\) in the second; the bounded negative part is absorbed in the second estimate. We use the uniform convergence and Potter bounds for regular variation as in [Bingham–Goldie–Teugels, §1.5](https://www.cambridge.org/core/books/regular-variation/A71D6C4A65CFC1806E1DB7109128A358).

Fix \(\delta,\epsilon>0\). On no jump \(X_i>\epsilon x\), the sum agrees with the sum truncated at \(\epsilon x\). The latter divided by \(x\) has mean \(O_\epsilon(d_N)=o(1)\) and variance at most \(C N\epsilon^2\bar F_X(\epsilon x)\). Thus
\[
 \limsup_N d_N^{-1}\mathbb P(|V_N|>\delta,\ \max_iX_i\le\epsilon x)
       \le C\delta^{-2}\epsilon^{2-\alpha}.
\]
Two or more jumps above \(\epsilon x\) have probability \(O_\epsilon(d_N^2)\); the expected number of such jumps on this event has the same bound by the second factorial moment. For bounded continuous tests compactly supported away from zero, isolate the event of one big jump \(X_i>\epsilon x\). The remaining sum divided by \(x\) is independent of \(X_i\) and tends to 0 in probability by the ordinary law of large numbers. Uniform continuity of the test gives an error \(o_\epsilon(d_N)\) after summing over the big-jump index, and the multiple-jump error above is negligible. Ordinary regular variation for \(X_i/x\) now gives the right-hand integral in (3) on this support, by \(\epsilon\downarrow0\).

For the small-value control, split according to \(\max_i X_i>\eta x\). On that event \(\mathbb E[V_N^2 1_{|V_N|\le\eta};\,\max_i X_i>\eta x]\le\eta^2 N\bar F_X(\eta x)\). On its complement the truncated sum second moment is bounded by its variance plus the squared truncated mean. Hence \(\limsup_N d_N^{-1}\mathbb E[V_N^2 1_{|V_N|\le\eta}]\le C\eta^{2-\alpha}\). For the large-value control, split at \(\max_i X_i>yx\), for \(y\ge1\); the truncated sum has nonpositive mean, so Chebyshev and the above second-moment bound give \(\mathbb P(V_N>y)\le C N\bar F_X(yx)\le C_\zeta d_N y^{-\alpha+\zeta}\) for all large \(N\), uniformly in \(y\ge1\), for each fixed \(\zeta>0\). Choose \(p<\alpha-\zeta\) and integrate the bound. Together with \(V_N\ge m^{-1}-1\), the two controls extend the compactly supported result to (3).

The ordinary reveal law at frontier size \(N\) is the law of \(U_N\) and the reference reveal is its tilt by \(U_N\), with \(\mathbb E U_N=1\). Applying (3) to \((1+y)^{a+it}-1-(a+it)y\) shows
\[
 \mathbb E_\pm e^{it\log U_N}=1+d_N\Psi_\pm(t)+o(d_N)
 \tag{4}
\]
under these ordinary (minus) and tilted (plus) laws. This uses \(\mathbb E V_N=0\); the test grows at most linearly as \(y\to\infty\). Other admissible tests in (3) are \((\sqrt{1+y}-1)^2\), \((1+y)\log(1+y)-y\), and \((1+y)\log^2(1+y)\). Thus for fixed constants \(\gamma,C>0\) and **all** \(N\ge1\),
\[
 1-\mathbb E\sqrt{U_N}\ge\gamma d_N,\qquad
 0\le\mathbb E_+\log U_N\le C d_N,\qquad
 \mathbb E_+(\log U_N)^2\le C d_N .
 \tag{5}
\]
The first uses the identity \(1-\mathbb E\sqrt{U_N}=\frac12\mathbb E(\sqrt{U_N}-1)^2\) and strict Jensen for any remaining finite \(N\). For the other finite \(N\), the moments are finite since \(Z\) has a moment of order \(p\in(1,\alpha)\).

## 2. The random-clock average and the two extreme regimes

Use \(Q_n,P_n,R_n,k=n-r,N_j,S_j,u_j\) as in the two companion manuscripts. In particular \(Q_n(dT,v)=m^{-n}\mathbb P_{\rm GW}(dT)1_{\{v\in T_n\}}\) and \(R_n(dT,v)=\mathbb P_{\rm GW}(dT)U_{T,n}(v)\). The exact reveal and selection factorization of the companions does not require a variance assumption: under \(P_n\) the \(N_j\) freshly visited frontier vertices reveal ordinary iid offspring, independently of previously seen levels and choices; under \(Q_n\) the same ordinary reveal distribution is tilted by \(u_j=S_j/(mN_j)\), then the next child is selected by proportional short-frontier counts. These laws are defined through the first \(k\) advances; outside the selected subtree the extra observations are not tilted.

The law here has \(\mathbb E[Z\log^+Z]<\infty\), so Kesten–Stigum ([LPP, Theorem A and §2](https://arxiv.org/pdf/math/0404083#page=4)) gives \(W_j\to W>0\) a.s. and in \(L^1\). The infinite size-biased spine law \(\widehat Q\) has tree marginal \(W\,d\mathbb P_{\rm GW}\), and its truncations are the observed \(Q_n\) pairs. Its spinal packages are iid, as in the critical Gaussian companion. In particular, for \(0\le j\le k\), \(N_j\) has size-biased generation-\(r\) law.

Write \(\beta=\alpha-1\in(0,1)\). Under \(\widehat Q\) the functions \(d(Z_r)/d(m^r)\) tend a.s. to \(W^{-\beta}\) by regular variation. They also converge in \(L^1\): Potter bounds for \(d\) give, for \(0<\epsilon<\beta\), the bound \(C(1+W_r^{-\beta-\epsilon})\), including bounded \(Z_r\) by the standard lower power bound for \(d(m^r)\). Choose \(\epsilon,p>0\) with \(p>1\) and \(p(\beta+\epsilon)<1\). The \(p\)th moments of this bound are uniform under \(\widehat Q\), since
\[
 \mathbb E_{\widehat Q}W_r^{-p(\beta+\epsilon)}
     =\mathbb E_{\rm GW}W_r^{1-p(\beta+\epsilon)}\le1.
\]
Thus the integrable limit has mean \(\mathbb E_{\hat Q}W^{-\beta}=C_\alpha\). Comparing the triangular average to the fixed integrable observable and applying the iid-spine ergodic theorem yields
\[
 \frac{\sum_{j<k} d(N_j)}{k d(m^r)}
    \longrightarrow C_\alpha\quad\text{in }L^1(\widehat Q)
 \tag{6}
\]
whenever \(r,k\to\infty\). If \(K_n=\max(1,\lfloor m^{r/2}\rfloor)\) and \(r\to\infty\), then \(Z_r<K_n\) eventually fails a.s.; uniform integrability also shows that the part of the normalized clock (6) from \(N_j<K_n\) tends to zero in \(L^1\).

The variance-free Hellinger argument of the core manuscript now uses (5) to give \(\mathbb E_{Q_n}[\sqrt{D_k}\exp(\gamma\sum_{j<k}d(N_j))]\le1\), where \(D_k\) is the observation likelihood of \(P_n\) relative to \(Q_n\). If \(n d(m^r)\to\infty\), then \(r=O(\log n)\) by regular variation, so \(k\sim n\); the clock diverges in probability by (6), or for bounded \(r\) by ordinary ergodic averaging of the fixed positive \(d(Z_r)\) along the spine. Splitting at any fixed clock cutoff \(b\), the observation affinity is at most \(e^{-\gamma b}+\sqrt{Q_n(\sum_{j<k}d(N_j)<b)}\), uniformly in the policy. Hence it vanishes. Its upper bound on the complete affinity and the removal of the factor \(\sqrt{W_n}\) work as in the core manuscript since \(W_n\to W>0\), giving ordinary mean TV tending to 1.

For the upper regime use the proportional policy. The exact log likelihood ratio relative to ordinary uniform sampling is
\[
 L_n=\log(W_r/W_n)+\sum_{j<k}\log u_j .
 \tag{7}
\]
The same reverse-KL calculation as in the core gives
\(\mathbb E_{\rm GW}[W_n D(U_{T,n}\|P_{T,n})]\le \sum_{j<k}\mathbb E_{Q_n}\log u_j\).
Indeed the omitted term is \(\mathbb E W_r\log W_r-\mathbb E W_n\log W_n\le0\), finite for these finite levels since each has a moment \(p\in(1,\alpha)\). By (5) and the uniform \(L^1\) bound used for (6), the right side is at most \(C n d(m^r)\). Weighted Pinsker and the same \(W_n>0\) truncation give ordinary mean TV tending to zero when \(n d(m^r)\to0\).

## 3. Stopped likelihood experiments at criticality

Suppose \(n d(m^r)\to\tau\in(0,\infty)\). Then \(r\to\infty\), \(r=O(\log n)\), and \(k\sim n\). The kept clock \(\sum_{j<k} d(N_j)1_{N_j\ge K_n}\) tends to \(\lambda=\tau C_\alpha\) in \(L^1\) under \(\widehat Q\).

For clarity, the characteristic-function step is as follows. A pre-reveal predictable keep/stop decision \(I_j\in\{0,1\}\) uses only widths \(N_j\ge K_n\) when \(I_j=1\). Let \(b_j=I_j d(N_j)\), and let the sum of these widths, called the clock, be bounded by a deterministic constant. Then (4) gives the conditional characteristic function of the retained score \(I_j\log u_j\) as \(1+b_j\Psi_\pm(t)+o(b_j)\), with the ratio in the error tending uniformly to zero because \(K_n\to\infty\). Also \(\max b_j=o(1)\). Telescoping expectations of
\[
 \exp\!\left(it\sum_{i<j} I_i\log u_i-\Psi_\pm(t)\sum_{i<j} b_i\right)
\]
gives limit 1 at the end: the factors are uniformly bounded and the conditional errors are \(O(b_j^2)+o(b_j)\) with sum \(o(1)\). If the clock tends to a deterministic \(c\), the characteristic function of the terminal score thus tends to \(\exp(c\Psi_\pm(t))\). For the reference law the same applies after tilting by \(1/W_J\le m^J\) for each fixed \(J\le r\), a density of mean one measurable in the initial tree truncation. This does not change conditional reveal laws and preserves convergence in probability of the clock. Since \(1/W_n\to1/W\) and \(1/W_J\to1/W\) in \(L^1(\widehat Q)\) (a.s. convergence and all means 1), using \(J\to\infty\) transfers the score limit to ordinary-tree uniform \(R_n\), just as in the Gaussian companion.

The laws in (1) are well defined: with \(w=\log(1+y)\), subtracting \(itw\) inside the jump integrals leaves the two finite drifts \(\int(w-y)\nu\) and \(\int((1+y)w-y)\nu\), respectively. The jump measures in \(w>0\) are the pushforwards of \(\nu\) and \((1+y)\nu\), both with integrable squared jumps. Their characteristic functions for \(c>0\) are integrable, since the contribution to minus the real exponent from \(y\in[1/|t|,2/|t|]\) is at least a constant times \(|t|^\alpha\) for large \(|t|\). Thus there is no atom at 0. The exponential tilt is exact: the truncation of \(X_c^-\) to jumps \(y>\eta\) is a compound Poisson sum of \(\log(1+y)\) minus \(c\int_\eta^\infty y\nu(dy)\). Its exponential has mean one, and its moment of any order \(p\in(1,\alpha)\) is bounded uniformly in \(\eta\) by \(\exp(c\int[(1+y)^p-1-py]\nu(dy))<\infty\). The compensated jump sums converge in \(L^2\) (the drift difference from compensating by \(w\) is convergent). Thus the exponentials are uniformly integrable and the tilted characteristic functions converge, giving \(d\operatorname{Law}(X_c^+)=e^x d\operatorname{Law}(X_c^-)\).

For the **all-policy lower bound**, fix \(0<c<\lambda\). Observe the scores only at eligible stages until their clock first reaches \(c\), including the crossing stage. The event \(A_n\) accepts uniform if the clock crosses by the genuine horizon and the stopped score is nonnegative. Under \(Q_n\) the crossing occurs with probability tending to one by (6). The final clock is at most \(c+\sup_{N\ge K_n}d_N=c+o(1)\), and tends to \(c\). The plus-law limit and de-biasing give \(R_n(A_n)\to\mathbb P(X_c^+>0)\). Under **any** actual sampler, the conditional reveal laws are minus. If the genuine clock fails to cross, append for the proof independent ordinary dummy reveals of width \(K_n\) to cross the same cutoff, at most \(\lceil c/d(K_n)\rceil+1\) observations (each has positive clock). Pad with zeros to get deterministic row lengths if desired. This extended clock always lies in \([c,c+o(1)]\) and the minus-law argument applies along any policy sequence. On \(A_n\) the appended score is just the real score, so \(\limsup P_n(A_n)\le\mathbb P(X_c^->0)\). The dummy observations are neither part of the policy nor of the test. Compare the two laws by this event, then send \(c\uparrow\lambda\) (continuity of the Lévy exponents and no atom at zero). The common ordinary tree marginal makes the joint TV equal to expected conditional TV, proving the lower bound in (2).

For **attainment by the proportional policy**, use the full likelihood (7). Discarding \(N_j<K_n\) scores under \(Q_n\) changes its sum by \(o_{\mathbb P}(1)\): by (5) the discarded conditional mean sum and the centered martingale variance are bounded in expectation by a constant times their discarded clock, which tends to zero in mean. Cap the remaining clock at \(2\lambda\) including the crossing term, an event changing the sum with probability tending to zero. The plus-law characteristic proof, its bounded initial tilts, and \(\log(W_r/W_n)\to0\) on the spine yield \(L_n\Rightarrow X_\lambda^+\) under \(R_n\). The exact TV is \(\mathbb E_{R_n}(1-e^{-L_n})_+\), a bounded continuous test of \(L_n\). Its limit equals (2) by the exponential tilt identity. This completes the heavy-tail phase diagram.
