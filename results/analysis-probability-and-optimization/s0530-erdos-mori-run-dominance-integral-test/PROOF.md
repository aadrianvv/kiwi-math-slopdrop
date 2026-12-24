# How long can heads keep the lead? An integral test for Erdős's run question

For an infinite sequence of independent fair coin tosses let \(H(n)\), \(T(n)\) be the longest all-head and all-tail runs seen by time \(n\), counting a run in progress up to its current length. A strict head lead means \(H(n)>T(n)\).

**Theorem.** Put \(\alpha=\log_2(3/2)\). For every fixed nondecreasing real function \(f:[1,\infty)\to[2,\infty)\), almost surely there are arbitrarily large integers \(n\) on whose entire interval \([n,\lfloor n f(\log n)\rfloor]\) heads strictly lead if and only if
\[
 \int_1^\infty f(x)^{-\alpha}\,dx=\infty.
 \tag{1}
\]
Here \(\log\) is natural. In particular, for maximal strict lead runs \([a,b)\) of integer times,
\[
 \limsup_{a\to\infty}\frac{\log(b/a)}{\log\log a}
 =\frac1{\log_2(3/2)}=1.7095\ldots\quad\text{almost surely}.
 \tag{2}
\]
Tail leads satisfy the same result by symmetry. This concerns relative duration from the start, not a distributional limit for the longest duration up to a deterministic horizon. Counting only completed runs gives the same integral test.

**Exact original question and priority.** [T. F. Móri, *Heads vs tails*, XX Seminar on Stability Problems for Stochastic Models, pp. 815–816, §3](https://www.mathnet.ru/links/eb867e4fbd8b1598daa7da6ec87a56e6/tvp513.pdf#page=24) attributes this question to Erdős and explicitly asks for stretches on which the longest heads run is *strictly* longer. The proof sketch already uses Poissonized extremal processes, but in §4 uses strict comparison of continuous extrema after §2's discussion of discretization. Retaining the integer ties gives the correction below. In fact its printed lower statement (ii), applied to \(f(n)=n+1\) in **that statement's notation**, would give arbitrarily late stretches of relative size \((n+1)^2\) starting at \((n+1)^{2n}\), contradicting (1) at any power \(1/\alpha<\gamma<2\). This is a comparison to the literal strict inequality and printed interval, not a critique of a theorem for continuous marks. [Móri (1994)](https://doi.org/10.1016/0167-7152(94)90137-6) already answers Erdős–Révész's separate 1987 Problem 11 about logarithmic density, including the exact strict lead density; it is not claimed again here. Targeted searches did not locate a prior strict-lattice persistence exponent or integral test.

## 1. Exact persistence at a Poissonized record

The successive complete head run lengths \((H_i)\) and tail run lengths \((T_i)\) are two independent sequences with \(\mathbb P(H_i=j)=\mathbb P(T_i=j)=2^{-j}\), \(j\ge1\), conditional on the initial color. This is the standard memoryless run decomposition: after each switch the number of consecutive tosses of the new color, including its first, is independent geometric. Use these same ordered marks on two independent rate-one Poisson clocks, independent of the marks. In this section, compare running maxima of head and tail marks in the two clocks, starting with both maxima zero.

Let \(s_j\) be the \(j\)-th **strict increase of the maximum over both colors**, \(h_j\) its new height, and \(C_j\) its color. Write \(s_0=h_0=0\). At height \(h\), combined marks \(>h\) have rate \(2^{1-h}\). Independence of marks and the Poisson strong Markov property therefore give independent iid sequences:
\[
 J_j=h_j-h_{j-1}\sim{\rm Geom}(1/2)\ \text{on }\{1,2,\ldots\},\qquad
 E_j=2^{-h_{j-1}}(s_j-s_{j-1})\sim{\rm Exp}(2),\qquad
 C_j\text{ fair}.
 \tag{3}
\]
Only a strict head record can start a strict head-lead episode.

Suppose such an episode starts at height \(h\). While the current head record height is \(h'\), a tail mark \(\ge h'\) ends the episode, including a tie, at rate \(2^{1-h'}\). A head mark \(>h'\) advances the height at rate \(2^{-h'}\), with an independent positive geometric increment; other marks do not affect the strict lead. Thus the episode length has the conditional law \(2^h Y\), independent in scaled units of the pre-entry history, where
\[
 Y=\sum_{i=0}^{N}2^{S_i}B_i.
 \tag{4}
\]
Here \(N\) is the number of successes before the first failure with success probability \(1/3\); \(S_0=0\) and \(S_i\) is the sum of \(i\) independent \({\rm Geom}(1/2)\) variables on \(\{1,2,\ldots\}\); and \(B_i\) are iid \({\rm Exp}(3)\). These ingredients are independent. This records the race between the two independent thinned Poisson processes and restarts after every advance. In particular the strict episode ends at finite time almost surely.

The generating function \(\mathbb E z^{S_N}=(2-z)/(3-2z)\) follows by substituting \(z/(2-z)\) into the generating function of \(N\). Hence \(\mathbb P(S_N\ge m)=\frac13(2/3)^{m-1}\) for \(m\ge1\). In particular \(U=2^{S_N}\) satisfies \(\mathbb P(U>y)\asymp y^{-\alpha}\) for \(y\ge1\). The last summand in (4) gives \(Y\ge U B_N\), with \(B_N\) independent of \(U\). Conversely
\(\mathbb E[Y/U\mid N,S_0,\ldots,S_N]\le\frac13\sum_{i=0}^N 2^{-(N-i)}\le2/3\).
Conditional Markov, splitting at \(U=y\), gives
\[
 \mathbb P(Y>y)\le \mathbb P(U>y)+\frac{2}{3y}\mathbb E[U;U\le y]\lesssim y^{-\alpha}
\]
for \(y\ge1\), because \(\alpha<1\). Together with the last-summand lower bound this proves
\[
 \mathbb P(Y>y)\asymp (1+y)^{-\alpha},\qquad y\ge0.
 \tag{5}
\]
The exponent comes from a *tail tie* being a loss, whereas a head tie is not an advance. This distinction survives at arbitrarily large lattice heights.

## 2. Tests along strict entry times

Let \(A_j=s_j/2^{h_j}\). Equation (3) gives the contraction
\[
 A_j=2^{-J_j}(A_{j-1}+E_j).
 \tag{6}
\]
The lower bound \(A_j\ge2^{-J_j}E_j\) gives \(\sup_j\mathbb E[A_j^{-\alpha}]<\infty\): the factors \(2^{\alpha J_j}\) have finite expectation and the exponential variable has finite inverse \(\alpha\)-moment. Conversely \(A_j\le\sum_{\ell=1}^j2^{-(j-\ell+1)}E_\ell\) has a uniformly bounded exponential moment at some positive argument. This upper bound and the eventual bounds \(J_j=O(\log j)\), \(E_j\ge j^{-2}\) by Borel–Cantelli give \(|\log A_j|=O(\log j)\) almost surely. The strong law for \(J_j\) now gives
\[
 \log s_j\sim 2(\log 2)j .
 \tag{7}
\]

At strict head entries, define \(R_j\) as episode length divided by \(s_j\). Conditional on the history at such a record, \(R_j=Y/A_j\) in law. For any deterministic nondecreasing \(g:[1,\infty)\to[1,\infty)\), (5) and the uniform inverse moment imply
\[
 \mathbb P(s_j\text{ starts a strict head episode and }R_j>g(j))
 \le C g(j)^{-\alpha}.
\]
Thus \(\sum_j g(j)^{-\alpha}<\infty\) gives only finitely many exceedances.

For the converse there are positively many genuinely good entry times. Extend the iid triples in (3) to two-sided sequences; the recursion (6) started in the infinite past has a finite stationary solution \(\bar A_j\), by the convergent series dominated by \(\sum_{r\ge1} 2^{-r} E_{j+1-r}\), and \(A_j\le\bar A_j\) thereafter. This stationary solution is a factor of the iid triples, hence ergodic, and independent of the sequence of record colors. Choose a finite \(M\) with \(\mathbb P(\bar A_0\le M)>0\). The set of \(j\) with \(C_{j-1}=\mathrm{tail}, C_j=\mathrm{head}, \bar A_j\le M\) has positive asymptotic frequency. Each such \(j\) is a strict head entry with \(A_j\le M\): between the previous tail strict record and this record no head mark has exceeded the tail maximum. If \(\sum_j g(j)^{-\alpha}=\infty\), the same sum along any set of positive asymptotic frequency diverges, since its \(\ell\)-th index is at most \(C\ell\) eventually and \(g\) is nondecreasing.

Enumerate the head-entry stopping times in chronological order. The event that the scaled ratio exceeds \(g(j)\), for the current strict record number \(j\), is measurable before the next entry, as the current episode has ended. Its probability conditional on the actual history at the current entry is bounded below by \(c_M g(j)^{-\alpha}\) whenever \(A_j\le M\), by (5). The positive-frequency argument is only used to certify almost sure divergence of these actual conditional probabilities; no auxiliary two-sided variables need enter the conditioning. Conditional Borel–Cantelli gives infinitely many exceedances. This proves the test for thresholds indexed by \(j\), and remains valid after any constant multiplication of \(g\) (eventually bounded below by a positive constant) or rescaling of its argument. By (7) and monotonicity, the Poissonized relative interval test with starting time \(s_j\) and endpoint ratio \(1+R_j\) is decided by \(\int_1^\infty f(x)^{-\alpha}dx\). In using \(1+R_j\), a threshold \(f\ge2\) differs from the threshold for \(R_j\) by only a factor between one and two.

## 3. Order-preserving transfer to the actual alternating runs

This step does not transfer a pointwise approximation of a sign process across lattice ties. Couple the *entire* two color mark sequences, as in §1. Let \(P_i^\gamma\) be the auxiliary clock time for the \(i\)-th mark of color \(\gamma\). For \(\epsilon=1/16\), exponential Chernoff bounds and Borel–Cantelli give \(|P_i^\gamma-i|\le i^{1/2+\epsilon}\) eventually for both colors. For \(\delta=1/16\) call a mark with index \(i\) high if its length is at least \(\lceil(1-\delta)\log_2 i\rceil\). A mark not high is eventually immaterial in either ordering: the previous marks of its own color are the same in both orderings, and their maximum is eventually at least \(\lceil(1-\delta/2)\log_2 i\rceil\). The latter event follows by summing the bound \(e^{-c i^{\delta/2}}\) on failure, separately for the two independent sequences.

In the actual coin sequence the two colors alternate, so any opposite-color marks at indices \(i,j\) are ordered by their indices unless \(i=j\). By the clock error bounds, a pair whose order can be reversed, with \(2^k\le i<2^{k+1}\) for the head index, must eventually satisfy \(2^{k-1}\le j\le2^{k+2}\) and \(|i-j|\le C2^{k(1/2+\epsilon)}\) for a fixed \(C\). The probability that any such pair consists of two high marks is at most
\[
 C' 2^k 2^{k(1/2+\epsilon)}2^{-2k(1-\delta)},
\]
by independence of opposite-color marks, even when their indices coincide. This is summable since \(\epsilon+2\delta<1/2\). By Borel–Cantelli all sufficiently late high marks have identical relative order in the two systems. The finite discrepancies before this agreement cease to matter once both colors have exceeded their finitely many earlier maxima. The later strict head entries and exits consequently correspond exactly by the identity of their marked runs. In the actual coin sequence a head run can only start a strict head episode, and a tail run can only end one; if it changes the status during the run, it changes it once. Thus counting the current run as it is observed, rather than at completion, just places the relevant time between the two endpoints of the same run.

By the strong law, both endpoints of the \(i\)-th actual run of either color are \(4i(1+o(1))\) in toss time. The auxiliary clock time of that run is \(i(1+o(1))\). The correspondence therefore multiplies starts and ends by \(4(1+o(1))\), even for extremely long strict episodes, since both involved indices tend to infinity. In particular relative endpoint ratios differ by \(1+o(1)\), and \(\log a\sim \log s_j\) for corresponding starts \(a,s_j\). Constant-factor buffers on the threshold, and rescaling its argument by a fixed factor using (7), preserve convergence or divergence of the test. More explicitly, in the convergence case an actual ratio at least \(f(\log a)\) up to the integer endpoint rounding forces \(R_j\ge c f(c'j)\) eventually, for some fixed positive \(c,c'\); in the divergence case take the Poissonized exceedance \(R_j>C f(C'j)\) to get \(b>\lfloor a f(\log a)\rfloor\) eventually. The floor and the first nonleading time \(b\) do not affect these buffered implications because \(f\ge2\) and \(a\to\infty\).

Finally, if any starting integer inside a strict episode works for the interval in (1), the first integer of that episode works as well by monotonicity of \(n f(\log n)\); an arbitrarily late sequence uses arbitrarily late episodes. This proves (1). Applying it to all rational powers \(f(x)=\max(2,x^\gamma)\) yields (2), with the claimed exact exponent and no assertion about weak leads that include ties.
