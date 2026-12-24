# The exact length test for intervals of longest-head-run dominance

Let \(H_n\) and \(T_n\) be the lengths of the longest head and tail runs visible in the first \(n\) tosses of an independent fair coin. A run in progress counts to its length observed so far. For a fixed integer \(d\), put
\[
 \theta_d=\frac{2+2^d}{2(1+2^d)},\qquad
 \alpha_d=-\log_2\theta_d\in(0,1).
\]

**Theorem.** For every fixed integer \(d\) and every deterministic nondecreasing \(f:\mathbb N\to[1,\infty)\), the event
\[
 H_j-T_j\ge d\quad\text{for every integer }n\le j\le\lfloor nf(n)\rfloor
 \quad\text{for infinitely many }n
 \tag{1}
\]
has probability one or zero according as \(\sum_{n\ge2}1/(n f(n)^{\alpha_d})\) diverges or converges. Thus the strict lead (\(d=1\)) has critical log-power \(1/\log_2(3/2)=1.70951\ldots\); the weak lead (\(d=0\)) has the different critical log-power \(1/\log_2(4/3)=2.40942\ldots\). More precisely, for \(f(n)=(\log n)^\beta(\log\log n)^\gamma\) in the eventually increasing range, (1) occurs if \(\alpha_d\beta<1\), or if \(\alpha_d\beta=1\) and \(\alpha_d\gamma\le1\), and not otherwise.

**Original question and correction.** [T. F. Móri, *Heads vs tails*, pp. 815–816, §§3–4, at the 1999 Nałęczów seminar and published in 2000](https://www.mathnet.ru/php/getFT.phtml?jrnid=tvp&paperid=513&what=fullt#page=24) attributes to Erdős the question of how long a longest-head-run lead can persist, with “lead” explicitly strict. Its Theorem (i) is a weaker upper bound. Its Theorem (ii), as printed, would give strict leads on \([g(r)^{2r},g(r)^{2r+2}]\) infinitely often whenever \(\sum_r1/g(r)=\infty\). This is false: use \(g(r)=r\). The deterministic-time estimate (5) below makes the probabilities summable, \(O(r^{-2\log_2(3/2)})\). Its displayed lower bound with ratio \((\log n)^2(\log\log\log n)^2\) is likewise ruled out by (1). At an active strict record level, a tail run that merely ties already kills the lead. The continuous extremal-process approximation on p. 816 does not retain that distinction. This interval-persistence question is not the size of the lead at a single time or its logarithmic empirical distribution, treated by [Móri's 1994 papers I](https://doi.org/10.1016/0167-7152(94)90137-6) [and II](https://doi.org/10.1007/BF01876373), nor the almost-sure multiplicity distribution in [Móri (2000)](https://mori.web.elte.hu/cikkek/csakileg.pdf#page=9). Focused searches for a later proof or correction of the interval claim did not locate one.

## 1. A lead at a head-run boundary

Read the toss sequence as alternating complete runs with lengths \(X_1,X_2,\ldots\). Their common law is \(\mathbb P(X\ge h)=2^{1-h}\), \(h\ge1\); they are iid and independent of the initial sign. The filtration revealing the initial sign and the first \(i\) complete run lengths is a convenient discrete filtration. At any of its stopping indices, unseen run lengths remain iid, with their alternating signs prescribed. A completed-run boundary means the last toss of the run; the subsequent first toss is of the opposite sign. This boundary need not be a stopping time in the toss filtration.

Suppose at a completed head-run boundary that the current head maximum is \(m\ge1\) and the lead condition \(H-T\ge d\) holds. After the boundary the future comes in (tail, head) run pairs. If the head maximum is \(h\), a pair kills the lead if its tail length is at least \(h-d+1\); the killing toss is the one at which that threshold is first reached, even if the tail run is still unfinished. If there is no kill and the head length is greater than \(h\), the pair advances the level to that head length. Otherwise it renews the same level. The one-pair tail-kill and independent head-increase probabilities before prioritizing the tail are
\[
 u_h=\min(1,2^{d-h}),\qquad v_h=2^{-h}.
\]
Consequently the number of pairs until a kill or advance is geometric with parameter \(b_h=u_h+(1-u_h)v_h\). The chance that the departure is an advance is
\[
 a_h=\frac{(1-u_h)v_h}{u_h+(1-u_h)v_h}.
 \tag{2}
\]
In a killing pair there is no need to expose its head run. At an advance the overshoot \(D\) is geometric on positive integers with \(\mathbb P(D\ge j)=2^{1-j}\). It is independent of the earlier pairs, the advancing-pair choice and the advancing tail length, by memorylessness. The next level starts at the advancing head's ending boundary; there are no failures during this head run once its preceding tail was safe.

Write \(a=(1+2^d)^{-1}\) and \(m_0=\max(2,d+1)\). For all \(h\), \(a_h\le a<1\), and for \(h\ge m_0\) the ratios \(a_h/a\) are positive and \(1-O_d(2^{-h})\). In the constant-\(a\) comparison, the number of advances before death is geometric on the nonnegative integers with tail \(a^j\), and each advance adds an independent copy of \(D\). The total added height \(W\) has generating function
\[
 \mathbb E z^W=\frac{(1-a)(2-z)}{2-(1+a)z},
 \qquad \mathbb P(W\ge k)=a\,\theta_d^{k-1}\quad(k\ge1).
\]
For the exact process, calculate reaching \(m+k\) or higher by summing over the finite lists of positive advances that first cross this threshold, with no condition on what happens afterwards. Every such list has probability equal to its comparison probability times a product of \(a_h/a\) over the visited levels before crossing. The levels are distinct. These factors are at most \(1\), and for \(m\ge m_0\) their product is bounded below by the positive infinite product over all \(h\ge m_0\). Accordingly, if \(W\) now denotes the actual maximal head-height increase before failure,
\[
 \mathbb P(W\ge k)\le C_d\theta_d^k\quad(m\ge1),\qquad
 \mathbb P(W\ge k)\ge c_d\theta_d^k\quad(m\ge m_0)
 \tag{3}
\]
for \(k\ge0\), with the constants covering \(k=0\). All these conditional probabilities are uniform over the past described above.

Let \(S\) be the number of additional tosses before the *first* failed toss, so \(S=0\) if the very next toss fails. We claim for every integer \(N\ge1\)
\[
 \mathbb P(S\ge N)\le C_d\min\{1,(2^m/N)^{\alpha_d}\}\quad(m\ge1),\qquad
 \mathbb P(S\ge N)\ge c_d\min\{1,(2^m/N)^{\alpha_d}\}\quad(m\ge m_0).
 \tag{4}
\]
For the lower bound put \(k=\max(0,\lceil\log_2(N/2^m)\rceil)\). On reaching any \(h\ge m+k\), ask for the next \(N\) pairs to leave the level unchanged. They remain safe at all of their tosses, so contribute at least \(N\) tosses of survival. For \(h\ge m_0\), \(b_h\le (1+2^d)2^{-h}\) and \(b_h\) is bounded away from \(1\), so \((1-b_h)^N\ge c_d\) since \(N2^{-h}\le1\). Use (3).

For the upper bound first count complete subsequent runs before the killer tail run. This count \(U\) is at most twice the sum of the geometric numbers \(G_h\) of pairs spent at the visited levels \(h\). Given entry into \(h\), \(\mathbb P(G_h\ge y)\le C_d e^{-c_d y 2^{-h}}\) for \(y\ge0\), because \(b_h\ge c_d 2^{-h}\). For a requested \(R\ge 2^m\) complete runs, take \(k=\lfloor\log_2(R/2^m)\rfloor\). Reaching a level above \(m+k\) has probability at most \(C_d\theta_d^{k+1}\). Otherwise \(U\ge R\) requires a visited \(m+j,\ 0\le j\le k\), with \(G_{m+j}\ge c_0 R\,2^{-(k-j)/2}\), for a fixed \(c_0>0\) chosen so that the sum of these thresholds is less than \(R/2\). By conditioning on entry (not on any future survival), the union probability is at most
\[
 C_d\sum_{j=0}^k\theta_d^j e^{-c_d 2^{(k-j)/2}}\le C'_d\theta_d^k.
\]
This proves the run-count upper bound, including \(R<2^m\) by the trivial bound. Over the next \(N\) tosses after a completed boundary the first switch is prescribed, and the remaining switch indicators are iid fair bits (the bit word is in bijection with the switch word given its initial bit). Except with probability \(C e^{-cN}\), there are at least \(\lfloor N/8\rfloor\) complete subsequent runs inside those \(N\) tosses, for \(N\) sufficiently large. Survival at every toss through then implies they are all before the killer run. This converts the run-count upper bound to (4); the exponentially small term is absorbed, as are bounded \(N\).

## 2. Upper class, including a single deterministic time

Let \(\mathcal H_n\) be the first \(n\) tosses. Conditional on this information, the additional length of the current run is geometric on the nonnegative integers, with tail \(2^{-j}\) at \(j\). If the current run is head, expose these extra tosses; if tail, expose them and the entire first following head run. This reaches a completed head boundary after \(V\) extra tosses with head maximum \(m'\le H_n+V\). In both cases the conditional \(\mathbb E[2^{\alpha_d V}\mid\mathcal H_n]\) is bounded, since \(V\) is bounded in law by a sum of two independent geometric variables of parameter \(1/2\). If there has already been a failure, the original persistence event is impossible. Otherwise apply (4) after the boundary, where the unseen run lengths again have their original law, or use the exponentially small bound for \(V>N/2\). This gives
\[
 \mathbb P(H_j-T_j\ge d\ \ \forall n\le j\le n+N\mid\mathcal H_n)
 \le C_d\min\{1,(2^{H_n}/N)^{\alpha_d}\}.
\]
A union bound over starts gives \(\mathbb P(H_n\ge r)\le \min(1,n2^{-r})\), and summing on either side of \(r=\log_2 n\) gives \(\mathbb E\,2^{\alpha_d H_n}\le C_dn^{\alpha_d}\). In particular,
\[
 \mathbb P(H_j-T_j\ge d\ \ \forall n\le j\le n+N)
 \le C_d\min\{1,(n/N)^{\alpha_d}\}.
 \tag{5}
\]

If the series in the theorem converges then \(f(n)\to\infty\). For \(2^i\le n<2^{i+1}\) and \(f(2^i)\ge4\), the interval in (1) includes the interval from \(2^{i+1}\) through \(2^{i+1}+\lfloor 2^{i-1} f(2^i)\rfloor\). By (5) the probability of any success in that block is \(O_d(f(2^i)^{-\alpha_d})\). Monotonicity and dyadic grouping make the sum of these bounds finite, so Borel–Cantelli proves the upper class.

## 3. Lower class from disjoint, clock-controlled trials

Index the strict records of the entire sequence of complete run lengths (both signs) by \(i=1,2,\dots\); include the first run as record 1. Let \(J_i\) be their run indices, \(M_i=X_{J_i}\) their heights, and \(B_i=\sum_{\ell\le J_i}X_\ell\) their ending toss indices. These are records in the complete-run filtration, not records at every incremental toss within one run. Successive positive height increments are iid geometric on positive integers of mean \(2\), so \(M_i/i\to2\) almost surely.

The following clock estimate is useful:
\[
 Z_i=B_i2^{-M_i},\qquad
 \limsup_{I\to\infty}\frac1I\sum_{i=1}^I Z_i\le C,\qquad
 B_i\le e^{C' i}\quad\text{eventually a.s.},
 \tag{6}
\]
where \(C,C'\) can be deterministic. Indeed \(Z_{i+1}\le (Z_i+Y_i)/2\) for \(Y_i=(B_{i+1}-B_i)2^{-M_i}\). Given the past at \(J_i\) and \(M_i=m\), the number of runs until the next strict record is geometric of parameter \(2^{-m}\); given this number, failed lengths are iid copies of \(X\) conditioned to be at most \(m\) and the final length has law \(m+D\). The failed lengths have uniformly bounded second moments, and the geometric waiting count times \(2^{-m}\) does too. Cauchy–Schwarz conditional on the count gives a uniform bound for \(\mathbb E(Y_i^2\mid\text{past at }J_i)\). The martingale differences \(Y_i-\mathbb E(Y_i\mid\text{past at }J_i)\) have averages going to zero almost surely (sum their variances after division by \(i^2\), and use Kronecker's lemma). Summing the inequality for \(Z_i\) proves the mean bound in (6), hence \(Z_i=O(i)\) almost surely. The stated exponential bound follows from \(M_i/i\to2\).

Select trials sequentially. Start at the ending boundary of the first strict global record which is a head, has height at least \(m_0\), and has overshoot at least \(\max(1,d)\) over the previous global record (use previous maximum zero before record 1). The required \(d\)-lead then holds. Continue through the first failure of the lead, revealing its entire killer tail run; do not reveal the following head run. Start again at the next eligible strict global record after this killer. Let \(i_r\) be the global strict-record index used to start trial \(r\). All trial starts and terminal run indices are stopping indices in the complete-run filtration.

There are deterministically bounded conditional second moments for \(i_{r+1}-i_r\) given the past at trial \(r\)'s start. To see this, during a trial and before its killer run the global maximum is at most the current head level plus \((-d)_+\) at the completed boundaries. Every strict global record increases the integer global maximum at least one. Thus the number encountered before the killer is at most the total head-height increase of the trial plus \((-d)_+\), with exponentially bounded tail by (3); the killer may add at most one record. In waiting subsequently for an eligible record, from any revealed run boundary, the number of runs until the next strict global record has conditional geometric law of parameter \(p=2^{-\text{current global maximum}}\le1/2\). Each of its two parities has probability at least \(1/3\), since the even probability is \((1-p)/(2-p)\). The overshoot of the record is independent of that waiting number and is geometric. The requirement on overshoot hence costs a uniformly positive factor depending on \(d\). All later heights are at least \(m_0\). The wait in *number of global records* therefore has a uniformly geometric upper tail. This also shows the first eligible record and all subsequent starts exist; each trial terminates almost surely since its number of advances has a geometric upper tail and each level may last only a finite number of pairs. The same martingale-difference averaging as in (6) gives \(i_r\le C_d r\) eventually almost surely with deterministic \(C_d\).

Choose a deterministic \(K\) large enough that at least half of the trials, in lower asymptotic density, start with \(Z_{i_r}\le K\). This follows from (6): among the first \(i_R\) global records their number of bad clocks is at most \((C+o(1))i_R/K\), and \(i_R\le C_d R\). Moreover \(n_r=B_{i_r}\le e^{C''_d r}\) eventually almost surely for deterministic \(C''_d\). On such a good trial, (4) at its starting run boundary with \(m=M_{i_r}\), \(n_r/2^m\le K\), gives
\[
 \mathbb P\bigl(H_j-T_j\ge d\ \ \forall n_r\le j\le\lfloor n_r f(n_r)\rfloor
       \,\bigm|\,\text{past at trial }r\text{ start}\bigr)
 \ge c_{d,K} f(n_r)^{-\alpha_d}.
\]
This probability equals one when the requested number of additional tosses is zero. The events here are measurable by the next trial start: the failure toss is located inside the revealed killer run, and survival through any specified integer cutoff is decided by that failure time.

The lower bounds have divergent sum along the good trials if the series in the theorem diverges. Indeed \(\sum_{r} f(\lceil e^{C''_d r}\rceil)^{-\alpha_d}=\infty\) by grouping the original series into exponential blocks. These weights are nonincreasing, so a subset of indices of positive lower density also has divergent weight sum (its \(j\)-th index is eventually bounded by a constant times \(j\)). Conditional Borel–Cantelli in the successive trial-start filtration now gives infinitely many successes. This proves (1) in the divergent case and completes the exact test.
