# A weak-first-moment bound for Lamperti cutpoints

**Research draft; 19 December 2026.** [Lo–Menshikov–Wade, *Cutpoints of non-homogeneous random walks*, ALEA 19 (2022), 493–510, Conjecture 1.5, printed p. 496](https://alea.math.cnrs.fr/articles/v19/19-19.pdf#page=4) ask whether the almost-sure finiteness of the cutpoint set in their Theorem 1.3 extends to all positive moments below one. This holds under the original hypotheses, and the total count is in weak \(L^1\). Their proof of Theorem 1.3 gives the requisite occupied-block estimate, and their (4.17) supplies the finite-window bridge bound. A new combination, conditioning on the last cutpoint and taking two conditional moments of the earlier count, removes even the logarithmic loss of a direct first-moment truncation. No assumption on the initial distribution is needed.

**Theorem.** Under the hypotheses of [Theorem 1.3](https://alea.math.cnrs.fr/articles/v19/19-19.pdf#page=4), let \(N=\#\mathcal C\), with \(\mathcal C\) their ordinary cutpoint set. There exists \(C<\infty\), depending on the chain but not on the starting state or law, such that
\[
 \mathbb P(N>t)\le C/t \qquad(t\ge1). \tag{1}
\]
In particular \(\mathbb E N^\alpha<\infty\) for \(0<\alpha<1\), resolving the positive fractional moments of Conjecture 1.5. More strongly,
\[
 \mathbb E\!\left[\frac{N}{(\log(e+N))^{1+\varepsilon}}\right]<\infty
 \qquad(\varepsilon>0).
\]
The formulation is for positive moments, not negative powers at trajectories with no cuts. Finiteness of the actual first moment is not claimed; in their Proposition 1.4 model it can be infinite.

Use their notation explicitly. The chain is irreducible and time homogeneous on an unbounded uniformly locally finite set \(\mathcal X\subset[0,\infty)\) listed as \(0=s_0<s_1<\cdots\). Its jumps have absolute size at most \(B\). For all sufficiently high \(s_i\) there is an \(\ell=\ell(i)\le m_0\) such that, started from \(s_i\), the next state \(s_{i+1}\) is hit at time \(\ell\), staying at or below \(s_i\) at all earlier times, with probability \(>\delta_0>0\). This is their exact condition (M). Their (V) and (1.7) give, at sufficiently large states \(x\), a strictly positive uniform lower bound on the second jump moment \(\mu_2(x)\) and \(0\le\mu_1(x)\), \(2x\mu_1(x)-\mu_2(x)\le D/\log x\). A cutpoint \(y\in\mathcal X\) occurs at a time with \(X_j=y\), all preceding positions \(\le y\), and all following positions \(>y\). Thus a cutpoint cannot lie below \(X_0\). Set \(M=\max(\mathcal C\cup\{0\})\), finite almost surely by their Theorem 1.3, and write \(P_z\) for the law started at \(z\).

## 1. Location of the last cutpoint

For \(y\ge z\) let \(\sigma_y=\inf\{j:X_j>y\}\). Then \(y<X_{\sigma_y}\le y+B\). The first strict crossing of a cutpoint must follow its final cutpoint visit, and the path after that crossing must avoid \([0,y]\). Therefore [Lemma 4.4(a), (4.12)](https://alea.math.cnrs.fr/articles/v19/19-19.pdf#page=9), applied at \(\sigma_y\), gives uniformly for all large \(y\)
\[
 P_z(y\in\mathcal C)\le C/(y\log y),\qquad y\ge z,
\]
while for \(y<z\) it is zero. Uniform local finiteness thus gives \(E_z\#(\mathcal C\cap[x,2x])\le C/\log x\) for all large \(x\), independently of \(z\). Upper hits are finite almost surely: if a trajectory never exceeds a fixed level it stays in a finite set, and irreducibility gives a uniform positive probability to leave that set in a fixed number of steps from each state in it.

We need the sharper occupied-block bound
\[
 P_z(\mathcal C\cap[x,2x]\ne\varnothing)\le C/(\log x)^2
 \quad\text{for large }x>2z. \tag{2}
\]
This is the inequality following (6.8) in [their proof of Theorem 1.3, printed p. 509](https://alea.math.cnrs.fr/articles/v19/19-19.pdf#page=17). For completeness, here is a strict-exit argument for the last-cut comparison behind it. It also makes explicit why excursions after the *first visit* to an ordinary cutpoint cause no issue; those excursions need not stay above it.

Write \(R\) for the rightmost cut in \([x,2x]\) when there is one. At the first strict exit \(\sigma_r\) from \([0,r]\), the necessary last state is \(X_{\sigma_r-1}=r\). Given that last state and the overshoot \(w=X_{\sigma_r}>r\), the conditional probability of \(\{R=r\}\) is a number \(h_r(w)\): the future must avoid \([0,r]\) and not give a higher cutpoint in the block. The prefix before this strict exit is wholly \(\le r\), so it has no other effect on the event. Write \(p(r,w)\) for the one-step transition probability, and \(A_r=\sum_{w>r}p(r,w)h_r(w)\). Then
\[
 P_z(R=r)\le C A_r .
 \tag{2a}
\]
In fact the exact multiplier is \(E_z\sum_{t<\sigma_r}{\bf1}_{X_t=r}\): at every such visit time \(t\), conditional on its full history, the probability of a strict jump to \(w\) next and the required later path is \(p(r,w)h_r(w)\). Sum over the disjoint possibilities for the strict exit time and use Tonelli. It is at most \(m_0/\delta_0\) by (M): starting at \(r\), a strict exit occurs within \(m_0\) steps with probability at least \(\delta_0\). For any finite time cutoff the supremum of the expected visit count over starting states \(\le r\) is attained at \(r\), by the first visit decomposition. Writing the finite supremum as \(U\), split its count at time \(m_0\) to get \(U\le m_0+(1-\delta_0)U\): if the strict exit occurred by time \(m_0\) there is no remainder; otherwise apply the Markov property from the actual state at that time. Pass to the infinite cutoff.

Use a deterministic grid of \(y\)'s of constant spacing \(>B+1\) between \(x/2\) and \(r-C_0\), for large fixed \(C_0\). Force the following prefix: first enter \([y,\infty)\) at a site \(v\in[y,y+B]\) (the grid level \(y\) itself need not ever be hit, and this entrance cannot cross \(r\) since \(r-y>C_0>B\)); then take a fixed number of uniformly positive steps to exceed \(b=y+B+1\) by at least 1, remaining within a fixed distance of \(y\); then hit \(r\) exactly on the first entrance into \([r,\infty)\), never returning to \([0,b]\) in the interim. The prefix has probability at least \(c/(r-y)\) uniformly. For the positive steps use their Lemma 4.1 (nonnegative mean, bounded jumps and a lower second moment). For the exact hit, use the submartingale \(X\) stopped at return to \([0,b]\) or first entrance into \([r-B-1,\infty)\). Its upper exit is at most \(r-1\); starting at \(b+1\) or higher gives probability at least \(1/(r-b)\) of the upper exit. Now force the bounded list of successive states through \(r\) via (M), as in (6) below. Intermediate locations may drop by at most \(B m_0\) below their current strip state; \(C_0\) ensures they stay above \(b\). This exact-target use is a weak entrance (\(\ge r\)), not a strict exit (\(>r\)).

At this first visit to \(r\) force one step to \(w>r\), and then the future event with probability \(h_r(w)\). On the entire event \(v\) is a strong cutpoint in \([y,y+B]\) and \(R=r\): prior positions were \(<y\), subsequent positive steps exceed \(v\), and the rest of the prefix and future stay above \(v\). The grid intervals are disjoint and lie in \([x/2,2x]\). Sum first over \(w\), then over \(y\). There are order \(x\) regularly spaced grid locations back from \(r-C_0\), so their harmonic sum of \(1/(r-y)\) is at least \(c\log x\). By (2a),
\[
 E_z[\#(\mathcal C\cap[x/2,2x]);\,R=r]\ \ge\ c A_r\log x
 \ \ge\ c'\log x\,P_z(R=r).
\]
The expectation of the enlarged count is \(O(1/\log x)\) by the one-site bound. Summing over \(r\) proves (2). The proof of this block comparison used (M), bounded jumps, a lower second moment and eventually nonnegative mean; the stronger drift bound entered only through the one-site escape upper bound.

It follows uniformly in \(z\) that
\[
 P_z(M\ge r)\le C/\log r \quad(r\ \text{large}). \tag{3}
\]
Cover \([r,\infty)\) by one partial dyadic block and the full dyadic blocks above it. For the partial block use the first moment bound (its left endpoint is comparable to \(r\)). For a full block \([x,2x]\) below \(z\) there is no contribution (unless the boundary point \(z=2x\), which can be included next). At most three full blocks have \(z/2\le x\le2z\); their total is \(O(1/\log r)\) by the first moment bound. All remaining blocks have \(x>2z\) and their probabilities from (2) sum to \(O(1/\log r)\). In particular (3) continues to hold if \(X_0\) has any distribution.

## 2. A finite exit upper bound, summable over earlier states

Let \(\eta_r=\inf\{j:X_j\ge r\}\) and \(\tau_y=\inf\{j:X_j\le y\}\), with first hits from the current starting state. For \(r>y\), define \(K(y,r)\) as the supremum of \(P_w(\eta_r<\tau_y)\) over starting states \(y<w\le y+B\) (take zero for an empty range). In particular it is at most one. For all sufficiently large \(y\) and \(r-y>B\), the \(g_\nu(x)=(\log x)^{-\nu}\) stopped submartingale of [the proof of Lemma 4.4(a), (4.17)](https://alea.math.cnrs.fr/articles/v19/19-19.pdf#page=11) gives
\[
 K(y,r)\le
 \frac{g_\nu(y-B)-g_\nu(y+B)}{g_\nu(y-B)-g_\nu(r)}
 \le \frac{C}{y\log y\,[\,1-(\log(y-B)/\log r)^\nu\,]} . \tag{4}
\]
Here the upper entrance is weak (\(\ge r\)), rather than strict as in their notation; the proof is unchanged because \(g_\nu(X_{\eta_r})\le g_\nu(r)\), \(g_\nu(X_{\tau_y})\le g_\nu(y-B)\), and \(g_\nu(w)\ge g_\nu(y+B)\). The stopped process is bounded and \(\eta_r<\infty\) almost surely. The derivative bound for \(g_\nu\) gives the last inequality. A sufficiently large fixed \(\nu\) makes the submartingale by the hypotheses of the theorem, exactly as in their Lemma 4.4(a).

Uniform local finiteness implies
\[
 \sum_{y\in\mathcal X,\ y<r}K(y,r)\le C\log(r\vee3). \tag{5}
\]
The bounded initial states and the states with \(r-y\le B+1\) cost \(O(1)\). For \(y\le\sqrt r\) on the tail, the denominator factor after \(y\log y\) in (4) is bounded below, giving sum \(O(1+\log\log r)\). For \(\sqrt r<y<r/2\), use \(1-u^\nu\ge c_\nu(1-u)\) for \(0\le u\le1\) and \(\log r/\log y\le2\) to obtain the bound \(C/[y\log(r/y)]\le C'/y\). For \(r/2\le y<r\) still away from \(B+1\) use the same estimate and \(\log(r/y)\ge(r-y)/r\), giving \(C/(r-y)\). The latter two sums are \(O(\log r)\) by grouping in unit intervals. This proves (5) with no lower bound on the widths between adjacent individual states.

## 3. Conditioning on the last cutpoint

There is a constant \(\kappa>0\) such that
\[
 P_z(X_{\eta_r}=r)\ge\kappa
 \qquad(r\in\mathcal X\text{ sufficiently large},\ z\le r). \tag{6}
\]
If \(z<r-B-1\), first enter the strip \([r-B-1,r)\); the overshoot of the lower edge is at most \(B\), so the chain is in the strip before any entrance at \(r\) or higher. If \(z\) already belongs to that strip, start there; \(z=r\) is trivial. The strip together with \(r\) contains a uniformly bounded number of states by uniform local finiteness. Repeatedly apply the next-state path of (M), whose intermediate positions never exceed the current state, until hitting \(r\). The product of its \(\delta_0\) lower bounds is at least a constant \(\kappa\); each path is at sufficiently high *starting* state when \(r\) is large. There is no need to forbid intermediate visits below the strip. This proves (6).

On \(M=r>0\) the first entrance at or above \(r\) must be exactly at \(r\): if it overshot \(r\), any later visit to \(r\) would have a preceding position above \(r\). Given \(X_{\eta_r}=r\), whether \(r\) is a cutpoint and there is no higher cutpoint is a function only of the path from \(\eta_r\) onwards, since every earlier position was \(<r\). Thus for a number \(h(r)\in[0,1]\) the conditional probability of \(\{M=r\}\) given the history at \(\eta_r\) is \(h(r){\bf1}_{X_{\eta_r}=r}\). This does **not** make all earlier cutpoint indicators measurable before \(\eta_r\); the proof only uses necessary conditions that are measurable by then.

Specifically, fix \(y_1<\cdots<y_k<r\) in \(\mathcal X\), set \(y_{k+1}=r\), and assume \(z\le y_1\) (otherwise their joint presence is impossible). If all \(y_i\) are cutpoints, for each \(i\le k\) the path from its first strict crossing \(\sigma_{y_i}\) to its first weak entrance \(\eta_{y_{i+1}}\) stays strictly above \(y_i\). Call this necessary event \(F_i\). The stopping times are ordered \(\sigma_{y_i}\le\eta_{y_{i+1}}\le\sigma_{y_{i+1}}\). Each \(F_i\) is measurable by \(\eta_{y_{i+1}}\), and its conditional probability given the path through \(\sigma_{y_i}\) is at most \(K(y_i,y_{i+1})\), because the state at \(\sigma_{y_i}\) is in \((y_i,y_i+B]\). This allows simultaneous crossings when an overshoot is large enough; \(K\) then already permits probability one. Iterated conditioning yields \(P_z(\bigcap_iF_i)\le\prod_i K(y_i,y_{i+1})\). Combining the upper bound after conditioning at \(\eta_r\) with (6), and cancelling the factor \(h(r)\) when \(P_z(M=r)>0\), gives
\[
 P_z(y_1,\ldots,y_k\in\mathcal C\mid M=r)
 \le \kappa^{-1}\prod_{i=1}^{k}K(y_i,y_{i+1}). \tag{7}
\]
Sum over the ordered locations using (5) successively (start with summing the earliest \(y_1\)). The conditional \(k\)-th falling factorial moment of the strictly earlier count is at most \(\kappa^{-1}k!(C\log(r\vee3))^k\). In particular
\[
 E_z[N^2\mid M=r]\le C(\log(r\vee3))^2. \tag{8}
\]
The finitely bounded values of \(r\), including \(r=0\), satisfy (8) by uniform local finiteness; there is no requirement that the artificial convention \(M=0\) specify whether \(0\) itself is a cut.

## 4. Mix the location and conditional size bounds

Put \(A=\log(M\vee3)\). By (3), \(P_z(A>u)\le C/u\) uniformly for \(u\ge1\). By (8) and Markov's inequality, for \(t\ge1\)
\[
 P_z(N>t)\le P_z(A>t)+C t^{-2}E_z[A^2{\bf1}_{A\le t}]
 \le P_z(A>t)+2C t^{-2}\int_0^t uP_z(A>u)\,du
 \le C'/t .
\]
This holds uniformly over deterministic \(z\), hence under arbitrary initial laws. Integration of the tail yields the fractional moment bound. For the displayed Orlicz function its derivative is \(O((\log t)^{-1-\varepsilon})\) and nonnegative for sufficiently large \(t\); the same tail integration is finite because \(\int^\infty dt/[t(\log t)^{1+\varepsilon}]<\infty\). This completes the proof.
