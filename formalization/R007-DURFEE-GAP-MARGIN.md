# R007 companion: simultaneous polynomial margins at every Durfee cut

This strengthens the last section of [the size-preserving switching proof](R007-SIZE-PRESERVING-SWITCH.md). It is an independently checked mathematical argument, not a claim that the analytic conclusion has been formally verified. All notation and the independent lower mass estimate are as in that proof. No priority claim, optimality claim, or new ranked entry is intended.

**Theorem.** Under the uniform law on partitions of even \(n\), conditioned on the conjugate dominating the partition, let \(H_k\) be the actual Durfee dominance gap at \(1\le k\le d\). For any sequence of nonnegative integers \(s=s(n)=o(n^{1/4}/\sqrt{\log n})\),
\[
 \Pr\bigl[\ \forall\,1\le k\le d,\ H_k\ge s k\mid C\ \bigr]\longrightarrow1.
\]
For example \(s=\lfloor n^{1/4}/\log n\rfloor\) is admissible. This is a relative statement and does not give the probabilities of the conditioning events themselves.

**Multi-index switch.** Let \(A\) denote exact area \(n\), \(M=\sqrt{6n}/\pi\), \(q=e^{-1/M}\), and \(J_d=\{j:1\le j\le d,\ 2j\ge d\}\). Write \(L_X,L_Y\) for the numbers of *nonempty* (not \(s\)-occupied) wing coordinates in \(J_d\) and \(m=m_d=\sum_{j\in J_d}q^j\) for either conditional mean given \(d\) under \(Q_q\). Retain sides \(bM\le d\le 2M\), where \(b=(\log 2)/4\). Then \(m\asymp M\) uniformly. Define a good source to satisfy \(A,C\) and both \(|L_X/m-1|\le\delta\), \(|L_Y/m-1|\le\delta\), with \(\delta=B\sqrt{(\log M)/M}\). The preceding proof gives \(Q_q(A\cap C)\gg M^{-3}\) and, for \(B\) large enough, the total \(Q_q\)-mass of discarded sources is \(O(M^{-6}+e^{-cM})=o(Q_q(A\cap C))\).

At a good source choose **a subset of \(s\) distinct** nonempty \(X\)-coordinates in \(J_d\). For each chosen \(j\), move exactly one unit from \(X_j\) to \(Y_j\). As in the preceding proof this leaves size and side unchanged and adds \(2\sum_{j\text{ chosen}}\min(k,j)\ge sk\) to every gap simultaneously. For large \(n\) we have \(s\le(1-\delta)m\) on every retained side. Thus the number of admissible choices is at least \(\binom{\lfloor(1-\delta)m\rfloor}{s}\).

For a fixed output and the chosen subset, there is at most one possible source, obtained by reversing each of the selected unit moves. In every reachable output, \(L_Y\le\lceil(1+\delta)m\rceil+s\): at the source it was at most \((1+\delta)m\), and each selected move can create at most one newly nonempty \(Y\)-coordinate. Every possible inverse subset uses \(s\) distinct nonempty \(Y\)-coordinates. Consequently each *reachable* output has at most \(\binom{\lceil(1+\delta)m\rceil+s}{s}\) incoming good marked edges. We do not assume that arbitrary outputs satisfy the occupancy bound. On a given side and at this fixed area, every configuration has the same atom weight, so these multiplicities also bound the corresponding masses.

Writing \(a=\lfloor(1-\delta)m\rfloor\) and \(b'=\lceil(1+\delta)m\rceil+s\), for large \(n\),
\[
 \frac{\binom{a}{s}}{\binom{b'}{s}}
  =\prod_{r=0}^{s-1}\left(1-\frac{b'-a}{b'-r}\right)
  \ \ge\ \exp[-C(s\delta+s^2/M+s/M)] .
\]
Indeed \(b'-r\ge cM\), \(b'-a=O(\delta M+s+1)\), and \(\log(1-x)\ge-2x\) on \([0,1/2]\). Under the stated hypothesis this lower bound tends to one uniformly in the retained sides. On each side the target mass is at least this fraction of the good-source mass; summing the inequality (rather than the unnormalized edge counts) over the sides and dividing by \(Q_q(A\cap C)\) finishes the proof. In particular already at \(s=1\) the deficit is \(O(n^{-1/4}\sqrt{\log n})\), as in the one-coordinate argument.

**Two-sided stability and random barriers.** Put \(C_u=\{H_k\ge uk\text{ for all }1\le k\le d\}\), for integer \(u\) of either sign. Now use \(C_{-s}\) as the source, with \(2s\) distinct donors. Each output belongs to \(C_{+s}\). The discarded mass remains negligible relative to the source because \(C_0\subseteq C_{-s}\); the same uniform binomial quotient with \(2s\) in place of \(s\) tends to one. Hence
\[
  \frac{P_n(C_{+s})}{P_n(C_{-s})}\longrightarrow1.
\]
If a (possibly random, data-dependent) barrier \(b_k\) obeys \(|b_k|\le sk\) surely, then \(C_{+s}\subseteq\{\forall k,\ H_k\ge b_k\}\subseteq C_{-s}\) pointwise, so its probability is asymptotic to \(P_n(C_0)\), without independence. The same conclusion holds when the envelope can fail on an event of probability \(o(P_n(C_0))\); merely having a failure probability \(o(1)\) does **not** suffice. This makes precise what coupling-error estimates this absorption argument can actually use.

The gain is possible because transfers use distinct inexpensive coordinates rather than requiring \(s\) particles at one index. It does not settle either of R007's sharp equivalents or supply an optimal margin scale.
