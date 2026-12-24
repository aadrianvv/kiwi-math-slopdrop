# The variance assertion for central patience-sorting piles is false

17 December 2026. Research draft, independently proof-checked.

A companion to the [exact-mean proof](patience-sorting-central-pile-mean.md). The second assertion of [Aldous–Diaconis, *Longest increasing subsequences: from patience sorting to the Baik–Deift–Johansson theorem* (1999), Conjecture 11, p. 427](https://www.stat.berkeley.edu/users/aldous/Papers/me86.pdf#page=15) explicitly states \(\sigma^2[S_n(i)]=o(n^{1/2})\) for \(i\sim\alpha\sqrt n\), \(0<\alpha<2\). Here \(S_n(i)\) is the size of pile \(i\) when each arriving card goes on the leftmost pile with a larger top, and it is zero for an absent pile.

**Theorem.** For every \(\alpha\in(0,2)\) and every \(i=i(n)\) with \(i/\sqrt n\to\alpha\),
\[
 \liminf_{n\to\infty}\frac{\operatorname{Var} S_n(i)}{\sqrt n}>0 .
 \tag{1}
\]
The expectation assertion of the same conjecture is true by the companion mean theorem. This theorem gives no upper variance bound and does not refute the weaker possible \(L^1\) shape \(n^{-1/2}S_n(i)\to\alpha\log(2/\alpha)\). The proof below uses the exact mean theorem to find many well-separated places to expose an independent random contribution. A targeted priority search did not locate this variance refutation; the 1993 preprint's related conjecture is the weaker \(L^1\) statement, not the printed variance bound.

## 1. A uniform second moment for the top-card gap

Take iid Uniform\((0,1)\) labels \(U_1,\ldots,U_n\). Their ordinal order is a uniform permutation, so they give the stipulated model. After \(m\) labels let \(X_j(m)\) be top of pile \(j\), padded by \(1\) when the pile does not yet exist. For \(i\ge2\) set \(g_i(m)=X_i(m)-X_{i-1}(m)\). An independent next label enters pile \(i\) precisely if it is in this interval; hence
\[
 \mathbb E[S_{m+1}(i)-S_m(i)]=\mathbb E g_i(m).
 \tag{2}
\]

Within the first \(m\) labels, scan them in increasing **label**, keeping the original time indices of the labels scanned. These time indices form a uniform permutation of \(\{1,\dots,m\}\), independent of the uniform order statistics. Let \(B_j\) be the first scan index at which the scanned sequence of time indices has an increasing subsequence of length \(j\), and use \(B_j=m+1\) if that does not occur. An increasing chain demands both labels and original times increasing. By the minimal-ending-label invariant of patience sorting, \(X_j(m)=U_{(B_j)}\), with \(U_{(m+1)}=1\).

The RSK shape of the scanned sequence has ordinary Plancherel growth (stopped after \(m\) scans). To check this directly, at scan \(k\) the relative rank permutation is uniform; the probability of any fixed shape history ending in \(\lambda\vdash k\) is \(f^\lambda/k!\), because the history fixes the recording tableau and there are \(f^\lambda\) possible insertion tableaux. The probability of next shape \(\mu\), adding one box, is therefore \(f^\mu/((k+1)f^\lambda)\). In particular the probability of adding a box to the first row of length \(l\) is at least \(1/(l+1)\). Indeed by the hook-length formula it is
\[
 \prod_{c=1}^{l}\frac{h_{1c}}{h_{1c}+1}
 \ \ge\ \prod_{c=1}^{l}\frac{l-c+1}{l-c+2}=\frac1{l+1},
\]
since the new box has hook one and only old hooks in the first row grow.

Set \(D=B_i-B_{i-1}\). If the \((i-1)\)-st width is absent then \(D=0\). Otherwise, after first reaching it, on each subsequent available scan step while width is unchanged, the conditional chance of reaching width \(i\) is at least \(1/i\). If the scan ends first, the value \(B_i=m+1\) simply stops the waiting count at the next index. Thus \(D\) is stochastically at most the positive geometric waiting time of success probability \(1/i\): for \(r\ge1\), exceeding or meeting \(r\) requires that the first \(r-1\) subsequent steps exist and do not succeed, or is impossible. In particular \(\mathbb E[D(D+1)]\le2i^2\). The independent uniform spacings, including the end spacing to 1, have the Dirichlet\((1,\ldots,1)\) law. The second moment of the sum of \(D\) consecutive spacings conditional on the scan ranks is \(D(D+1)/((m+1)(m+2))\), with zero sum for \(D=0\). We obtain the useful uniform bound
\[
 \mathbb E g_i(m)^2\le \frac{2i^2}{(m+1)(m+2)} .
 \tag{3}
\]

## 2. Many disjoint well-positioned blocks

Fix \(t_0,t_1\) with \(\alpha^2/4<t_0<t_1<1\). For a fixed positive \(\tau\), soon to be chosen small, let \(N=\sqrt n\), \(h=\lfloor\tau N\rfloor\), and consider candidate starts
\[
 I_n=\{\lceil t_0n\rceil,\ldots,\lfloor t_1 n\rfloor-h\}.
\]
At any such start write \(a=X_{i-1}(m)\), \(b=X_i(m)\), and \(G_m=N(b-a)\). By the companion central mean theorem at the two endpoints and (2),
\[
 \frac{1}{N}\sum_{m\in I_n}\mathbb E g_i(m)
 \ \longrightarrow\  \frac{\alpha}{2}\log(t_1/t_0)>0 .
\]
Indeed at size \(m\sim tn\), \(\mathbb E S_m(i)/N\to\alpha\log(2\sqrt t/\alpha)\). It follows that the average of \(\mathbb E G_m\) over \(I_n\) is bounded below by a fixed \(\mu>0\) for all large \(n\). By (3) the average \(\mathbb E G_m^2\) is bounded by a constant \(C\). The constants may be chosen independently of fixed \(\tau\), since the limiting endpoints are independent of it. Taking \(\delta=\mu/4\), and a fixed \(M>\max(\delta,4C/\mu)\), loses less than \(\mu/2\) in truncated mean on removing \(G_m<\delta\) or \(G_m>M\). Thus the average probability that \(\delta\le G_m\le M\) is at least \(\mu/(2M)>0\).

Choose \(\kappa>0\) so that \(\alpha<2\sqrt{t_0(1-\kappa)}\). At the first candidate start, the number of labels at most \(1-\kappa\) is binomial and their relative order is uniform conditional on the count. The usual LIS law \(L_k/\sqrt k\to2\) in probability implies they already have an increasing subsequence of length at least \(i-1\), with probability \(1-o(1)\). Thus \(a\le1-\kappa\) there with probability \(1-o(1)\), and this is uniform for later starts by monotonicity of each top. Call a start eligible if both \(a\le1-\kappa\) and \(\delta\le G_m\le M\). The average eligibility probability over \(I_n\) is bounded below by a positive constant independent of \(\tau\).

Choose a deterministic residue of the start index modulo \(h\) maximizing the sum of these probabilities over its starts in \(I_n\). Use only the blocks of the next \(h\) cards at those starts; they are disjoint. For all large \(n\) the expected number of eligible starts in this set of blocks is at least \(c_0 N/\tau\), where \(c_0>0\) can be fixed independently of \(\tau\). Call a block stable if the predecessor pile \(i-1\) does not receive a card during it. The number of blocks failing stability is at most \(S_n(i-1)\) on every deck (each failing block has such a card and the blocks are disjoint). The mean theorem gives \(\mathbb E S_n(i-1)\le C_1 N\) for all large \(n\). Now fix \(\tau>0\) so small that \(c_0/\tau>2C_1+1\). There are at least \(c_2 N\) eligible stable blocks in expectation.

## 3. Reveal the usable pairs, but not their order

Process the selected blocks and all intervening stretches in time order. At a block start, the full first \(i\) tops are already determined by the transcript; this will be preserved inductively. Reveal the positions and actual values of all low labels in the block (those at most the starting \(a\)). Labels larger than \(a\) cannot touch any first \(i-1\) pile: all of those tops are at most \(a\) throughout. Hence stability is decided from the low reveal alone. Conditional on this reveal and on the past, the still-unrevealed high labels are independent uniform labels in \((a,1)\).

For an eligible start, the high count \(H\) is initially binomial with success probability \(1-a\ge\kappa\). We may discard blocks with \(H<\kappa h/2\) at a cost \(o(N)\) in expected number, by the binomial exponential bound applied conditional on the past at an eligible start and then summed. This is an unconditional subtraction of that event; no bound conditional on stability is needed.

For an eligible stable block with \(H\ge\kappa h/2\), the number of high labels in \((a,b)\), conditional on the low data, is binomial of parameters \(H\) and \(p=(b-a)/(1-a)\). We have
\[
 \delta/N\le p\le M/(\kappa N),\qquad
 \kappa h/2\le H\le h.
\]
Consequently the probability \(\binom H2p^2(1-p)^{H-2}\) of exactly two such labels is uniformly bounded below by some fixed \(q>0\) for all large \(n\), with \(\tau,\kappa,\delta,M\) fixed. The expected number of blocks satisfying all these conditions, including the two-label condition, is at least \(c_3N\).

For such a block, reveal the positions of the two labels in \((a,b)\) and their unordered pair of values, but not which is earlier. Reveal the remaining labels in the block. In any other block reveal everything (in particular the decision to leave an order unrevealed depends only on the order-invariant count of eligible high labels, not their order). Reveal all cards in stretches outside the blocks. In a retained block:
- Low labels cannot touch pile \(i\) because its predecessor stays equal to \(a\).
- High labels outside \((a,b)\) cannot touch the first \(i\) piles, since they are above the starting \(b\).
- Of the two intermediate labels, a decreasing order contributes two to pile \(i\), and an increasing order contributes one. The final top of that pile is the smaller of the two in either order, and all earlier tops agree.

Thus the first \(i\) tops at the block end are exactly known from the revealed data, with no dependence on the hidden order. This establishes the induction and ensures that all later block selections, reveal decisions and counts outside retained blocks are unchanged if any hidden pair is swapped.

For clarity, the independence can be justified by finite measure-preserving involutions. For any fixed selected block, if it was retained swap its two intermediate labels, otherwise do nothing. This map keeps the entire transcript unchanged by the preceding invariance, and is an involution. On each measurable piece specifying the pair of positions it is the indicated coordinate transposition into the same piece (or the identity), so it preserves the product-uniform measure. The maps for different retained blocks commute, as their positions and retention stay the same. Therefore conditional on the transcript, the orientation bits in all retained blocks are independent fair bits: on each event specifying the set of retained blocks, the conditional law on their order-bit vector is invariant under every single-bit flip. Equivalently this follows by deferring each fair order choice after revealing its unordered pair and observing that no later decision uses the choice.

Conditional on the full transcript, \(S_n(i)\) is a known shift plus a binomial with parameters \(G,1/2\), where \(G\) is the number of retained blocks. In particular
\[
 \operatorname{Var} S_n(i)\ \ge\ \mathbb E\,\operatorname{Var}(S_n(i)\mid\text{transcript})
 = \tfrac14 \mathbb E G \ \ge\ (c_3/4)\sqrt n .
\]
This proves (1). In fact, since \(G\le n/h=O(N)\), the expectation lower bound forces \(G\ge c_4N\) with probability bounded below. On that event a binomial point-mass bound shows that any interval of length \(o(n^{1/4})\) has conditional probability \(o(1)\). Thus no deterministic centers give \(o(n^{1/4})\) concentration in probability; this does not assert the precise fluctuation scale or law.
