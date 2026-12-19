# Arbitrarily slow and oscillating critical positive-cookie walks

For any deterministic \(a_n\to\infty\), there is a deterministic identical cookie stack at every site of \(\mathbb Z\), with **nonincreasing, strictly positive drift strengths**, all right-step probabilities in \([1/2,3/4]\), and total drift \(\delta=1\), for which along deterministic \(n_j\to\infty\)
\[
      \sup_{0\le v\le T}\frac{|X_{\lfloor n_jv\rfloor}|}
                                     {\sqrt{n_j}\,a_{n_j}}\longrightarrow 0
         \quad\text{a.s. for every finite }T.                         \tag{1}
\]
If also \(a_n=o(\sqrt{\log n})\), the same example can be made to have a second deterministic subsequence \(m_j\) on which
\[
                         \frac{X_{m_j}}{\sqrt{m_j}\,a_{m_j}}
                            \ \longrightarrow\ +\infty\qquad\text{a.s.}    \tag{2}
\]
Thus no fixed enhancement of diffusive scaling is a universal nonzero scale for these critical walks.

This gives a negative answer to the **first** question in [Kosygina–Zerner Problem 6.4](https://arxiv.org/pdf/1204.1895#page=26), published 2013. They ask whether the finite-stack critical running-maximum limit persists under their (6.2), which includes stationary ergodic positive uniformly elliptic cookie environments and the finite mean of the last index of a cookie at distance at least \(\epsilon\) from \(1/2\) for each \(\epsilon>0\). The example meets every condition (and even has deterministic, hence iid, stacks). Here the finite-stack normalization is **\(\sqrt{n\log n}\)**, as in [Dolgopyat–Kosygina, Theorem 2](https://doi.org/10.1214/ECP.v17-2213); the \(a_n=\sqrt{\log n}\) case of (1) disproves extension of its nondegenerate limit. Their further question about removing positivity is conditional on a positive answer to the first, which already fails. This concerns the *scale*, not recurrence of the example: recurrence at \(\delta=1\) for positive cookies is prior (e.g. Kosygina–Zerner Thm 3.10). [Letterhos](https://arxiv.org/abs/2103.05570) uses sparse **negative** cookies to exhibit critical transience in a wider signed model; that is not this recurrent positive-cookie scaling failure. Targeted searches for same-scope answers to Problem 6.4 did not locate one.

## Two inputs and a local comparison

For bounded, uniformly elliptic stacks of deterministic total drift \(\delta_k<1\), the diffusive rescaling of \(X\) is tight on every ordinary compact time interval, by [Dolgopyat–Kosygina, Theorem 1](https://arxiv.org/abs/1201.0379). This is all that will be used of the perturbed Brownian limit. For a bounded uniformly elliptic stack of total drift exactly \(1\), their Theorem 2 gives the nondegenerate running Brownian maximum limit after scaling by \(b\sqrt{n\log n}\) for some \(b>0\) depending on the stack. In particular at time \(n\), on any scale \(\sqrt n\,a_n=o(\sqrt{n\log n})\), the rescaled location tends to \(+\infty\) in probability for this fixed stack (the Brownian maximum at time 1 has no atom at zero).

Let \(d_i=2p_i-1\) denote drift strengths. If two deterministic stacks differ by at most \(\eta\) in every drift coordinate, couple their laws by a common uniform variable at each time as long as they agree. The current cookie indices then coincide, and conditional disagreement at that step has probability at most \(\eta/2\). Thus path laws on the first \(N\) steps have total variation distance at most \(N\eta/2\). This estimate involves only coins actually sampled, not all potential site-index pairs.

## Recursive construction

Start with any finite positive nonincreasing prefix of total drift strictly below one (one first drift \(1/2\) is enough). At stage \(j\), a permanent prefix of total drift \(1-r_j\), \(r_j>0\), is fixed; its last strength is \(d>0\). Use that prefix with fair cookies thereafter as a temporary subcritical stack. By the first input, choose \(n_j\) beyond every earlier horizon so that this stack satisfies
\[
       \mathbb P\!\left(\max_{i\le jn_j}|X_i|
                    >\frac{\sqrt{n_j}\,a_{n_j}}{j}\right)<2^{-j}.
\]
Select an integer \(L_j\) so large that \(q_j=r_j/L_j<d/2\) and \(j n_j q_j<2^{-j}\). A temporary *critical* stack extends the prefix by \(L_j\) equal positive drifts \(q_j\), and then uses fair coins. If the second conclusion is wanted, use the critical input for this fixed temporary stack to choose \(m_j>j n_j\) with
\[
                    \mathbb P\!\left(X_{m_j}
                            < j\sqrt{m_j}\,a_{m_j}\right)<2^{-j}.
\]
If only (1) is wanted, take any \(m_j>j n_j\). Fix the next permanent block to agree with the temporary critical block except at its last coordinate, whose drift is \(q_j-r_{j+1}\) for some \(0<r_{j+1}<\min(q_j/2,2^{-j}/m_j)\). Repeat.

The final stack is nonincreasing, everywhere positive in drift, uniformly elliptic, and of total drift one since \(r_{j+1}<r_j/2\). Its drifts tend to zero, so the last \(\epsilon\)-cookie index is finite and deterministic as required in (6.2). For stage \(j\), all strengths beyond the old prefix are at most \(q_j\), so the total-variation comparison to the temporary subcritical stack through \(j n_j\) costs at most \(j n_jq_j/2<2^{-j}\). Relative to the temporary critical stack, the last coordinate of the new block changes by \(r_{j+1}\), and every later strength is at most that remaining total mass. Hence the comparison through \(m_j\) costs at most \(m_j r_{j+1}/2<2^{-j}\). The two failure bounds are summable for the final law; Borel–Cantelli proves (1) and, when selected, (2).
