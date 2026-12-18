# Supercritical batch clearing: pathwise escape and its full phase profile

[David Aldous, Masakiyo Miyazawa and Tomasz Rolski, *J. Appl. Prob.* 38 (2001), 621–634](https://doi.org/10.1239/jap/1005091027) study Poisson input and deterministic subadditive batch service. They already distinguish calendar-time stationarity from recurrence of the embedded chain. On [printed p. 630, PDF p. 10](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/12F1B55C700A701D45D1D890EDA69E22/S0021900200018799a.pdf/on_the_stability_of_a_batch_clearing_system_with_poisson_arrivals_and_subadditive_service_times.pdf#page=10) they state a partial result for embedded transience (Proposition 3.2, with an additional lower-tail Laplace bound). Below, the embedded chain is transient throughout \(\rho>1\) and in fact its successive size ratio tends almost surely to \(\rho\). The same argument identifies the entire calendar-time oscillation for their CLEAR policy. It does not revisit their calendar-time stationarity theorem, the critical embedded chain, or the competitive policy design question in §5.

**Model.** Start empty. Jobs arrive at epochs with locally finite count \(N(t)\), indexed in order by types \(X_1,X_2,\dots\). A single server works on one fixed batch at a time, with every completed batch departing in full and no loss or abandonment. A finite multiset \(B\) of job types takes deterministic time \(s(B)\ge0\), where \(s(\varnothing)=0\) and \(s\) is measurable and subadditive on unions of batches as in (1.1) of the paper. Monotonicity is not required. Under **CLEAR**, at each new service the server takes every waiting job into the next batch, waiting for an arrival if necessary. Write \(L(t)\) for the total number of jobs still present, including the batch in service, immediately after any events at \(t\).

Suppose \(N(t)/t\to\lambda\in(0,\infty)\) almost surely, and the type sequence is stationary ergodic with \(\mathbb E s(\{X_1\})<\infty\). In particular this covers the original independent Poisson and i.i.d.-type model. Independence of the arrival clock from the types is not required for the pathwise statements. Put
\[
 \beta=\inf_{m\ge1}\frac{\mathbb E s(X_1,\ldots,X_m)}m,\qquad \rho=\lambda\beta .
\]
For the original model this is exactly the paper's congested traffic intensity (2.8).

**Theorem.** If \(\rho>1\), there is a deterministic \(c>0\) such that, on a single event of probability one, every batch-selection policy as above has \(\liminf_{t\to\infty}L(t)/t\ge c\). This conclusion even permits a clairvoyant selection rule on the same input. For CLEAR, if \(\gamma_n\) and \(b_n\) are the start epoch and size of batch \(n\), then almost surely, as \(n\to\infty\),
\[
 \frac{b_{n+1}}{b_n}\longrightarrow\rho,\qquad
 \frac{\gamma_{n+1}}{\gamma_n}\longrightarrow\rho,\qquad
 \frac{b_n}{\gamma_n}\longrightarrow \lambda(1-\rho^{-1}) .
 \tag{1}
\]
The cluster set of \(L(t)/t\) as calendar time tends to infinity is exactly
\[
 \boxed{\quad[\lambda(1-\rho^{-1}),\,\lambda(1-\rho^{-2})]\quad}.
 \tag{2}
\]
In the original model, the number \(A_n\) of arrivals during service \(n\) is eventually \(b_{n+1}\). Its irreducible Markov chain is transient for every \(\rho>1\) with the single-service mean finite, and \(n^{-1}\log A_n\to\log\rho\) almost surely. No exponential moments are needed.

## 1. Two simultaneous laws for the input

Use \(s_{j,k}=s(X_{j+1},\ldots,X_k)\) and \(D_i=s(\{X_i\})\). The subadditive array \(s_{j,k}\) is stationary over the ergodic type shift, nonnegative, and integrable by \(s_{j,k}\le\sum_{i=j+1}^{k}D_i\). [Kingman's subadditive ergodic theorem](https://doi.org/10.1111/j.2517-6161.1968.tb00749.x) gives
\[
 s_{0,k}=\beta k+o(k)\qquad\text{almost surely}.
 \tag{3}
\]
We also have a uniform form on blocks occupying a fixed positive fraction of their ending index: for every \(\epsilon>0\), almost surely
\[
 \sup_{0\le j\le(1-\epsilon)k}
 \left|\frac{s_{j,k}}{k-j}-\beta\right|\longrightarrow0 .
 \tag{4}
\]
For the lower bound use \(s_{j,k}\ge s_{0,k}-s_{0,j}\). The errors in (3) are \(o(k)\) uniformly over \(j\le k\), since finitely many initial errors are bounded and every remaining error is bounded by arbitrarily small constant times \(j\).

For the upper bound fix a positive integer \(m\) and partition the block \(\{j+1,\ldots,k\}\) into length-\(m\) blocks on one of the \(m\) grid offsets; serve the at most \(2m\) boundary jobs singly. Apply subadditivity for each offset and average over them. Each length-\(m\) sliding subblock wholly inside the given block occurs in exactly one offset. Thus for \(k-j\ge m\),
\[
 s_{j,k}\le \frac1m\sum_{i=j}^{k-m}s_{i,i+m}
                    +2m\max_{1\le i\le k}D_i .
 \tag{5}
\]
The sliding costs form a stationary ergodic integrable sequence for the one-step shift, so their prefix sums equal their means times length plus \(o(k)\); differences of prefix sums give the same \(o(k)\) error uniformly for the displayed intervals. This averaging over offsets avoids assuming that the \(m\)th power of the shift is ergodic. Integrability and stationarity imply \(\sum_i\Pr(D_i>\eta i)<\infty\) for each \(\eta>0\), so \(\max_{i\le k}D_i=o(k)\) almost surely. Divide (5) by \(k-j\ge\epsilon k\), let \(k\to\infty\), and then take the infimum over integers \(m\). This proves (4). All the needed input laws hold on one event, by using countably many \(m\), thresholds and \(\epsilon\)'s. In particular, (4) can be evaluated at the adaptive service blocks; there is no assertion of fresh input conditional on their stopping endpoints.

## 2. A pathwise throughput obstruction for every policy

At time \(t\) partition the first \(N(t)\) arrivals into already completed batches and unfinished singletons. Their original single-server service times for completed batches sum to at most \(t\). Subadditivity therefore gives, for any fixed \(K>0\),
\[
 s_{0,N(t)}\ \le\ t+\sum_{\substack{i\le N(t)\\i\ {\rm unfinished}}}D_i
      \ \le\ t+K L(t)+\sum_{i\le N(t)}D_i\mathbf 1_{\{D_i>K\}} .
 \tag{6}
\]
In particular a batch being served but not completed uses only the unfinished-singleton term in this inequality. On the probability-one input event, (3) and the rate limit give \(s_{0,N(t)}/t\to\rho\), while the ergodic theorem gives the last sum divided by \(t\) tending to \(\lambda\mathbb E[D_1\mathbf1_{\{D_1>K\}}]\). Take \(K\) large enough to make this number less than \((\rho-1)/2\). Equation (6) holds for **every** completed-batch partition of the arrivals on that same input path. It gives the asserted simultaneous lower bound, for example \(c=(\rho-1)/(2K)\).

## 3. Exact CLEAR dynamics

Set \(J_n=N(\gamma_n)\), \(J_0=0\); CLEAR serves the consecutive block of job indices \(J_{n-1}+1,\ldots,J_n\), so \(b_n=J_n-J_{n-1}\). The epochs tend to infinity because each batch is nonempty, \(\gamma_n\) is no earlier than arrival \(n\), and the arrival count is locally finite. By §2 every sufficiently late time has positive total queue, even immediately after a completed service. Thus there are eventually no idle gaps between services; the size of the new batch at its start is \(L(\gamma_n)=b_n\) for all sufficiently large \(n\). To see that zero services do not interfere with this statement, a CLEAR batch of zero duration would clear every job present at that epoch; all arrivals at the epoch are included at the start, so this would leave an empty state, impossible after the linear lower bound holds. In the original simple Poisson model there are also almost surely no arriving jobs simultaneous with the end of a positive-duration service, by independence of future Poisson increments.

Since \(b_n\ge c'\gamma_n\) for any fixed \(0<c'<c\) eventually, and \(J_n/\gamma_n\to\lambda\), the \(n\)th block is macroscopic relative to its ending index. Equation (4) with fixed sufficiently small \(\epsilon>0\) gives for its duration \(S_n=s_{J_{n-1},J_n}\)
\[
 S_n/b_n\longrightarrow\beta.
\]
For all large \(n\), \(\gamma_{n+1}=\gamma_n+S_n\). In particular \(\gamma_{n+1}=O(b_n)\). Subtract the two arrival-count laws to get
\[
 b_{n+1}=N(\gamma_{n+1})-N(\gamma_n)=\lambda S_n+o(b_n)
             =(\rho+o(1))b_n .
\]
The increments of \(b_n\) are eventually positive, and
\[
 \frac{\gamma_{n+1}-\gamma_n}{b_{n+1}-b_n}\longrightarrow
 \frac{\beta}{\rho-1}.
\]
Stolz–Cesàro gives \(\gamma_n/b_n\to\beta/(\rho-1)\); this and the ratio of the \(b_n\)'s give all of (1).

For \(\gamma_n\le t<\gamma_{n+1}\), before the simultaneous completion of the entire incumbent batch, the number present is \(b_n+N(t)-N(\gamma_n)\). Uniformly over this interval the errors \(N(t)-\lambda t=o(t)\) and (1) imply
\[
 \frac{L(t)}t=\lambda-\frac{\lambda}{\rho(t/\gamma_n)}+o(1).
 \tag{7}
\]
Indeed \(\inf t\ge\gamma_n\to\infty\), and \(1\le t/\gamma_n\le\gamma_{n+1}/\gamma_n\to\rho\). The increasing continuous right side as \(t/\gamma_n\) runs from \(1\) to \(\rho\) gives (2). Every interior value is attained along \(t=u\gamma_n\) for its fixed \(1<u<\rho\); the left endpoint uses starts, and the right endpoint uses times approaching the next completion from below. For the Poisson embedded chain, use original (2.1) and the absence of eventual idle gaps. Its transition probabilities are the Poisson mixtures of the original Lemma 2.1, with the factor \(\lambda\) in their parameter. State 0 can reach all states since \(P(D_1>0)>0\), and every state can reach 0 since finite-size service is finite almost surely. Thus \(A_n\to\infty\) from empty implies transience of the original irreducible chain, not just absence of a finite-mean calendar-time regenerative cycle.

**Scope and prior.** The novel target is the full strictly supercritical embedded regime left partial by [AMR Proposition 3.2, printed p. 630](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/12F1B55C700A701D45D1D890EDA69E22/S0021900200018799a.pdf/on_the_stability_of_a_batch_clearing_system_with_poisson_arrivals_and_subadditive_service_times.pdf#page=10), and the stronger sample-path statements (1)–(2). We do not assert their separate sufficient Laplace hypothesis automatically holds. Targeted title, author and proposition searches did not locate later proofs of this exact full embedded transience or phase profile; the textbook subadditive ergodic theorem is the principal tool. For \(\rho=1\) the source already points out that embedded-chain positive recurrence may differ from calendar-time stationarity, even in the additive case. Nothing here claims an answer at criticality or to the authors' §5 constant-competitive problem.
