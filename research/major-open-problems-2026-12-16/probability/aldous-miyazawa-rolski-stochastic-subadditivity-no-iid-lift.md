# Stochastic batch subadditivity does not imply an i.i.d. deterministic lift

[Aldous–Miyazawa–Rolski (2001), §5, printed p. 631, PDF p. 11, first discussion item](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/12F1B55C700A701D45D1D890EDA69E22/S0021900200018799a.pdf/on_the_stability_of_a_batch_clearing_system_with_poisson_arrivals_and_subadditive_service_times.pdf#page=11) assert that a stochastically subadditive random batch service kernel can be represented in law by a deterministic subadditive function on an enlarged space of independent, identically distributed task types. The assertion fails, even for strictly positive service times ordered by batch inclusion. Here the stochastic subadditivity is the usual order comparing the union's marginal duration with the sum of the two independent service durations; the counterexample also permits overlapping sets in this comparison. The main deterministic result of the 2001 paper is unaffected.

## 1. Three tasks obstruct any simultaneous lift

Every task has the same original type. To serve \(n\) tasks sample a fresh duration in law
\[
 T_n=2n+Z_n,\qquad
 Z_0=0,\quad
 Z_1\sim\operatorname{Bernoulli}(1/2),\quad
 Z_2\sim2\operatorname{Bernoulli}(1/4),\quad
 Z_3\sim\operatorname{Bernoulli}(5/8),\quad
 Z_n=0\ (n\ge4).
 \tag{1}
\]
Each law is stochastically dominated by the sum for a disjoint partition: the only nontrivial splits are \(2=1+1\) and \(3=1+2\). In the first case \(Z_2\le_{\rm st}Z_1+Z'_1\), with the same probability \(1/4\) of taking the value 2 and otherwise no positive \(Z_2\) mass. In the second case
\[
 \Pr(Z_1+Z'_2\ge1)=1-(1-1/2)(1-1/4)=5/8,
\]
so \(Z_3\le_{\rm st}Z_1+Z'_2\); the only positive level of \(Z_3\) is 1. Here primes mean independent samples. All other nontrivial disjoint splits have union size at least four, for which the residual on the left is zero; a split with empty set is equality. If two batches overlap, their total baseline exceeds the union baseline by at least 2, and all union residuals are at most 2. Thus these inequalities then hold even for arbitrary dependence of the service samples. The laws for distinct positive sizes have ordered supports, so stochastic monotonicity also holds, and service times are positive for every nonempty batch.

Suppose now there are i.i.d. enlarged types \(\widehat X_i\) and a measurable pathwise subadditive service function producing the laws (1). Write \(U_i=\widehat s(\widehat X_i)-2\), so the three \(U_i\) for \(i=1,2,3\) are independent Bernoulli \((1/2)\), and write
\[
 H_{ij}=\widehat s(\widehat X_i,\widehat X_j)-4,\qquad
 H=\widehat s(\widehat X_1,\widehat X_2,\widehat X_3)-6.
\]
Use the multiset convention of the original model. By subadditivity \(H_{ij}\le U_i+U_j\) almost surely. The probability that \(H_{ij}=2\) is \(1/4\), the same as the probability \(U_i=U_j=1\); the former event is included in the latter and hence agrees with it up to null sets. Since \(H_{ij}\) has only the two possible values 0 and 2, on one probability-one event we thus have \(H_{ij}=2U_iU_j\) simultaneously for all three pairs.

For each split of the triple into a pair and a singleton, subadditivity now entails
\[
 H\le 2U_iU_j+U_k,\qquad \{i,j,k\}=\{1,2,3\}.
\]
If at most one \(U_i\) is 1, some right side is zero. Thus
\(\Pr(H=1)\le\Pr(\sum_iU_i\ge2)=1/2\), contrary to its required value \(5/8\). This argument uses only marginal law identity for each batch size, not a requirement that different hypothetical service times share any particular prescribed random coupling. The obstruction already works if only consecutive blocks may be partitioned: the two inequalities for \(12+3\) and \(1+23\) already rule out all outcomes with at most one singleton high.

## 2. The regenerative stability criterion can be used directly

There is no need for such a lift in the question of finite expected regeneration time for stochastic CLEAR. Suppose the input is Poisson of rate \(\lambda\), with independent identically distributed types, and a batch duration is sampled from a measurable kernel on its type multiset by a fresh independent seed. Assume durations are finite almost surely and the kernel is subadditive in stochastic order for disjoint tasks. Set \(f(b)=\mathbb E Y_b\) for \(Y_b\) the duration averaged over \(b\) fresh types and its fresh seed. If \(f(1)<\infty\), then \(f\) is finite and subadditive, and set \(\rho=\lambda\inf_{b\ge1}f(b)/b\). Exactly as for deterministic durations, a calendar-time empty-to-empty cycle has finite expectation **if and only if** \(f(1)<\infty\) and \(\rho<1\). This replaces the erroneous lifting shortcut for this criterion; it is not a claim of an equivalent deterministic model.

Indeed, observe the arrival count \(A_j\) during service \(j\), with \(A_0=0\). The next service has size \(\max(1,A_j)\) and its type list is fresh i.i.d. conditional on that size: the preceding service duration and its arrival epochs do not involve the new types. The next count is therefore the same Poisson mixture as in [AMR Lemma 2.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/12F1B55C700A701D45D1D890EDA69E22/S0021900200018799a.pdf/on_the_stability_of_a_batch_clearing_system_with_poisson_arrivals_and_subadditive_service_times.pdf#page=4), with random parameter \(\lambda Y_{\max(1,A_j)}\). If \(\rho<1\), its mean is at most \(u A_j\) for all sufficiently large \(A_j\), where \(u<1\). The stopped linear drift gives finite expected sum of counts before reaching a fixed finite set, bounded by \(A_0/(1-u)\) if started above that set. From any state in the finite set, the chance to reach zero on the next step is uniformly positive, because each mixture has a strictly positive zero probability. An unsuccessful step has bounded expected size before the next finite-set trial. Consequently the expected sum of batch sizes to hit zero is finite, including the unit batch started at an empty buffer. The bound \(f(b)\le b f(1)\) gives finite expected total service time; the independent exponential idle gap has finite mean. The standard regenerative stationary construction therefore applies, with a nonarithmetic cycle length from the idle gap.

Conversely, finite expected cycle time includes the first single-task duration, so \(f(1)<\infty\). For the busy segment of one cycle let \(H\) be its number of services, \(b_j\) their sizes, \(S_j\) their durations, and \(J=\sum_{j\le H}b_j\) the total jobs served. There is one initial arrival, and the remaining served jobs are exactly the arrivals during these services. The event that service \(j\) takes place is decided before that service's arrivals; Poisson compensation or conditional means and monotone summation give
\[
 \mathbb E J=1+\lambda\mathbb E\sum_{j\le H} S_j<\infty .
\]
Conditional on the past counts and \(b_j\), the expectation of \(S_j\) for that service is \(f(b_j)\ge(\rho/\lambda)b_j\). Thus \(\mathbb E J\ge1+\rho\,\mathbb E J\), which forces \(\rho<1\). This is only the calendar regenerative criterion; the deterministic pathwise supercritical proof based on Kingman is not transferred to laws satisfying just separate stochastic-order inequalities.

**Priority.** The exact i.i.d.-lift claim is the first item of AMR §5 on the printed page; it is not their separate constant-competitive question later in §5. The counterexample was not located in targeted title/author/erratum searches. The first-moment criterion in §2 is a direct repair using AMR's original regenerative method and its Poisson mixture, not a new deterministic stability theorem.
