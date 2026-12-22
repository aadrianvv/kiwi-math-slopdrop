# Bounded cut ratio does not control absorption in a downward chain

[Aldous–Fill Open Problem 9.27, §9.6.3](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=332), attributed there to Gil Kalai (Chapter 9 dated April 21, 1995), allows any Markov chain on \(\{1,\ldots,n\}\) with \(p(1,1)=1\) and \(p(i,j)=0\) whenever \(i\ge2\) and \(j\ge i\). It sets
\[
 \kappa=\max_{\varnothing\ne A\subseteq\{2,\ldots,n\}}
 \frac{|A|(n-|A|)}{n\sum_{i\in A,j\notin A}p(i,j)}
\]
and asks for a polynomial bound on \(\max_i E_i T_1\) in \(\kappa\log n\). The denominator is the raw outward transition weight with the factor \(n\), not stationary flow; the maximum is over **all** nonempty subsets omitting 1. The answer is negative even when \(\kappa\le6\): along explicit examples with a fixed sparse transition rule, \(\max_i E_i T_1\ge c\sqrt n\). More generally, for each \(\eta<1\) one can have \(\max_i E_i T_1\ge c_\eta n^\eta\) with a fixed \(\kappa\le C_\eta\). Targeted searches for the named problem, the directed cut normalization, and counterexamples did not locate an earlier solution.

## Construction

Fix \(0<p<1/2\), let \(q=1-p\), and take integers \(K,T\). In addition to the sink 1, take states \((t,w)\) with \(1\le t\le T\) and \(w\) a binary word of length \(0,\ldots,K-1\). Thus \(n=1+T(2^K-1)\). At \(t=1\) move to 1 with probability one. At \(t>1\) the time coordinate decreases by one at every nonsink move:
* with probability \(p\), append one fair bit to \(w\) if \(|w|<K-1\); if \(|w|=K-1\) move to the sink;
* with probability \(q\), erase the last bit of \(w\), retaining the empty word if already empty.

Place the sink first and order all other labels by increasing \(t\), arbitrarily within each layer. Every nonsink transition strictly decreases the label, including the root word's same-word move, since its layer decreases. The maximal nonsink outdegree is three. All chains are absorbed in at most \(T\) steps.

## Every cut has large raw outward weight

Send one unit of auxiliary flow from every nonsink state to 1 by always taking the appending move, splitting the flow equally between the two children where applicable, and going directly to 1 at a leaf or at layer 1. These routing probabilities are not asserted to be the original Markov probabilities. A specified state \((t,w)\) can be reached by this flow only from a state \((t+\ell,w')\) where \(w'\) is the prefix of \(w\) shorter by \(\ell\). There is at most one such source for each \(\ell\ge0\), and it contributes \(2^{-\ell}\). Hence at most 2 units of all-source flow pass through any nonsink state. An appending edge to a child carries at most one unit and has true transition probability \(p/2\); a leaf edge to the sink carries at most two and has probability \(p\); a layer-1 sink edge carries at most two and has probability one. There is no route flow on the other edges. Thus on each directed edge the routed amount is at most \((2/p)p(i,j)\).

For any nonempty \(A\) omitting 1, the \(|A|\) units born there each cross its outward cut at least once. In particular
\[
 \sum_{i\in A,j\notin A}p(i,j)\ge (p/2)|A|.
\]
This proves \(\kappa\le2/p\) over every subset in the original definition; no induced-chain, stationary, or initial-distribution restriction is used.

## A long waiting time from the top root

Start from \((T,\varnothing)\). Ignoring the countdown, the rank \(k=K-|w|\) starts at \(K\), moves down with probability \(p\) and up with probability \(q\), with the up move holding at \(K\). Rank 0 absorbs. If \(\widetilde \tau_0\) is its first hit of 0, the actual absorption time has law \(\min(\widetilde \tau_0,T)\).

Put \(\rho=p/q<1\). Once the rank departs \(K\) down to \(K-1\), its chance of hitting zero before returning to \(K\) is
\[
 \frac{\rho^{K-1}-\rho^K}{1-\rho^K}
 =\frac{\rho^{K-1}}{1+\rho+\cdots+\rho^{K-1}}
 \le\rho^{K-1}
\]
by the elementary biased gambler's ruin formula. There are at most \(T\) possible departure times by step \(T\), each with the same conditional bound by the strong Markov property. Consequently \(P(\widetilde\tau_0\le T)\le T\rho^{K-1}\). Choose \(T=\lfloor\rho^{-(K-1)}/4\rfloor\) and take \(K\to\infty\); then \(E T_1\ge3T/4\).

For each fixed \(p\), \(T\asymp_p(q/p)^K\) and \(n\asymp_p (2q/p)^K\), yielding
\[
 \max_i E_i T_1\ge c_p n^{\theta_p},
 \qquad \theta_p=\frac{\log(q/p)}{\log 2+\log(q/p)}.
\]
At \(p=1/3\) this gives \(\kappa\le6\) and \(\theta_p=1/2\). As \(p\downarrow0\), \(\theta_p\uparrow1\). Already the first fixed choice contradicts every polynomial bound in \(\kappa\log n\).