# Bounds and the dense asymptotic for the Barak–Erdős longest-path variance

Draft, 19 December 2026. In the Barak–Erdős directed graph on \([n]\), join \(i\) to \(j>i\) independently with probability \(p\). Let \(L_n\) be the longest-path length (the difference between edge and vertex counts is immaterial), \(C(p)\) the speed and \(D(p)\) the variance per unit time in the known CLT. Write \(q=1-p\) and
\[
 u(p)=\prod_{j\ge1}(1-q^j),\qquad \lambda(p)=u(p)^2.
\]
We prove
\[
 \boxed{\quad p(1-p)\,\lambda(p)\,C(p)\ \le D(p)\le C(p)(1-C(p)).\quad} \tag{1}
\]
In particular \(D(p)\sim1-p\) in the dense limit \(p\uparrow1\), and \(D(p)\le(e+o(1))p\) as \(p\downarrow0\). No exact sparse equivalent nor exact fixed-\(p\) expression is claimed.

**Primary scope.** [Foss–Konstantopoulos–Mallein–Ramassamy, *Limit theorems in Barak–Erdős directed random graphs* (2024), §11, printed pp. 163–164](https://pure.hw.ac.uk/ws/portalfiles/portal/141236438/24-PS28.pdf#page=99) explicitly notes lack of bounds for the variance parameter in Theorem 6.10. Their theorem parameterizes the limit as \(D(p)=\lambda(p)\sigma^2(p)\), where \(\sigma^2(p)\) is the cycle reward variance, and their (9) gives the above skeleton density \(\lambda\). Thus (1) also bounds their cycle parameter on dividing by \(\lambda\). The infinite-bin representation is their §2.2, from [Foss–Konstantopoulos (2003)](https://www.math-mprf.org/journal/articles/id979/), and the sparse speed \(C(p)/p\to e\) is Newman's (see their §5). Prior functional CLTs are not claimed as new. The proof uses deletion sensitivity in independent **rank** inputs, not deletion of a graph vertex or edge.

## 1. Independent ranks and the one-update comparison

For each new vertex, order existing vertices by decreasing length of their longest path ending there, break ties deterministically, and let its rank input \(\xi_i\) be the first successful Bernoulli edge in this order, padded by independent dummy trials. These are iid geometric-\(p\) variables on \(\{1,2,\ldots\}\). Represent past vertices by one ball each in the bin of that longest-path length; the update puts a ball one bin right of the \(\xi_i\)-th ranked ball. Start with infinitely many dummy balls in bin \(-1\), with all lower bins occupied but never selected by a finite rank, no actual vertices, and front \(-1\); a failed search among actual vertices then deposits a ball at zero. The front displacement \(H_n\) after \(n\) updates is \(L_n+1\) when path lengths count edges. Occupied bins form an unbroken left half-line, since insertion is immediately to the right of an occupied bin.

For states \(X,Y\), compare cumulative counts of balls at or above \(k\) for every \(k\). This is the coordinatewise order of ranked ball positions. Applying the same rank update preserves order: it chooses source positions in the same order, adds one in the same order, and preserves every cumulative comparison. The maps commute with translation. Moreover, a single insertion yields a state between \(X\) and its unit right shift: at each affected cutoff \(k\), its added one ball is bounded by the extra count at old bin \(k-1\), which is occupied because \(k\) is at most the insertion bin. Infinite counts cause no difficulty. Propagating the order under all later updates shows that deleting the \(i\)-th update changes final displacement by \(d_i\in\{0,1\}\). Also moving an input rank to a smaller integer can only increase the future front. Replacing one coordinate changes \(H_n\) by at most one, since both outcomes are within one of their common removal baseline.

## 2. Upper variance by removal and tensorization

Conditional on all rank inputs except \(i\), let \(m_i\) be the probability that \(d_i=1\). The corresponding conditional variance of \(H_n\) is \(m_i(1-m_i)\). The deletion sequence has the same iid law with length \(n-1\), so \(\mathbb E m_i=a_n:=\mathbb E H_n-\mathbb EH_{n-1}\), independently of \(i\). Efron–Stein tensorization and Jensen yield
\[
 \operatorname{Var}H_n\le \sum_{i=1}^n\mathbb E[m_i(1-m_i)]
 \le n\,a_n(1-a_n). \tag{2}
\]
For \(p\) fixed, \(H_n/n\to C(p)\) in expectation by the known law of large numbers and \(0\le H_n\le n\). Its CLT and the bounded-differences concentration around its mean give \(\operatorname{Var}H_n/n\to D(p)\). Explicitly the centered-by-mean, \(\sqrt n\)-scaled variables have a common sub-Gaussian tail; tightness of the centered-by-\(nC(p)\) variables then bounds the deterministic centering differences on this scale, yielding uniform integrability of their squares and convergence of both first and second moments. Take Cesàro means in (2) divided by \(n\), and use concavity of \(a(1-a)\) and \(N^{-1}\sum_{n\le N}a_n\to C(p)\). This proves the upper bound without assuming that any particular sequence of instantaneous means is monotone.

## 3. Lower variance by a persistent one-step discrepancy

Reveal the independent ranks in order and take the Doob martingale for \(H_n\). Suppose the front immediately before input \(i\) contains exactly one ball. The choice \(\xi_i=1\) advances the front by one, and any \(\xi_i\ge2\) cannot advance it. The former state dominates the latter by the rank monotonicity above, so the final difference under common future ranks is always nonnegative. It is exactly one on the independent event
\[
 \xi_{i+j}\le j\quad(1\le j\le n-i), \tag{3}
\]
whose probability is at least \(u(p)\). In fact on (3), all future balls are inserted strictly above the respective time-\(i\) fronts, and their entire profiles relative to those fronts coincide. Inductively at update \(j\) a rank at most \(j-1\) selects one of the \(j-1\) identical new-profile balls, and rank \(j\) selects the old front in both states. This proves persistence despite unrelated configurations below the fronts.

Conditionally on the past, the conditional means of \(H_n\) under \(\xi_i=1\) and \(\xi_i\ge2\) consequently differ by at least \(u(p)\) when the front is unique. The squared Doob increment has conditional expectation at least \(p q u(p)^2\) on this event, by projecting onto the two-valued indicator of \(\xi_i=1\). Every advance at the preceding update creates a unique front, so summing the orthogonal increments gives
\[
 \operatorname{Var}H_n\ge p q u(p)^2\,\mathbb EH_{n-1}.
\]
Divide by \(n\) and take the limit to obtain (1). For \(p\uparrow1\), \(u(p)\to1\), \(C(p)\ge p\) since every rank-one input advances, and \(C(p)(1-C(p))\le1-p\). The lower and upper limits after division by \(1-p\) are therefore both one.