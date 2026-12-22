# Kahn–Saks monotonicity is closed under ordinal sums

Research manuscript. Not externally refereed.

**Theorem.** For a nonempty finite poset \(P\), write \(F_P(t)=\Omega(P,t)\) for the number of weakly order-preserving maps to \(\{1,\ldots,t\}\). The class of posets for which \(F_P(t)/t^{|P|}\) is nonincreasing at all positive integers is closed under disjoint unions and ordinal sums. In particular, the Kahn–Saks order-polynomial monotonicity conjecture holds for every finite series–parallel poset. For such a poset it is strictly decreasing at every step unless the poset is an antichain.

More generally, all series/parallel compositions of any proved base posets are covered. This includes compositions of skew-shape cell and circular fence posets, independently of whether the resulting order polynomial has positive coefficients.

**Source and prior.** This is the conjecture in [Stanley, *Enumerative Combinatorics*, vol. 1, second edition (2012), Exercise 3.163(b), p.446 of the author PDF](https://math.mit.edu/~rstan/ec/ec1.pdf#page=447), credited to Kahn and Saks in [the solution p.515](https://math.mit.edu/~rstan/ec/ec1.pdf#page=516); it is distinct from their balance and log-concavity questions. Stanley proves eventual monotonicity in part (a). [Chan–Pak–Panova, *Effective Poset Inequalities*, Conjecture 4.12 and Proposition 4.14](https://arxiv.org/pdf/2205.02798#page=14) state the conjecture and prove monotonicity along integer multiples. [Ferroni–Morales–Panova, *Skew shapes, Ehrhart positivity, and beyond*, §§8.5, 8.7](https://doi.org/10.1112/plms.70204) deduce monotonicity from coefficient positivity for skew shapes and emphasize that series–parallel posets need not have this positivity. Their Corollary 5.1 and Theorem 7.7 cover fence and circular fence coefficient positivity. In fact the ordinal sum of the singleton and four-element antichain has order polynomial \(\sum_{j=1}^t j^4=t^5/5+t^4/2+t^3/3-t/30\). Targeted searches did not locate the closure theorem. This does not resolve the unrestricted conjecture.

## 1. A discrete convolution lemma

Let \(F_i:\mathbb Z_{\ge0}\to[0,\infty)\), \(1\le i\le m\), be nondecreasing, with \(F_i(0)=0\), \(F_i(1)>0\), and \(F_i(k)/k^{d_i}\) nonincreasing on positive integers for real \(d_i>0\). Put \(a_i(k)=F_i(k)-F_i(k-1)\) for \(k\ge1\) and \(d=\sum_i d_i\). Then
\[
 H(t)=\sum_{\substack{k_1,\ldots,k_m\ge1\\ \sum_i(k_i-1)\le t-1}}\prod_i a_i(k_i)
 \quad\text{satisfies}\quad
 H(t+1)\le (1+1/t)^d H(t).                                      \tag{1}
\]
If \(m\ge2\) and all increments are strictly positive, (1) is strict.

Fix \(t\ge1\). Write \(c=t\log(1+1/t)\), \(L=(1+1/t)^d-1\), and \(w_i=d_i/d\). Consider a boundary tuple in \(H(t+1)-H(t)\); set \(r_i=k_i-1\), so \(\sum_i r_i=t\). If its product is positive, for each \(r_i>0\) the assumption gives
\[
 \frac{F_i(r_i)}{a_i(r_i+1)}
   \ge\frac{1}{(1+1/r_i)^{d_i}-1}
   \ge h\!\left(\frac{r_i}{c\,d_i}\right),
 \qquad h(x)=\frac{1}{e^{1/x}-1}\quad(x>0),\quad h(0)=0 .         \tag{2}
\]
For the last inequality, \(u\log(1+1/u)\) is strictly increasing on \(u>0\), so \(r_i\log(1+1/r_i)\le c\). If \(r_i=0\), both endpoints of (2) are zero since \(F_i(0)=0\); no division by a zero hazard is taken.

The function \(h\) is strictly convex: for \(x>0\), \(h'(x)>0\) and
\[
 (\log h')'(x)=-\frac2x+\frac{1}{x^2}\coth\frac{1}{2x}>0
\]
by \(y\coth y>1\) for \(y>0\). It extends continuously and convexly to 0 since \(h(x)\to0\) there. Thus (2) and Jensen give
\[
 L\sum_i w_i\frac{F_i(r_i)}{a_i(r_i+1)}
 \ \ge\ L h\!\left(\frac{t}{c\,d}\right)=1.                      \tag{3}
\]
Multiplying by the product of increments yields
\[
 \prod_i a_i(k_i)\le L\sum_i w_i F_i(k_i-1)\prod_{j\ne i}a_j(k_j).
                                                                    \tag{4}
\]
The right-hand side is nonnegative, so (4) also holds when some increment vanishes. For each fixed \(i\), summing its term in (4) over the boundary tuples gives exactly \(H(t)\): hold the other \(k_j\)'s fixed, then expand \(F_i(k_i-1)\) as the sum of all \(a_i(\ell)\) with \(1\le\ell\le k_i-1\). The boundary equality makes this precisely the remaining budget in \(H(t)\); if \(k_i=1\) the sum is empty. This proves (1).

For \(m\ge2\) and positive increments, the tuple \(r_1=t\), \(r_i=0\) for \(i>1\) has strictly positive product and gives a strict Jensen inequality in (3). Strict convexity at a mixture of zero and a positive argument follows by applying strict convexity in the interior to a smaller positive argument and then the convexity bound on the chord from zero. Thus (1) is strict.

## 2. Ordinal sums and the stated cases

For a sequence of nonempty posets \(P_1,\ldots,P_m\), the ordinal sum puts every element of \(P_i\) below every element of \(P_j\) when \(i<j\). Choose a weakly order-preserving map \(g_i\) with maximum value exactly \(k_i\) on each component, in \(a_i(k_i)\) ways for \(F_i=F_{P_i}\). Add \(\sum_{j<i}(k_j-1)\) to its labels on \(P_i\). The maximum on all preceding components is \(1+\sum_{j<i}(k_j-1)\) for \(i>1\), and the smallest allowed value on \(P_i\) is exactly this maximum because the inequalities are weak. Hence the combined map is order preserving with maximum \(1+\sum_{j\le m}(k_j-1)\). Conversely, subtracting one less than the preceding maximum at each stage recovers the \(g_i,k_i\) uniquely. Thus the ordinal-sum count equals \(H(t)\) in (1). Disjoint unions multiply the counts and add the denominator exponents.

A singleton has \(F(t)=t\). This proves the full series–parallel case by the defining operations. Each nonempty poset has \(a_i(k)>0\) since the constant value \(k\) is an admissible new map. Every non-antichain series–parallel poset has an ordinal-sum node with at least two nonempty children in a series/parallel construction, so strictness there propagates through the remaining products or ordinal sums. Antichains give ratio one identically.
