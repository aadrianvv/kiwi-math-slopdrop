# Sharp online carpooling discrepancy at all horizons

**Research draft, 12 December 2026.** Proposed proof, without formal verification or external review.

At each step an unordered pair of distinct vertices in $[n]$ arrives. An online algorithm chooses which endpoint gains one and which loses one, starting with all scores zero. Write $x_i(t)$ for the scores and
$$
D_T=\max_{0\le t\le T}\max_i |x_i(t)|.
$$
Greedy gives the unit to the lower score, breaking ties arbitrarily.

**Theorem.** Fix $0<a\le1\le A<\infty$. Conditional on the entire history before each step, suppose every pair has probability in
$$
[a, A]/\binom n2.
$$
Uniformly for all integer $T\ge n$, the optimal order of $D_T$ is
$$
R=\min\left\{n,\ \log\log n+\left(\frac{\log T}{\log n}\right)^{1/3}\right\}.
$$
Greedy achieves $D_T\le C R$ with probability at least $1-n^{-3}$ for large $n$. Every online algorithm has $D_T\ge c R$ with probability $1-o(1)$. Constants may depend on $a,A$. This includes adaptive input laws satisfying the conditional bounds and randomized algorithms. The order also holds in expectation.

This answers [Nicola Wengiel, Question 4](https://arxiv.org/abs/2610.34410v1) for uniform edges and extends the horizon beyond $e^{cn}$. Wengiel's Remark 4 gives the horizon lower bound in the question's range. The proof builds on the spreading lemma of [Bansal, Prabhu, Singla and Sundaram](https://arxiv.org/abs/2609.21348v1) and the cubic excursions of Wengiel, Section 5. [Lei](https://arxiv.org/abs/2611.00388v1) gives a randomized $O((\log T)^{1/3})$ guarantee against arbitrary oblivious sequences. For random edges the factor $\log n$ inside our denominator matters.

The upper bound uses two ideas. Stopping at the target height makes quadratic energy effective even for a population highly skewed to one sign. Successively truncating that energy at geometrically spaced thresholds controls the population near the target. For very long horizons we replace this iteration by a convex minimization that makes collisions at crowded scores cost exactly zero in the potential.

## A deterministic witness

We recall the spreading argument in the special case needed here. If Greedy first reaches absolute score $U$, reflect all scores if necessary so one reaches $+U$. For any $1\le r\le\min(U,n)$, at some time up to this hit a set of $r$ scores has sum at least $r(U-r+1)$.

Indeed, maximize
$$
\sum_{i\in S}x_i(t)-k(U-k+1),\qquad k=|S|,
$$
over times up to the hit and $1\le k\le r$, taking the earliest maximizing time. The maximum is nonnegative, so the time is positive. If $k<r$, the last move must transfer a unit into $S$ from outside, or the same set at the preceding time does at least as well. Write $p$ for the receiver and $q$ for the sender. At the preceding time try both adding $q$ and removing $p$. Their two changes in the objective sum to $2+x_q(t)-x_p(t)\ge0$ by Greedy. When $k=1$ the empty candidate has value zero, so if the maximum is zero the addition works, and if positive the removal cannot work. In every case there is a nonempty earlier maximizer, a contradiction.

Taking $r=n$ rules out $U\ge n$ since the total score is zero. For $0\le b\le U/2$, put
$$
F_b=\sum_i (|x_i|-b)_+^2,\qquad N_b=\#\{i:|x_i|\ge b\}.
$$
Taking $r=\lfloor U/4\rfloor$ and using Cauchy–Schwarz shows that for $U\ge8$,
$$
\max_{t\ \text{up to the hit}} F_b(t)\ge U^3/128. \tag{1}
$$

## Excursions

We prove for constants $C_0,c_0>0$ and all integers $C_0\log\log n\le U\le n$ that
$$
\Pr(D_T\ge U)\le n(T+1)\exp(-c_0 U^3\log n). \tag{2}
$$
Set $L=U^3\log n$. Stop on first hitting $U$, including the hitting state. Until then all absolute scores are at most $U$. In each use of an excursion estimate we may also stop on failure of earlier bounds, again including the stopping state.

Here is the estimate. A process $F$ starting below $h$ with upward jumps at most $K$ and
$\mathbb E[e^{\lambda\Delta F}\mid\text{past}]\le1$ whenever $F\ge h$ before stopping reaches $H>h+K$ by the stop or time $T$, whichever comes first, with probability at most
$$
(T+1)e^{-\lambda(H-h-K)}.
$$
Start at each possible time of entry into $[h,h+K]$ and stop the exponential supermartingale upon falling below $h$, reaching $H$, or encountering either time limit. Conditional Markov bounds and a union bound give the assertion.

For integer $b\ge0$, convexity of $s\mapsto (|s|-b)_+^2$ shows that $F_b$ can increase only on a tie at absolute score at least $b$, and then by at most two. Unequal scores move closer together or swap. If $N_b\le q\le n/2$, an increase has probability at most $2Aq^2/n^2$. Pairing an absolute score above $b$ with one below $b$ decreases $F_b$ by at least one. As there are at least $F_b/U^2$ scores above $b$, this happens with probability at least $a F_b/(n U^2)$. Thus for $\lambda\ge1$ a sufficient condition for the exponential drift bound is
$$
F_b\ge K_0 e^{2\lambda} U^2 q^2/n,\qquad K_0=4A/a. \tag{3}
$$

## Iterated truncation for $U\le n^{9/10}$

We first show that for any fixed sufficiently small $\eta>0$, except with probability at most $(T+1)e^{-c_\eta n U^2}$, we have
$$
N_{b_0}\le\eta n,\qquad b_0=\lceil U/8\rceil,
$$
throughout the stopped process. If $F_0\ge \eta nU^2/128$, then for a uniform pair the mean squared difference is $2F_0/(n-1)$ by centering. Since differences have magnitude at most $2U$, the conditional probability of a difference of magnitude at least $\sqrt{\eta/128}\,U$ is bounded below by a positive constant depending on $a,\eta$. Call this lower probability bound $p$. On such a pair $\Delta F_0=2-2|x_i-x_j|\le-\sqrt{\eta/128}\,U$ for large $n$. Always $\Delta F_0\le2$. Choose a fixed $\lambda>0$ with $e^{2\lambda}-1<p/2$. For large $n$ we have $e^{-\lambda\sqrt{\eta/128}\,U}\le1/2$, giving the required exponential drift. Apply the excursion estimate up to $\eta nU^2/64$. Below this value $N_{b_0}\le\eta n$, as asserted.

Set $d_j=\lceil U/2^{j+4}\rceil$, $b_{j+1}=b_j+d_j$, and $q_0=\eta n$. Given $N_{b_j}\le q_j\le n/2$, (3) at tilt one and the excursion estimate imply, except with probability at most $(T+1)e^{-L}$,
$$
F_{b_j}\le K_0e^2 U^2 q_j^2/n+2+L.
$$
Here and below the probability refers to failure before or at the stop for earlier bounds. Since $d_j^2 N_{b_{j+1}}\le F_{b_j}$ we may take
$$
q_{j+1}=B4^j(q_j^2/n+U\log n)
$$
with a fixed sufficiently large $B$. Stop iterating as soon as $q_j\le n^{1/100}U$.

This occurs within $J=\lceil\log_2\log n\rceil+2$ steps, provided $\eta$ is sufficiently small. For $j<J$, $2B4^j U\log n\le n^{1/100}U$ for large $n$. So unless the next step finishes, $p_j=q_j/n$ satisfies $p_{j+1}\le2B4^j p_j^2$, making $8B4^j p_j$ at least as large as the square root of $8B4^{j+1}p_{j+1}$. Starting with $8B\eta\le1/2$ proves the claim and keeps all cutoffs below $n/2$. Also $b_J\le U/4+1+J\le U/2$ for large enough $C_0$.

At the resulting level $b$, use (3) with $q=n^{1/100}U$ and $\lambda=(\log n)/50$. Its right side is at most $K_0 U^3 n^{-1/25}$ since $U\le n^{9/10}$. Thus the excursion from $U^3/256$ to $U^3/128$ costs at most $(T+1)e^{-cL}$ in probability. By (1) this rules out the hit. Summing all errors gives (2) in this range, since $n U^2\ge L$ for large $n$.

## A convex potential for $n^{9/10}\le U\le n$

For $-U\le b\le U$ integer define
$$
y_b=\sum_i(x_i-b)_+,\qquad y^0_b=n(-b)_+.
$$
The endpoints $y_{-U}=nU$, $y_U=0$ are fixed. A tie at score $b$ increases just $y_b$ by one. A pair with scores $s<t$ decreases by one precisely the entries $s<b<t$. The discrete second difference $\Delta^2y_b=y_{b-1}-2y_b+y_{b+1}$ counts the vertices at $b$.

Set $k=\sqrt n$ and define
$$
P(y)=\min_{z\ge y}\left[
\sum_{b=-U+1}^{U-1}(z_b-y_b^0)
+\frac{1}{2k}\sum_{b=-U}^{U-1}(z_{b+1}-z_b)^2\right],
$$
holding both endpoints fixed. The strictly convex coercive objective has a unique minimizer. At each interior index its derivative
$$
w_b=1-\Delta^2 z_b/k
$$
is nonnegative and vanishes if $z_b>y_b$. At contact $\Delta^2 z_b\ge\Delta^2 y_b\ge0$, while off contact $\Delta^2 z_b=k$. Thus $z$ is convex, its slopes lie in $[-n,0]$ by the endpoint constraints and $z\ge y$, and
$$
0\le w_b\le1,\qquad \sum_b(1-w_b)\le n/k. \tag{4}
$$
For any other input $y'$ with the same endpoints,
$$
P(y')\ge P(y)+\sum_b w_b(y'_b-y_b), \tag{5}
$$
by the tangent inequality at the minimizer and $w_b(z_b-y_b)=0$.

On a tie at $b$, increasing $z_b$ by one is feasible for the new problem, costing $w_b+1/k\le2$. If more than $k+2$ vertices are at $b$, then
$$
k\ge\Delta^2 z_b\ge\Delta^2 y_b-2(z_b-y_b)
$$
forces $z_b-y_b>1$. The old minimizer remains feasible and the potential stays unchanged. So the probability of a positive jump is at most $A(k+2)/(n-1)$ by counting pairs at less crowded levels. Unequal pairs cannot increase $P$ by monotonicity. By (5) applied **at the new state**, and (4), a pair with gap $g\ge1$ decreases $P$ by at least $g-1-n/k$.

Finally
$$
F_0/2=\sum_{b=-U+1}^{U-1}(y_b-y_b^0)
\le P(y)\le F_0/2+Un^2/k. \tag{6}
$$
The identity follows by summing the arithmetic series for each integer score and using $\sum x_i=0$. The upper bound uses $z=y$. Here $Un^2/k=o(U^3)$ uniformly.

When $P\ge U^3/1024$, (6) implies $F_0\ge U^3/1024$ for large $n$. The uniform mean squared gap is again $2F_0/(n-1)$, so with conditional probability at least $cU/n$ the gap is at least $\sqrt{U^3/(1024n)}$. This exceeds $2+n/k$ and hence decreases $P$ by at least one. At tilt $\lambda=(\log n)/10$ the positive contribution to the exponential drift is $O(n^{-1/2}e^{2\lambda})=O(n^{-3/10})$, dominated by the negative contribution of order at least $U/n\ge n^{-1/10}$. Initially $P<U^3/1024$. The excursion to $U^3/256$ now has probability at most $(T+1)e^{-cL}$. By (1) and (6) a hit requires this excursion, proving (2).

Choosing $U$ a sufficiently large constant multiple of $\log\log n+(\log T/\log n)^{1/3}$ in (2), rounded up, gives the upper bound. When that choice exceeds $n$, use the deterministic bound $D_T<n$. This bound also absorbs the exceptional event for expectation.

## Lower bounds for every rule

**Long horizons.** As long as absolute scores stay below $H\le n/2$, among $2H$ designated vertices two have equal scores. Prescribe such a pair at every step. Whatever the orientation, their contribution to the sum of squares rises by two. Thus $H^3$ consecutive prescriptions force a hit, from any initial state. Each block succeeds with conditional probability at least $(a/n^2)^{H^3}$. Taking
$$
H=\left\lfloor\tfrac14\min\{n,(\log T/\log n)^{1/3}\}\right\rfloor
$$
when this is positive gives probability at least $T^{-3/64}$ per block for large $n$. Iterating over $\lfloor T/H^3\rfloor$ blocks gives failure probability $o(1)$ uniformly, since $H^3\le\log T$. Bounded targets follow from the first edge.

**The first $n$ arrivals.** Put $h=\lfloor\tfrac12\log_2\log n\rfloor$, $m_0=n$, $m_{j+1}=\lfloor d m_j^2/(nh)\rfloor$ for $j<h$, with $d>0$ sufficiently small depending only on $a,A$. All $m_j\ge n^{9/10}$ for large $n$, by iterating $m_j/n\ge(d/(2h))^{2^j-1}$ (the unrounded next term exceeds two throughout).

Start phase $j$ with at least $m_j$ vertices at score $j$, and allow $\lfloor n/h\rfloor$ steps to reach at least $m_{j+1}$ vertices at score $j+1$, ending the phase immediately upon success. With probability $1-o(1/h)$ at least half the designated $m_j$ vertices stay untouched throughout the phase. Indeed the conditional expected number of touches per step there is at most $2A m_j/n$, and the count per step is at most two, so Azuma's inequality bounds the failure probability by $\exp(-\Omega(m_j^2 h/n))$.

Until success or loss of this untouched population, the number of vertices at score $j+1$ has conditional expected increment at least
$$
\frac{a m_j^2}{8n^2}-\frac{2A m_{j+1}}n
\ge \frac{a m_j^2}{16n^2}.
$$
A pair of untouched vertices creates one, and any losses require touches of vertices already at $j+1$. The increment has magnitude at most two. Over the allowed steps the displayed drift totals at least $2m_{j+1}$ for small $d$. Applying Azuma to the stopped sum of increments minus their conditional expectations therefore bounds failure without loss of the untouched population by $\exp(-\Omega(m_{j+1}^2 h/n))$. These estimates hold conditional on the start of each phase. A union bound gives a vertex at score $h$ by time $n$ with probability $1-o(1)$.

Combining the two lower bounds proves the theorem.
