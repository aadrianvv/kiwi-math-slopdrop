# The limiting constant for proportional cutsets

Use the notation of [the order bound](PROOF.md) for the Haines–Shahriari problem. We determine $\lim n\alpha(n)$ by a scalar differential equation.

For $0<p<1$, let $F(p,t)$ be the distribution function on $[0,1]$ of the real number whose successive binary digits are independent Bernoulli variables of parameter $p$. Define
$$
 V(p,x)=\partial_p F(p,t)\big|_{t=F(p,\cdot)^{-1}(x)}
 \qquad (0\le x\le1),
$$
where the derivative is taken with the threshold fixed. Extend $V$ by zero outside $[0,1]$. For $c\ge0$, let $b_c$ solve
$$
 b_c(0)=0,\qquad b_c'(p)=c+V(p,b_c(p)),\quad 0<p\le1/2.                 \tag{1}
$$
We will prove existence and uniqueness among continuous solutions. Then
$$
 \boxed{\quad\alpha(n)\sim c_*/n,\qquad b_{c_*}(1/2)=1/2\quad}
$$
with a unique $c_*>1$. This characterization involves only the binary distribution. For example, with $q=1-p$, the two branches of $V$ are
$$
 V(p,x)=
 \begin{cases}
 -x/q+q V(p,x/q), &0\le x\le q,\\
 -(1-x)/p+p V(p,(x-q)/p), &q\le x\le1.
 \end{cases}
$$
These follow by conditioning on the first bit and differentiating before evaluating the quantile.

## The single-step limit

The distribution is continuous and strictly increasing because every binary cylinder has positive probability and maximum cylinder mass tends to zero with depth. On each compact subinterval of $0<p<1$, it has a jointly continuous $p$-derivative. Indeed an initial segment is a disjoint union of at most one cylinder per depth plus possibly an endpoint. Cylinder masses and their derivatives have uniform geometrically decreasing tails, since the score (logarithmic derivative) at depth $r$ is $O(r)$ there. This gives uniform convergence for both functions. Continuity in the threshold follows also by bounding short intervals. At fixed depth $r$ a sufficiently short interval meets at most two depth-$r$ cylinders and the deeper tails have vanishing total absolute derivative. Thus $V$ is continuous on the same strips, and $V\le0$ by stochastic ordering.

Let $B$ be an initial colex segment of rank $k$, and $B^+$ the $(k+1)$-sets all of whose faces belong to $B$. Write $x,x^+$ for their respective rank fractions. Uniformly for $k/n$ in a compact subinterval of $(0,1)$ and all $B$,
$$
 n(x^+-x)=V(k/n,x)+o(1).                                             \tag{2}
$$
The empty case is immediate. Otherwise let $T$ be the last string of $B$, with bits in decreasing order of coordinates. Let $F_{n,k}(T)$ be the probability that a uniform weight-$k$ string is lexicographically at most $T$. Thus $x=F_{n,k}(T)$. Testing $B^+$ requires deleting the smallest element of the $(k+1)$-set before comparing to $T$. This changes a bit only at position $k+1$ or later, so
$$
 x^+=F_{n,k+1}(T)+O(e^{-a n})
$$
with some $a>0$. Indeed, for either weight, the probability of any given prefix of length $i$ is at most $e^{-a'\min(i,\eta n)}$ for suitable $a',\eta>0$, by sequential exposure.

Give $T$ its usual binary value $t$. We have uniformly
$$
 F_{n,k}(T)=F(k/n,t)+o(1),\qquad
 n(F_{n,k+1}(T)-F_{n,k}(T))=\partial_p F(k/n,t)+o(1).
$$
For comparisons using only the first $r$ digits these limits hold for each fixed $r$. A prescribed prefix with $u$ ones has probability $(k)_u(n-k)_{r-u}/(n)_r$ with falling factorials. As a polynomial in $k/n$ this converges coefficientwise, hence also in first derivative, to $p^u(1-p)^{r-u}$. Prefix tails for the first limit have already been bounded. For the second, couple the two strings by changing one uniformly chosen zero to one. If the flip occurs at position $i>r$ and changes the full comparison, all preceding bits agree with $T$. The chance of this for each $i$ is at most $e^{-a'\min(i-1,\eta n)}/(n-k)$. If the flip occurs within the prefix, the full and truncated changes agree unless one of the two strings matches the threshold prefix. This costs $O(r e^{-a'r}/n)$ for fixed $r$ and large $n$, since given the new string the flipped location is a uniform one. The total scaled error thus vanishes as $r\to\infty$ after taking the upper limit in $n$. The Bernoulli derivative tails vanish by the cylinder estimate. Continuity of $V$ proves (2).

## Passage to the differential equation

Take budget $\lfloor(c/n)\binom nk\rfloor$ on each interior rank. Starting with zero blocked at rank zero, maximize the blocked fraction at each successive rank by inheriting the colex initial segment $B^+$ and adding the next budget of sets. This is optimal at every rank by Kruskal–Katona, as explained in [the uniform cutset proof](../r041-boolean-cutset-thresholds/PROOF.md). For convenience let the numerical fraction continue past one. Whenever it has reached one or more, simply add subsequent budget fractions without loss. Its minimum with one is the actual optimum.

Call the resulting fractions $b_{n,k}$. They lie between zero and $ck/n$, since passing to $B^+$ cannot increase the fraction by the random-chain averaging bound. On any compact interior strip, uniformly there,
$$
 n(b_{n,k+1}-b_{n,k})=c+V(k/n,b_{n,k})+o(1)
$$
by (2), as the rounding error is exponentially small. Linear interpolation and compactness therefore give continuous subsequential limits on $[0,2/3]$, by using equicontinuity away from zero and the bound $cp$ near zero. Summing the increments on compact strips shows that each such limit solves (1), even through $2/3$.

## Uniqueness, including the singular entrance

We give details since a continuity estimate away from $p=0$ alone need not give uniqueness. For an interval of Bernoulli mass $\delta>0$ decompose its interior into maximal binary cylinders. Write $w$ for the mass of one such cylinder. For $p\le1/2$ their normalized weights have entropy
$$
 \sum (w/\delta)\log(\delta/w)=O(1+\log(1/p)).                           \tag{3}
$$
Indeed except for the whole interval each cylinder abuts a boundary path in the binary tree, since its parent fails containment. Assign it to an endpoint in the closure of that parent, using either incident binary expansion at dyadic endpoints. There are at most four paths and at most two children at each depth per path. From the first contributing depth $r$ on a given path the parent has mass at most $\delta/p$. Every assigned cylinder at depth $r+j$ therefore has mass at most $(\delta/p)(1-p)^j$. Hence $\sum\sqrt{w/\delta}=O(p^{-3/2})$, proving (3) by Jensen. Endpoints of cylinders have zero mass and are immaterial.

For a cylinder with $u$ ones and $v$ zeros the score is $u/p-v/(1-p)$. On compact strips the absolute score is bounded by a constant times $\log(1/w)$. Thus (3) and symmetry give
$$
 |V(p,y)-V(p,x)|\ll \delta\log(e/\delta)\qquad(\delta=y-x\in(0,1]).
$$
The estimate applies also across 0 or 1 by clipping. This proves local uniqueness on such strips by Osgood's criterion, or by integrating the difference inequality.

Any continuous solution of (1) satisfies $0\le b_c(p)\le cp$. The upper bound follows from $V\le0$, and a negative excursion is impossible since the derivative there is $c\ge0$. For $0\le x<y\le Cp$ and fixed $C\ge1$, the quantile interval is contained up to endpoints in the cylinder of
$$
 r=\left\lfloor \log(1/(Cp))/(-\log(1-p))\right\rfloor
$$
initial zeros for small $p$. Thus each constituent cylinder has $v\ge r$ and $u\le \log(1/w)/\log(1/p)$. Summing scores times masses and using (3) yields the one-sided estimate
$$
 \frac{V(p,y)-V(p,x)}{\delta}
 \le \frac{\log(1/\delta)}{p\log(1/p)}
       -\frac{\log(1/p)-O_C(1)}p .                                    \tag{4}
$$
Here $r/(1-p)\ge(\log(1/p)-O_C(1))/p$.

If two solutions for the same $c$ differ, interior uniqueness makes their absolute difference $\delta(p)$ positive for all sufficiently small $p>0$. Write $s=\log(1/p)$, $h(s)=\log(1/\delta(p))$. Then $h'=p\delta'/\delta$, so (4) gives
$$
 (h/s)'\le -1+O_C(1/s).
$$
This contradicts $h\ge0$ as $s\to\infty$. Hence the limit is unique and the full sequence converges.

## The threshold

The function $c\mapsto b_c(1/2)$ is continuous by the same compactness and uniqueness argument for bounded $c$, and nondecreasing by the discrete recurrence. It is strictly increasing. At a positive-time point of equality for two budgets the difference of the two solutions would have strictly positive derivative, contradicting their order immediately to the left. At $c=1$ the value is less than $1/2$, since equality would force $b_1(p)=p$ throughout by $b_1'\le1$, whereas $V(1/2,1/2)=-1$. It exceeds $1/2$ for large $c$, since $V$ is bounded on $1/4\le p\le1/2$. This establishes the unique defining root.

Finally split the chains at rank $k=\lfloor n/2\rfloor$. Count the cutset budget on that rank only on the lower side. The largest possible fraction blocked from below is $\min(1,b_{n,k})$. By taking complements, the largest fraction blocked from above is the corresponding optimum at rank $n-k$ with the final budget omitted. This differs from $\min(1,b_{n,n-k})$ by $O(1/n)$. Both maxima can be achieved simultaneously as opposite colex segments, since complementation reverses colex order and the budgets are disjoint. A chain survives precisely when some middle set is unblocked on both sides, by concatenation. Consequently feasibility is equivalent to the two maximum fractions summing to at least one. Their sum tends to $2\min(1,b_c(1/2))$. Every fixed $c<c_*$ is thus infeasible eventually, and every fixed $c>c_*$ feasible eventually, proving the asymptotic formula.

## Numerical check

Run `python3 results/posets-and-topology/r041-boolean-cutset-thresholds/check.py` from the repository root. The [script](../r041-boolean-cutset-thresholds/check.py) uses integer arithmetic for the finite colex comparisons. Rounding $n\alpha(n)$ upward on a mesh of $10^{-8}$ gives $2.62436205$, $2.62137172$ and $2.61378176$ at $n=50,100,200$. Separately, midpoint integration of (1) with steps $1/2000$, $1/4000$ and $1/8000$ suggests $c_*\approx 2.60676$. This decimal is exploratory. The integration starts at the first positive mesh point with value zero, truncates the binary recursion and has no certified error bound.
