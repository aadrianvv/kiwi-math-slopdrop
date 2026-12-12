# A detectable oscillation in the last border

Use the notation of [the period-set draft](PROOF.md). We cannot presently prove that the *total* amplitude $\Psi$ in (1) is nonconstant. But a simple statistic of the same uniform period sets has genuine oscillation with the very same phase. Unlike the weight fluctuation in §4 this statistic requires no centering and takes only finitely many values.

Start with a nonempty period set of length $n$. As long as its longest proper border has length strictly below half the current length, descend to that border. This is well-defined from the period set, as all shorter borders are inherited. Stop at length zero or when the least period is at most half the current length. Call the stopping length $M$.

**Proposition.** The law of $\min(M,3)$ for uniform period sets has no limit. The only possible values are zero, two and three. In fact, for $v_n=\log_2((n+1)/\log_2(n+1))$,
$$
 \frac{\Pr(M=2)}{\Pr(M=0)}
 =2\sum_{j\in\mathbb Z} P(2^{j-v_n})e^{-3\cdot 2^{j-v_n}}+o(1).
$$
Here $P(y)=\prod_{i\ge0}(1-e^{-2^iy})$.

Indeed the class $M=0$ is precisely the binary-partition lower-bound family of Rivals and Rahmann, with size $B(n+1)/2$ for $n\ge1$. The class $M=2$ uses just the term $u=3$ in (5), since $E_2=1$. The same local estimate (6) therefore gives the formula. The denominator is bounded away from zero by (1).

The [rational check](oscillation.py) certifies that $\sum_{j\in\mathbb Z}P(2^j y)e^{-3\cdot2^j y}$ belongs to $(0.1020128,0.1020129)$ for $y=1$ and to $(0.1020064,0.1020065)$ for $y=3/2$. For the lower tail $j<-30$ use $P(x)\le x$, giving a total error at most $y2^{-30}$. For $j>5$, both the omitted sum and the loss in each product truncated at absolute index 5 are bounded by $\sum_{j\ge6}2^{-2^j}<2^{-63}$. The finite terms are enclosed by Taylor bounds at $y2^{-30}$ and outward-rounded repeated squaring. The phases $-\log_2 y$ modulo one both occur as subsequential limits since $v_n$ eventually increases to infinity with spacing tending to zero. This proves the proposition.
