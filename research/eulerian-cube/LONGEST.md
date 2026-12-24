# Typical and longest excursions on the cube

**Companion to [the shortest-excursion result](PROOF.md).** Use the same uniform rooted Eulerian law and notation, in particular $n=2^d$ and the temporal lengths $L_i$. We show:

1. Any fixed number of specified $L_i/n$ converge jointly to independent exponentials of mean one. The empirical law converges weakly in probability to this exponential law.
2. The counts of $L_i/n-\log d$ in disjoint intervals $(a,b]$ with $-\infty<a<b\le+\infty$ converge to independent Poisson variables with means $e^{-a}-e^{-b}$. They are jointly asymptotically independent of the short-window counts and length-two count in the main theorem.
3. Consequently $M_d=\max_i L_i$ satisfies
$$
 \Pr(M_d/n-\log d\le x)\longrightarrow \exp(-e^{-x}),
 \qquad
 \mathbb E M_d=n(\log d+\gamma+o(1)),
$$
where $\gamma$ is Euler's constant.

These statements concern excursions of a single vertex, not a maximum over all vertices.

## 1. A longer safe horizon

Fix $A>0$ and use the deterministic horizon $U=\lceil A n\log d\rceil$. The probability of a failure of strong regularity before or at $U$ is still $O(d^{-\infty})$. The parallel-neighbor bound of §5 of the main paper is unchanged. For the departure cap, we first note that, for any specified target $v$, at any regular history, the probability of a visit to $v$ in the next $\lfloor n/d\rfloor$ steps before the stop is at most $C/d$.

Indeed, the contribution of times $1\le t<H$ is $O(1/d)$: for times one and two use (4) and at most $d$ two-step walks to a given endpoint. For times three through five use (8) with power 6 and the $O(d^{-2})$ frozen bound; from six through $H-1$ use the $O(d^{-3})$ bound. The rest follows by conditioning $H$ steps before the visit and applying (9).

Partition $(0,U]$ into $J=O_A(d\log d)$ successive blocks of length at most $\lfloor n/d\rfloor$. The probability of at least $m$ visits to $v$ over these blocks strictly before $\tau$ is at most
$$
 \binom{J+m-1}{m}(C/d)^m .
$$
Indeed distribute $m$ required visits over the blocks, and condition successively at their starts and the required visits. For $m=\lfloor M/2\rfloor$ the logarithm of the binomial factor is at most $m\log(e(J+m)/m)=o(d)$; the power gives $\exp((-50+o(1))d)$. A union bound over $n$ vertices, allowing the initial time-zero visit separately, proves the assertion.

## 2. Block survival

Let $E$ be an event known at a stopping time $s$, on which at most $r$ departures from $o$ have been made, with $r$ fixed. The current vertex may be arbitrary. Suppose $s+B\le U$ on $E$, where $B=\lfloor n/\sqrt d\rfloor$. We claim that the probability of $E$ and at least one visit to $o$ in $(s,s+B]$ equals
$$
 \big(d^{-1/2}+O_{A,r}(d^{-1})\big)\Pr(E)+O(d^{-\infty}).       \tag{1}
$$
All error bounds are uniform in the event. A visit count through an arbitrary shorter block has expectation with the indicator of $E$ bounded by $O(d^{-1/2})\Pr(E)+O(d^{-\infty})$ **when counted strictly before $\tau$**: use the preceding short-time bound and (9). This latter upper estimate in fact applies without the restriction on the number of root departures, and conditionally on every regular history, without an additive error for the stopped count.

To prove (1), again count visits strictly before $\tau$. At times $t\ge H$ after $s$ condition $H$ steps before the potential visit. For the upper bound (9) has
$$
 \pi_o\le\frac{d+1}{dn-U}=\frac{1+O_A(\log d/d)}n.
$$
For the lower bound restrict at the conditioning time to strongly regular histories with no intervening visit since $s$. The restriction removes probability at most $O(d^{-1/2})\Pr(E)+O(d^{-\infty})$ using the stopped upper bound and §1. At most $r+1$ root departures have then occurred, so $\pi_o\ge(d-r-1)/(dn+2)$. By (9) the sum of the contributions from $H\le t\le B$ is therefore $(B/n)(1+O_{A,r}(d^{-1/2}))\Pr(E)+O(d^{-\infty})$. If the parity of $s$ is random, apply this after splitting by parity; each part has $B/2+O(H)$ compatible times. Earlier times cost $O(\Pr(E)/d)$. By iterating the conditional stopped upper bound at successive visits, excess visits beyond the first cost $O(\Pr(E)/d)$. Removing the stop for the event of a visit proves (1).

Apply (1) repeatedly to the event of survival so far. There can be at most one new departure from $o$ before the first new visit, regardless of the number of blocks. A terminal partial block changes survival by a relative $O(d^{-1/2})$ up to an additive $O(d^{-\infty})$. For $0\le t\le A\log d$ such that $s+\lfloor nt\rfloor\le U$ on $E$, this gives
$$
 \Pr(E,\text{no visit to }o\text{ in }(s,s+\lfloor nt\rfloor])
 = e^{-t}(1+O_{A,r}(\log d/\sqrt d))\Pr(E)+O(d^{-\infty}).       \tag{2}
$$
Indeed there are $O_A(\sqrt d\log d)$ full blocks, and the log of each survival multiplier is $-1/\sqrt d+O_{A,r}(1/d)$. The polynomial number of additive errors stays negligible.

## 3. Joint tails

For fixed $j$ and $0\le t_i\le C\log d$, exchangeability and (2) imply, uniformly,
$$
 \Pr(L_i>nt_i,\ 1\le i\le j)
 =e^{-\sum_i t_i}\big(1+O_{j,C}(\log d/\sqrt d)\big).           \tag{3}
$$
Here are details to control the random endpoints of excursions. Require each of the first $j$ lengths also to be at most $\lfloor D n\log d\rfloor$ for fixed $D>jC+3$, and choose $A>jD+2$. At each successive excursion start the previous constraints are known and (2) applies. Subtract its value at $D\log d$ for the upper truncation. This subtracted multiplier is $O(d^{-D})$, negligible relative to every $e^{-t_i}$. The truncation may then be removed with absolute error $O_j(d^{-D})$ by (2) from time zero and exchangeability. This proves (3). Similarly, one can impose a fixed number $l$ of specified short classes from the main theorem on other indices. Move these excursions first by exchangeability and increase $A$ and $D$ to absorb their possible lengths and the additional factor $d^{-l}$ (take $D>jC+l+3$). The joint probability is then $e^{-\sum_i t_i}$ times the product of their short-class parameters times $d^{-l}(1+o(1))$, by (11) of the main paper.

Fixed-$t_i$ tails give the first assertion, with empirical convergence by the second moment for bounded continuous test functions. For $t_i=\log d+a_i$, subtract upper endpoints as applicable and take mixed factorial moments as in the main paper. This gives the second assertion and hence the longest-length limit.

For the mean, put $Z_d=M_d/n-\log d$. For $0\le x\le3\log d$, (3) and the union bound give $\Pr(Z_d>x)\le 2e^{-x}$. Beyond this interval use $Z_d\le d$ and the bound at its endpoint. For $0\le x\le\log d$ the number of lengths above $n(\log d-x)$ has mean $e^x(1+O(\log d/\sqrt d))$ and second factorial moment $e^{2x}(1+O(\log d/\sqrt d))$ by (3), so
$$
 \Pr(Z_d\le-x)\le 2 e^{-x}+O(\log d/\sqrt d)
$$
by Chebyshev. The remaining negative tail is empty. These estimates give uniform integrability and convergence of the means to the standard Gumbel mean $\gamma$.
