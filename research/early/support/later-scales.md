# The remaining polynomial scales within one logarithm

Use the notation of [the crossover proof](crossover.md), and put
$$
 v=\log_n(t\log n),\qquad d=D(v)=\max_{r\ge3}\frac{1-1/r-v}{r-2},
$$
where $D(v)$ denotes the function in the main theorem. For each fixed $\epsilon>0$, uniformly for $7/15\le v\le1-\epsilon$,
$$
             n^d/\log n\ll_\epsilon f(k,n)\ll_\epsilon n^d .
$$
Here $d\ge D(1-\epsilon)>0$, so only boundedly many $r$ need be considered for the maximum.

For the lower bound choose a maximizing $r$, use the main random $r$-subset construction on $N\asymp n^{1/r}/\log n$ primes with $m=N+t\asymp n^v/\log n$ edges, and sum the union bound up to a sufficiently small constant times $(N^{r-1}/m)^{1/(r-2)}\asymp n^d/\log n$.

## Around the square-root prime count

First suppose $7/15\le v\le0.51$, so $d=2/3-v$. Continue the moving-cutoff proof with $z=t/A$, $\rho=\log_z(n^{1/3})$, so $1.8\le\rho\le2.6$ for all large $n$. We spell out the changes to constants.

The whole thinning proof remains valid. The least cutoff prime value is now $\gg n^{1/9}$, and prime counts in the required ranges are still uniformly comparable to the endpoints divided by $\log n$. The labels have at most 12 nonreserved primes. In the summation over profiles, the only estimates using the previous lower bound on $\rho$ are the strict savings at four or more entries in type 0 and at five or more entries in the union types. At $\rho=1.8$ the type 0 saving at four is at least $0.35\log z-O(1)$. In type 1 at five the saving is at least $(0.8\cdot3.8-3.75+1)\log z-O_c(1)=0.29\log z-O_c(1)$; type $0'$ has an even larger saving. The bounds decrease for further entries since $(1-1/r)\rho>5/4$ for $r\ge4$. Thus all the summations and pairing arguments apply unchanged.

For $t\le S$, use the full graph argument of the crossover proof. If $n/X^2$ falls below $n^{1/15}$, even the trivial bound for its prime count is $o(M_1)$, so this causes no issue. Here the dominant term is now $M_0\log z\asymp n^{2/3-v}$, since
$$
 (S/t) M_1/M_0=(S/A)z^{-5/4}\ll 1.
$$
The quantitative surplus remains $\gg M_1\ge n^{1/10}$. In the exact-size padding use primes up to $n^{1/15}$, and occurring primes above $n^{14/15}$, in place of the earlier exponents. The prescribed $R=\lceil C n^d\rceil$ satisfies $R\gg n^{0.15}$ and the repeated thin extractions with $b=0.06$ still suffice if needed.

For $t\ge C_1 S$ with a sufficiently large absolute $C_1$, pair disjointly at primes above $\sqrt n$ as in the main proof. The result is $\ge t/2$ labels of type 0 with primes at most $\sqrt n\le X$ by the choice of $C_1$. Thus the direct application of thinning followed by the same prescribed-size padding suffices. For $S<t<C_1 S$ use monotonicity at $S$, changing the claimed bound by at most a fixed factor.

## Above this range

Suppose now $0.51<v\le1-\epsilon$. After disjoint pairing at primes above $\sqrt n$, we have $\ge t/2$ labels of prime product at most $n$ and maximum prime at most $\sqrt n$. Set $L=\log n$. Reserve primes of natural log at most $b=dL+B$, for a large constant $B$ depending only on $\epsilon$. Put $M=e^b/L$. Nonreserved primes have log at least $D(1-\epsilon)L$, so prime counts up to $e^y$ for their log sizes are $O_\epsilon(e^y/L)$, and the number of nonreserved entries per label is bounded in terms of $\epsilon$.

Round the logs of the nonreserved primes up to integers $y_1\ge\cdots\ge y_r$. If at least $t/4$ labels have at most two nonreserved primes, use the direct graph extraction as in the crossover proof, since $S=o(t)$. Otherwise define for profiles of length at least three
$$
 F=\sum_{j=3}^r(y_j-b),\quad E=(y_1+y_2)/2+F-vL,\quad V=\sum y_j\le L+r.
$$
Then
$$
 E\le O_\epsilon(1)-B-\tfrac12|V-L|
           -\frac{y_1-y_r}{2r}.
$$
Indeed replace $(y_1+y_2)/2$ by $V/r$ in the subtracted average in $E=V-(y_1+y_2)/2-(r-2)b-vL$, saving at least $(y_1-y_r)/(2r)$. The remaining estimate follows from $(r-2)d\ge1-1/r-v$. Thus $\sum e^E\ll_\epsilon e^{-B}$ by the same geometric summation as in the crossover argument, and $\sum e^{y_1}/L=o(t)$ since $v\ge0.51$ and the number of profiles is polynomial in $L$.

Consequently some profile has multiplicity $m$ with $m\ge C_0 e^{y_1}/L$ and $me^{-F}\ge C_0 e^{(y_1+y_2)/2}/L$ for a sufficiently large fixed $C_0$, by taking $B$ large enough. Select reservoir primes and pair as in the crossover proof. With $A$ there replaced by $1/L$ in the prime counts, all its estimates carry over, giving $O_\epsilon(M\log n)=O_\epsilon(n^d)$ original integers with surplus at least $M$.

For the common prescribed size $R=\lceil C_\epsilon n^d\rceil$, use the same padding argument with a small exponent $\delta=D(1-\epsilon)/4$. Include primes up to $n^\delta$ and pad by occurring primes above $n^{1-\delta}$. If too few occur there are $\gg n/\log n$ disjoint labels from pairing above $\sqrt n$. Select repeatedly using the main fixed-exponent thinning lemma with parameter $\theta'$ close enough to one that $D(\theta')<\delta$, with cutoff exponent $\delta$. The accumulated surplus on passing $R$ is $\gg R/\log n$, dominating the overshoot $O(n^\delta\log n)$.
