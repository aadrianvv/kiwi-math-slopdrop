# A finite test for every fixed multiplicity

Let $r\ge1$ be fixed, $L=\log z$, $J=\log L$, $y=J^A$, where $A\ge 3r+3$ is fixed. Write
$$
 g(T)=\frac{T}{2^{v_2(T)}}+v_2(T).
$$
Make the following finite list of pairs of positive integers
$$
 \mathcal L_r=\{(K,T):\ 2\le K\le r+1,\ 1\le T\le r,\quad
          g(T)\le KT-r\le T\}.
$$
It always contains $(2,r)$. Define
$$
 e_2(r)=\max_{\substack{(K,T)\in\mathcal L_r\\K\text{ a power of }2}}v_2(K),
 \qquad
 e_+(r)=\max_{(K,T)\in\mathcal L_r}v_2(K).
$$
For every fixed real $u\ge2$,
$$
 \frac{H_r(z^u,y,z)}{z^u}=\frac1{L}
 \begin{cases}
 J^{e_2(r)+o(1)},&u=2,\\
 J^{e_+(r)+o(1)},&u>2.
 \end{cases}
$$
In particular a power gap occurs precisely when $e_+(r)>e_2(r)$. For implementation one may loop over $T=1,\ldots,r$ alone, since the only possible $K$ is $\lfloor r/T\rfloor+1$.

## The small-prime part

Write $D_y(a)=\#\{d\mid a:d\le y\}$. We need to know which $D_y(a)$ occur with $\tau(a)=T$, all prime factors of $a$ at most $y$, and enough reciprocal weight to contribute.

Factor $a=d p_1\cdots p_s$, where the $p_i$ are the distinct primes appearing to exponent one and $d$ is powerful, meaning each of its prime factors occurs at least twice. We allow $d=1$. If $d\le y$, then
$$
 D_y(a)\ge\tau(d)+s=T/2^s+s\ge g(T).
$$
The first inequality counts all divisors of $d$ and each $p_i$. For the second, $T/2^s+s$ is nonincreasing on integer $0\le s\le v_2(T)$. The exceptional $d>y$ have
$$
 \sum_{\substack{d>y\\d\ \mathrm{powerful}}}d^{-1}
 \le y^{-1/3}\sum_{d\ \mathrm{powerful}}d^{-2/3}\ll y^{-1/3}
$$
by the convergent Euler product.

Conversely, for each fixed $T$ and integer $g(T)\le D\le T$, we can find a family of $a$ with all primes at most $y$, $\tau(a)=T,\ D_y(a)=D$, and
$$
                    \sum_a 1/a\gg_T (\log y)^{-v_2(T)}.
$$
Take $s=v_2(T),\ m=T/2^s,\ d=2^{m-1}$, and use $s$ distinct odd primes $p_i$ as above. If $s=0$ the choice $a=d$ suffices. For $s\ge1$, the integer range $m+s\le D\le m(s+1)$ follows by choosing integers $1\le a_i\le m$ with $\sum_i a_i=D-m$ and taking
$$
                 y/2^{a_i}<p_i< y/2^{a_i-1}.
$$
Each singleton contributes $a_i$ divisors, while any two of these primes already have product above $y$ for large $y$.

To cover larger $D$, choose real weights $w_i\in(0.9,1)$ with distinct subset sums, possible by avoiding finitely many hyperplanes. Consider the weights $\lambda w_i$ as $\lambda$ decreases from 1 to 0. Initially only the empty set and singletons have weight below 1. Each of the remaining subsets crosses 1 at its own parameter value. Between crossings take primes in fixed-ratio intervals about $y^{\lambda w_i}$. For each subset $S$ of weight below 1, all $m$ divisors
$$
             2^v\prod_{i\in S}p_i,\quad 0\le v<m,
$$
lie below $y$, and for a subset of weight above 1 none do. This realizes all multiples of $m$ from $m(s+1)$ to $T$.

At the crossing of a subset $S$, realize any intermediate contribution $1\le t<m$ by choosing positive constants $c_i$ with
$$
                  2^{-t}<\prod_{i\in S}c_i<2^{1-t},
$$
and confining the $p_i$ to sufficiently narrow fixed-ratio intervals about $c_i y^{\lambda w_i}$. Exactly $t$ of the displayed divisors for $S$ are below $y$. All other subsets retain a fixed gap in their weight from 1, so their counts stay unchanged. These primes are $\le y$ since all individual scaled weights are strictly below 1. In every construction the intervals may be made pairwise disjoint, by subdividing repeated intervals when necessary. Each has reciprocal prime mass $\gg_T1/\log y$ by the prime number theorem. This proves the claimed weight bound. All these $a$ satisfy $a\le y^T$.

## Upper bounds

Fix $x=z^u$ and denote the asserted exponent by $e$. Set $\eta=J^{-2r-10},\ W=4r+10$, and $\delta=1/(4r)$. Discard $n\le x/L^2$ and integers divisible by any prime power $p^v>z,\ v\ge2$, the latter at cost $O(xz^{-1/4})$ by summing $xz^{-1/4}p^{-3v/4}$. Factor
$$
 n=a B c
$$
according as the primes are in $[2,y],(y,z],(z,\infty)$, respectively. We have
$$
             a\le y^{r+1},\qquad \Omega(B)\le r,\qquad \Omega(c)<u .
$$
Indeed if $a>y^{r+1}$, the first partial product of successive prime factors exceeding $y$ and its next $r$ successors give $r+1$ divisors in $(y,y^{r+2}]$. Every prime power dividing $B$ is counted, and $n\le z^u$ bounds $\Omega(c)$.

For counting, leave one prime $P>z^\delta$ to the end. Such a prime exists by the size of $n$, and with the other factors having product $M$, the number of choices is $O_r(x/(ML))$ by the prime number theorem. The reciprocal weight for $a$ is $O_r(\log y)$, each prime of $B$ costs $O(J)$, and a prime of $c$ costs $O_u(1)$. We can sum over ordered factor positions as the multiplicities are bounded. The following exclusions together cost $o(x/L)$.

* A repetition in $B$ of a prime above $z^\delta$ costs $O(xz^{-\delta})$ directly by summing over squares. Smaller repeated primes can be kept in the reciprocal sum, giving a factor $\sum_{q>y}q^{-2}\ll 1/y$ in addition to the crude bound $O_{r,u}((x/L)J^r\log y)$.
* For a powerful part $d>y$ of $a$, sum $1/d$ by the earlier estimate and bound the reciprocal sum for $a/d$ by $O_r(\log y)$. This costs $O_{r,u}((x/L)J^r y^{-1/3}\log y)$.
* Discard integers with some $F\mid B$ in $[z^{1-W\eta},z^{1+W\eta}]$. There is a prime $Q>z^\delta$ in $F$, and also a prime $P>z^\delta$ in $n/F$, by the factor bounds and $n>x/L^2$. Use $P$ for the final count. With every other factor of $F$ fixed, $Q$ is in an interval above $z^\delta$ with ratio at most $z^{2W\eta}$. Its reciprocal prime sum is $O_r(\eta+1/L)$ by Mertens' estimate with error term. There are only boundedly many choices for the subset of factor positions in $F$. This gives $O_{r,u}((x/L)J^r(\log y)(\eta+1/L))$.

Now $B=B_0 B_1$ is squarefree, with $B_0$ the product of the $j$ primes in $(y,z^\eta]$. Let $h=\#\{F\mid B_1:F\le z\}$, including 1. Every such $F$ is below $z^{1-W\eta}$, hence all its products with divisors of $aB_0$ are below $z$. The divisors at most $y$ are precisely those counted by $D_y(a)$. Thus
$$
             r=2^j h T-D_y(a),\qquad T=\tau(a).
$$
If $j\ge1$, setting $K=2^j h$ gives $(K,T)\in\mathcal L_r$ by the small-prime bound and $r\ge(K-1)T$. In particular $j\le e_+(r)$.

When $x=z^2$, $h$ is a power of two. If $c>1$, then $aB<z$, so $h=\tau(B_1)$. If $c=1$, then
$$
                 z^{2-(r+1)\eta}< B_1\le z^2.
$$
In each complementary pair of divisors of $B_1$, exactly one lies below $z$. Both cannot exceed $z$, and if both are below $z$, their product is at most $z^{2-2W\eta}$ by the discarded band. Equality to $z$ is excluded as well. Hence $h=\tau(B_1)/2$, again a power of two by squarefreeness. It follows that $j\le e_2(r)$.

Both exponents are at least 1, so the bounds on $j$ hold also for $j=0$. As each remaining prime in $B_1$ has reciprocal sum $O_r(\log J)$ on $(z^\eta,z]$, the count is
$$
                 \ll_{r,A,u} (x/L)\, J^e(\log J)^{r+1}.
$$
Here $P>z^\delta$ cannot be among the $j$ primes. This proves both upper bounds.

## Lower bounds and the possible values of $h$

For $u=2$, take a maximizing pair with $K=2^j,\ j=e_2(r)$, and put $h=1$. For $u>2$, take any maximizing pair, putting $j=e_+(r)$ and $h=K/2^j$.

For every fixed $u>2$, every positive integer $h$ can be realized as the number of subsets of a finite list of weights in $(0,1)$ whose sum is below 1, with no sum equal to 1 and total weight strictly below $u-1$. Use the empty list for $h=1$. Otherwise choose $s\ge0$ with $2^s<h\le2^{s+1}$, and take $s$ tiny positive weights of total below $\min(1/4,u-2)$ with distinct subset sums. Adjoin the weight $1-\xi$, where $0<\xi<1/2$ is chosen so exactly $h-2^s$ tiny subset sums are below it and none equal it. Such a choice exists since the empty sum is zero. Then the subsets omitting the new weight contribute $2^s$ and those including it contribute $h-2^s$, as required.

Set $D=KT-r$, and take the family of $a$ realizing $T,D$ constructed above. Take $j$ distinct primes in $(y,z^\eta]$ with product $B_0$. Their unordered reciprocal weight is $\gg_r J^j$ by Mertens' estimate. For $u>2$ realize the weights just constructed by taking one prime for each weight $w$ in $(z^{w-\epsilon},z^{w+\epsilon}]$, with product $B_1$. Use disjoint windows inside $(z^\eta,z]$ and a fixed $\epsilon>0$ small enough to preserve all strict subset inequalities and the total bound with fixed positive margins. Their reciprocal weight is bounded below by a positive constant depending on $r,u$. For $u=2$ take $B_1=1$.

Finally take a prime
$$
 P\in\left(\frac{x}{2aB_0B_1},\ \frac{x}{aB_0B_1}\right].
$$
Since $aB_0=z^{o(1)}$ and the weights total strictly below $u-1$, $P>z$ for large $z$. The fixed subset margins show that $aB_0B_1P$ has exactly $2^j hT-D=r$ interval divisors. Distinct choices give distinct integers by prime factorization and the disjoint ranges. The prime number theorem for $P$ now gives a lower bound
$$
                  \gg_{r,A,u}(x/L)\,J^j(\log y)^{-v_2(T)}.
$$
Since $\log y=A\log J$, this proves the formula.
