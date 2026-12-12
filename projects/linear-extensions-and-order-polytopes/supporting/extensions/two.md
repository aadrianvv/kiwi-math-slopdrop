# The two-part case

Use the notation of [the polynomial bounds](../../p6b-relative-asymptotics.md) and [the leading constant for more parts](profile.md), now with $1/2<p<1$, $k=2$. In particular $a>b>0$, $a+b=1$, $a^2+b^2=p$, $p_n=p+(1-p)/n$ and $J_n=n b(p_n)$. Let
$$
 L=\log(a/b),\quad A=-\log a,\quad \alpha=b/(a-b),\quad
 \lambda=L-A/\alpha>0.
$$
Indeed $D(1)>1$ in the polynomial bounds gives $\alpha L>A$. Put $D_*=3+3L/\lambda$, $Q_*=2+D_*/\alpha$.

Consider integers $q,j$ with $0\le q\le Q_*$ and $-1\le j-J_n\le D_*$. Write
$$
 h=\max\left(0,\left\lceil(1-p)\binom n2-j(n-q-j)\right\rceil\right).
$$
Keep only candidates with $h\le j-1$. Define two multipliers
$$
 U(q,h)=\begin{cases}(h+1)^{-1}&q=0,\\a+b/(h+1)&q>0,\end{cases}
 \qquad
 V(q,h)=\begin{cases}(h+1)^{-1}&q=0,\\(1+b+\cdots+b^h)^{-1}&q>0.\end{cases}
$$
Put
$$
 M_n^+=\max_{q,j}e^{-L(j-J_n)+Aq} U(q,h),\qquad
 M_n^-=\max_{q,j}e^{-L(j-J_n)+Aq} V(q,h).
$$
Then
$$
 \frac{f^+(n,1-p)}{n!}=(1+o(1))B(n,p_n) M_n^+,\qquad
 f^-(n,p)=\frac{1+o(1)}{B(n,p_n) M_n^-}.
$$
The first formula applies also to the maximum over clique-body volumes with $p_G\le p_n$.

## Constructions

For fixed $q$ and $j-J_n$ bounded, put $m=n-q-j$ and
$$
 B_0=\frac{m!j!}{(n-q)!}=(1+o(1)) B(n,p_n)e^{-L(j-J_n)+Aq}.
$$
This expansion follows from Stirling. The graph consisting of $K_{m,j}$ and $q$ isolated vertices has volume $B_0$. The deficit in required edges is $h$. In particular $q=0$, $j=\lceil J_n\rceil$ has $h=0$ and gives a lower bound $e^{-L}$ for both maxima. If $q=0$, insert a star of $h$ edges within the small part as in the previous proof. The same poset constructions there give exactly $B_0/(h+1)$ for the upper normalized count and $(h+1)/B_0$ for the lower count.

If $q>0$, add $h$ edges from one isolate to the small part. Orient the graph as a height-two order with the large part and the chosen isolate at the bottom. For the upper volume, condition on feasibility in the core. Given both part maxima, the leading index in each part is uniform and the remaining labels are independent uniforms up to their respective maxima. The small maximum converges in probability to $b$ by the simplex integral or §1 of the polynomial bounds and the constraint on the sum of the two maxima. Thus the mean allowed length for the isolated label is $a+b/(h+1)+o(1)$ for fixed $h$ by taking the maximum over $h$ uniforms. If $h\to\infty$, bound that maximum below by the maximum on any fixed number of the chosen vertices and above by the part maximum, getting the same estimate. This gives $B_0(U(q,h)+o(1))$.

For the other extremum start with disjoint chains of sizes $m,j$. Add a point below all their vertices except the first $h$ of the smaller chain, to which it is incomparable, and put $q-1$ further points as a chain below everything. In a uniform interleaving of the two chains the new point can occur after exactly $r$ core vertices if $r\le h$ and the first $r$ are all from the smaller chain. Thus the count is
$$
 B_0^{-1}\sum_{r=0}^h \frac{(j)_r}{(n-q)_r}
 = B_0^{-1}\big(1/V(q,h)+o(1)\big),
$$
with falling factorials. The terms are dominated by a summable geometric sequence, so this is valid even for growing $h$. The chosen pair counts meet the required thresholds in both constructions.

## Reduction to a bipartite core and isolates

Consider a sequence with parameter $p_G\le p_n$ and volume ratio $|K(G)|/B(n,p_n)$ bounded below positively. For the lower extension bound take $G$ to be the incomparability graph, so $1/e(P)\le |K(G)|$ by polarity. It suffices to treat sequences on which the relevant ratio (volume or reciprocal count divided by $B(n,p_n)$) is at least $e^{-L}/2$ and has limit at least $e^{-L}$, by the constructions.

Apply the bounded loss reduction of [the previous proof](profile.md) at a fixed sufficiently small $\delta>0$. Pass to subsequences as there. Among the bounded number of deleted vertices, $q$ have $s_u=1$, i.e. negligible adjacency in both parts. Call these isolates, even if they have some edges. Each other deleted vertex has $s_u=a$ or $b$, and we assign it to the corresponding part, with no restriction at this stage on how many neighbors it misses in the opposite part. This gives sizes $m,j$ plus the $q$ isolates. The variables in (4) of that proof assign the isolates to the large part temporarily, so the small-part offset there is $d=j-J_n$. The earlier argument bounding $d$ applies unchanged. With $d\to t$ along a further subsequence, (4) gives
$$
 (a-b)t\ge\sum_u(z_u-c_u)\ge qb,
$$
where $c_u=a$ for an isolate. The simultaneous fiber estimate and the factorial estimate (3) on the core yield
$$
 |K(G)|\le (1+O_p(\delta)+o(1)) B_0.
$$
Here reinstating a nonisolate contributes its limiting part mass, whereas an isolate contributes one. Since $-Lt+Aq\le-\lambda t$, the lower bound on our limiting ratio implies $t<D_*$ and $q<Q_*$ for sufficiently small $\delta$.

If $t>q\alpha$, then $h=0$ eventually by the definition of $h$ and this proves the required comparison. If $t=q\alpha$, then $z_u=c_u$ for all deleted nonisolates, the isolates having $z_u=1$. Thus every core vertex misses at most $(\delta+o(1))n$ neighbors across the two parts, and every isolate has $o(n)$ neighbors. Also $h=o(n)$, so $q,j$ are among the allowed candidates.

## The cost of the missing edges

At least $h$ edges occur outside the bipartite core edges. In the case $q=0$, the same argument as the integer phase in the previous proof gives at most $(1+O_p(\delta)+o(1))B_0/(h+1)$ for bounded $h$, and if $h$ diverges a bound with every fixed number in its place. The latter is impossible by positive limiting ratio. This deals with both objectives by polarity.

Suppose $q>0$. If an edge lies within a part or between two isolates, the volume is at most $(1+O_p(\delta)+o(1))B_0/2$. For the internal edge use the endpoint argument there, excluding all isolates from the base. For the isolated pair use their unit triangle, ignoring all other incident edges. As $1/2<a\le U,V$, this suffices. We may assume all extra edges are from isolates to the two parts.

For the volume bound take any fixed number $l\le h$ of these edges. Exclude all isolates and all their selected endpoints from the base. The simultaneous fiber argument bounds the endpoints in each part by their part mass plus arbitrary small tolerance, on all but a vanishing fraction of the base. The isolates have unit range. Rescaling the former variables down to range $[0,b]$ only increases the feasible fraction in these boxes. Given independent uniform $[0,1]$ values $y_i$ of the normalized endpoints, the resulting feasible fraction over the isolated labels is
$$
 \prod_{u=1}^q (1-b M_u),\qquad
 M_u=\max\{y_i: ui \text{ selected}\},
$$
using zero for an empty maximum. The product as a function of $b\in[0,1]$ is convex by two differentiations. Its expectation at one is at most $1/(l+1)$ by the pair lemma of the previous proof. Thus the fraction is at most $1-b+b/(l+1)$ on average. Using (3) on the base and cancelling the changes of factorials as before gives
$$
 |K(G)|/B_0\le(1+O_p(\delta)+o(1))(a+b/(l+1)).
$$
For bounded $h$ use $l=h$, and for diverging $h$ let $l$ tend to infinity after taking limits.

## Reciprocal counts at an integer phase

Now $G$ is an incomparability graph. Both parts are chains, and the isolates also form a chain. A core comparison $x<y$ across the two parts implies that the entire prefix through $x$ in its own chain lies below the entire suffix from $y$ in the other chain. Thus $x$ lies among the first $(\delta+o(1))n$ elements and $y$ among the last $(\delta+o(1))n$. In a uniformly random interleaving all these comparisons hold with probability $1-o(1)$, since the first half contains a positive linear fraction of each chain and so does the second half (use hypergeometric concentration, with $\delta<b/4$).

Every isolate is comparable to all but $o(n)$ elements of each core chain. It is either below all its comparable core elements or above them all. Indeed if it had a predecessor in one chain and a successor in the other, the set of such predecessors and the set of such successors must each have size at most $(\delta+o(1))n$. Almost all of both remaining chain portions would then give comparisons across the chains in the opposite direction through the isolate, impossible. If predecessors and successors occur in the same chain, at least one comparable element in the other chain reduces to the preceding case. Consequently the isolates consist of an initial group below and a final group above the core, up to their incomparabilities. Those below are incomparable to prefixes of the two chains, and those above to suffixes. The prefixes are nested increasingly along the initial group, and the suffixes decreasingly along the final group, by transitivity.

For each valid interleaving we can place the initial group before it and the final group after it. If two or more isolate–chain pairs have nonempty incomparability segments, each pair gives a further distinct placement whenever the interleaving begins (for an initial isolate) or ends (for a final isolate) in that chain. For an initial isolate move the first core element just before that isolate, which is permitted by nesting. For a final isolate move the last core element just after that isolate. Each such event has probability at least $b-o(1)$ even after excluding invalid interleavings. Hence the extension count times $B_0$ is at least $1+2b-o(1)>1/a-o(1)$, sufficient.

If there is just one nonempty segment and $h>0$, its length is at least $h$. By nesting it belongs to the last initial isolate or the first final isolate. For each fixed $r\le h$ we can move the isolate past the first or last $r$ positions whenever they all belong to that chain. This occurs with probability at least $b^r-o(1)$ even after excluding invalid interleavings. Summing for bounded $h$, or taking arbitrarily many fixed terms for diverging $h$, proves the required lower bound $1/V(q,h)-o(1)$ after multiplying by $B_0$. The case $h=0$ uses only the basic placement. Letting $\delta$ tend to zero in all the preceding estimates proves both assertions. $\square$

## An example where the two corrections differ

Let $p=17/25$, so $a=4/5$, $b=1/5$, $\alpha=1/3$. For $n\equiv3\pmod 5$ take $j=(n+2)/5$ and $q=2$. Then $J_n=n/5-4/15+o(1)$ and $j-J_n\to2/3$. The deficit before rounding is $24/25$, so $h=1$. The two multipliers are $9/10$ and $5/6$.

To check optimality, for any competing candidate $j'=j+r$ and $q'$, the cutoff $h\le j'-1$ itself implies $q'\le 3+3r$, since the leading term of the deficit divided by $n$ is $(q'-2-3r)/5$. If $q'=3+3r>0$, the growing-$h$ multiplier cancels the last extra factor $e^A=1/a$ asymptotically. For $r=-1$ only $q'=0$ can survive the cutoff, with multiplier tending to zero. For $r\ge1$ the competitor relative to the original exponential factor is at most
$$
 \left(\frac14\left(\frac54\right)^3\right)^r+o(1).
$$
For $r=0$, candidates with $q'\le1$ give at most $4/5$, but the cutoff must be checked exactly for $q'=3$. Its deficit before rounding is $24/25+j$, excluding it. Thus the original candidates win and
$$
 \frac{f^+(n,1-p)}{n!}\,f^-(n,p)\to \frac{9/10}{5/6}=\frac{27}{25}.
$$

The [exact small checks](resonance.py) count extensions of both constructions by ideal recursion and test the finite candidate arithmetic along this residue class.
