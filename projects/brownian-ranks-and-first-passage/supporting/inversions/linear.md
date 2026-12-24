# A linear number of inversions from reversal

Use [the reversal notation and argument](../../p10h-reversal.md). Suppose $m/N\to c\in(0,\infty)$ and put
$$
          q=\frac c{1+c},\qquad h=\frac{1-q}{1+q}=\frac1{1+2c},
          \qquad p_N=\frac{V_N(m)}{N!}.
$$
With $K(h)$ from the [orthant problem](../../p10d-orthant-hitting.md),
$$
               b_{M-m}(N)\sim \frac{h^4 K(h)}4\,N^4 p_N.
$$
Since $V_N(m)\le\binom{N+m}m=\exp(O(N))$, the product $N^4 p_N$ tends to zero.

## 1. Counting targets by inversion vectors

The generating polynomial for inversion counts from any fixed order is
$$
        G_N(x)=\prod_{i=1}^N(1+x+\cdots+x^{i-1})
$$
by inversion vectors. Fix $j$ disjoint pairs adjacent in that order. Swapping the two labels of any of these pairs in a target permutation changes only that pair's contribution to the **total** inversion count, in the sense that all other contributions have unchanged sum. Indeed the two labels have identical comparisons to every third label in the reference order. Thus on each orbit of target permutations under the swaps, the count is a base value plus the number of these pairs reversed. The base values, counted once per orbit, have generating polynomial $G_N(x)/(1+x)^j$.

For fixed nonnegative integers $j,r$,
$$
 \frac{[x^{\le m-r}]\,G_N(x)/(1+x)^j}{V_N(m)}
                  \longrightarrow \frac{q^r}{(1+q)^j},               \tag{1}
$$
where the coefficient notation takes the sum through the indicated degree. We also need, with $q_N=m/(N+m)$,
$$
          V_N(m)\asymp N^{-1/2}q_N^{-m}G_N(q_N).                    \tag{2}
$$
Here are details. In $A_j(x)=G_N(x)/(1+x)^j$ divide the factors of indices $2,4,\ldots,2j$ by $1+x$, leaving polynomials with nonnegative coefficients. Normalize each factor at $q_N$ to give independent integer variables with probability generating functions obtained by replacing $x$ by $q_N x$ and dividing by the value at $q_N$. Write $S_j$ for their sum. The unchanged variables are geometric variables of ratio $q_N$ conditioned to be less than their index. Since $q_N$ stays in a compact subinterval of $(0,1)$, truncation changes the first two moments at index $i$ by $O(i^2 q_N^i)$, and all third absolute moments are uniformly bounded. Consequently
$$
    \mathbf E S_j=m+O_j(1),\qquad
    \operatorname{Var} S_j\sim vN,\qquad v=q/(1-q)^2 .
$$
For each fixed integer $a$ we have $\sqrt N\Pr(S_j=m-a)\to(2\pi v)^{-1/2}$, with the left side bounded uniformly in $a$. Indeed all but $O_j(1)$ factors assign mass bounded below to both zero and one, so the modulus of the characteristic function on $[-\pi,\pi]$ is bounded by $e^{-c'Nt^2}$ for large $N$. After centering and rescaling $t=u/\sqrt N$, the third moment bound and Taylor expansion give the pointwise limit $e^{-vu^2/2}$. Fourier inversion and domination prove both statements. Now
$$
     [x^{\le m-r}]A_j(x)
       = A_j(q_N)q_N^{-m}\sum_{a\ge r} q_N^a\Pr(S_j=m-a).
$$
Geometric domination gives (2) at $j=r=0$ and the ratio (1).

## 2. Short windows

Write $H_h$ for the function $H$ of the [orthant short-window limit](../../p10d-orthant-hitting.md#1-short-windows) at parameter $h$. We claim
$$
   \frac{\Pr(\text{hit in }[0,L/N^4])}{p_N}
                         \longrightarrow H_h(Lh^4/4).               \tag{3}
$$
As in [the reversal argument, §§1–3](../../p10h-reversal.md), average over an independent uniform target order. With probability tending to one the pairs meeting on this window are disjoint, and the number $j$ of such pairs is tight. This follows by truncating the initial gaps and using the marked Poisson limit there. Every such pair is adjacent in the initial order, since otherwise an intervening particle would have met one of its members. Consequently the attained strict orders are encoded by a set $S\subseteq\{0,1\}^j$ of swap patterns relative to the starting order.

In the orbit calculation of §1, let $E$ record which of the $j$ pairs the target reverses. Its minimum distance to an attained order is the orbit's base count plus $r(E)=\min_{s\in S}d_{\rm Ham}(E,s)$, with $d_{\rm Ham}$ counting unequal bits. Thus the conditional hit probability divided by $p_N$ is the sum over $E$ of the left side of (1) with $r=r(E)$. For bounded $j$ it differs by $o(1)$ uniformly from
$$
                     \sum_{E\in\{0,1\}^j}\frac{q^{r(E)}}{(1+q)^j}.    \tag{4}
$$
The normalized hit probability conditional on the paths is always bounded by the number of attained orders. Uniform integrability from [the forest estimate](../../p10h-reversal.md#2-a-forest-estimate) therefore allows discarding all exceptional paths and then taking the cutoff on $j$ to infinity. The limiting expectation is that of (4) in the marked Poisson cloud of the reversal argument. Indeed the joint law of $j,S$ converges by the same truncation and total variation argument, ordering pairs by starting gap.

To identify this expectation consider the orthant problem with threshold $k_N=\lfloor N(1-h)/2\rfloor$ on the number of positives. In a window of length $L/(4N^2)$ reflect each coordinate according to its initial sign, retaining the absolute starting gap and the resulting path. Conditional on these paths the original initial signs are independent fair bits. Let $j$ count coordinates hitting zero and $S$ record their attained sign changes. The other coordinates keep their initial signs. The conditional hit probability divided by the binomial tail at $k_N$ is therefore
$$
       \sum_{E\in\{0,1\}^j}
       \frac{[x^{\le k_N-r(E)}]\,(1+x)^{N-j}}{[x^{\le k_N}]\,(1+x)^N}.
$$
For fixed $j$ this tends to (4) by successive binomial ratios, since $k_N/(N-k_N)\to q$. Indeed the tails divided by their last terms tend to $1/(1-q)$ by geometric domination, and the ratio of last terms tends to $(q/(1+q))^{r(E)}(1/(1+q))^{j-r(E)}$. The normalized probability is bounded by $2^j$ by summing over attained patterns, uniformly integrable since $j$ is binomial of bounded mean. By [the same cloud comparison](../../p10h-reversal.md#1-counting-orders-on-a-short-window) the limiting law of $j,S$ here coincides with the reversal law. Doubling the gap intensity divides the required time by four. In the orthant clock $D^2t$, with $D=N(1-2k_N/N)^2$, this window has limiting length $Lh^4/4$. The short-window proof there applies unchanged to lengths tending to this positive value by its Brownian rescaling. This proves (3).

## 3. Exponential overlap decay

For any two center orders $A,B$ at distance $d$, their radius-$m$ balls have intersection of size at most
$$
                        C V_N(m)e^{-c_1 d}                           \tag{5}
$$
for constants $C,c_1>0$ depending only on the limiting ratio. Write $D_A,D_B$ for distances of a variable permutation $\sigma$ from these centers, $z=\sqrt{q_N}$, and
$$
               Z(A,B)=\sum_\sigma z^{D_A+D_B}.
$$
We first show
$$
             Z(A,B)\le G_N(q_N)\left(\frac{2z}{1+z^2}\right)^d.
$$
Relabel so $A$ is increasing. Sort $B$ towards $A$ by adjacent inverted swaps. In one step exchange adjacent labels $x>y$ appearing in that order in $B$, obtaining $B'$. Pair every $\sigma$ having $y$ before $x$ with its partner exchanging these labels. In the partner, $D_A$ increases by $1+2k$, where $k$ counts labels strictly between $y$ and $x$ in value and strictly between their positions in $\sigma$. Meanwhile $D_B$ decreases by one. Passing from $B$ to $B'$ decreases the original permutation's second distance by one and increases its partner's by one. The ratio of the two paired contributions to $Z(A,B)$ and $Z(A,B')$ is therefore
$$
               \frac{z(1+z^{2k})}{1+z^{2k+2}}\le\frac{2z}{1+z^2}.
$$
Iterating proves the bound, whose base stays strictly below one.

The intersection size is at most $q_N^{-m}Z(A,B)$, since $U=D_A+D_B\le2m$ there. For $d\ge N/8$ the extra $O(\sqrt N)$ relative to (2) is absorbed by reducing the exponential rate. For $d<N/8$, at most $2d$ labels participate in any disagreement between the centers. Every other label has the same position in both orders. At least $N-1-4d$ edges between successive positions of $A$ have neither endpoint among the affected labels, so one can select at least a constant times $N$ disjoint pairs adjacent in both orders and agreeing in orientation.

Under the probability law proportional to $z^U$, condition on the orbit under these disjoint swaps of labels in $\sigma$. By the calculation of §1 applied to both orders, $U$ is a fixed base plus twice a binomial variable with the selected number of trials and parameter $q_N/(1+q_N)$. Its largest atom is $O(N^{-1/2})$, uniformly in the orbit, by Stirling's formula. Hence the intersection size is bounded by
$$
 q_N^{-m}Z(A,B)\,\mathbf E_{z^U}\big[z^{2m-U}\mathbf1_{U\le2m}\big]
                     \le C N^{-1/2} q_N^{-m}Z(A,B)
$$
by geometric summation. This proves (5) using (2).

## 4. Completion

In [the separation argument, §4](../../p10h-reversal.md#4-separating-the-windows), if $J$ independent groups force disagreements between two good unit windows, (5) bounds their joint conditional hit probability by $C B^2 p_N e^{-c_1 J}$, where $B$ now denotes the cutoff on attained orders. Independence gives the same summable bound $C_T B^2p_N e^{-c_T l^{1/4}}$ in their scaled separation $l$. The packing and covering proof of [§5](../../p10h-reversal.md#5-from-a-window-to-the-exponent) now applies with $H_h(Lh^4/4)$ in place of $H(L/4)$ by (3). Its ratio to $L$ tends to $h^4 K(h)/4$, proving the claim.
