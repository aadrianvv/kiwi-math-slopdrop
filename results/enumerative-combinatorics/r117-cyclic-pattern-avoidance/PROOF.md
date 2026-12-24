# Cyclic reverse layered permutations have a computable exponential growth constant

**Research draft, 12 December 2026.** Proposed proof with an elementary finite enumeration. No claim of peer review, Lean certification or priority.

Let $C_N$ count permutations of $[N]$ avoiding both 132 and 213 in one-line notation and consisting of a single cycle. These are the cyclic reverse layered permutations. Write $A_N$ for those whose last layer has length one and $B_m$ for the **balanced** ones of size $2m$ (a layer ends at position $m$).

**Theorem.** There are computable positive constants $\lambda,c_0,c_1,b,a$ with

$$
1.322<\lambda<1.34,\qquad
C_{2m+j}\sim c_j\lambda^{2m+j}\quad(j=0,1),\qquad
B_m\sim b\lambda^{2m},\qquad
A_N/C_N\longrightarrow a.
$$

Each relative error decays exponentially. In particular $B_m/C_{2m}$ tends to a strictly positive constant. The same $\lambda^2$ governs the number of ordered pairs of compositions of $m$ whose seaweed graph is a single path. The [companion proof](../../../partials/r182-seaweed-tails/PROOF.md) treats all fixed indices and gives strict log-concavity in a linear range of indices.

This gives $\alpha=\log_2\lambda$ in [Huang, Problem 5.1](https://arxiv.org/abs/1808.08462v2), proves his Conjecture 5.1, and answers both parts of [Laudone, Question 4.13](https://arxiv.org/abs/2607.21466v1). Huang's upper bound had base $\sqrt2$, and Laudone's lower bound had base $1.23693$. The numerical estimate $2^{0.38}$ in Huang is below the proved interval. The ratio theorem also implies Laudone's Conjecture 4.12 for sufficiently large sizes via his Lemma 4.8, since $\lambda^4>\lambda^2+1$. The [all-size inequality](../r177-laudones-inequality/PROOF.md) follows by a separate finite certificate. A closed formula for $C_N$ is outside the claim.

The proof uses two cuts one position apart in different rows of a diagram. They allow two paths to be joined by identifying one endpoint. Once every such junction is removed, an elementary parity count makes the remaining series converge strictly beyond the growth radius.

## 1. Balanced diagrams and the two sizes of a path

A composition gives a permutation by writing increasing blocks of its prescribed lengths, all letters of each block larger than all letters of subsequent blocks. These permutations avoid the pair. Conversely the letters up to and including the maximum must increase by 213 avoidance, and all must exceed the remaining letters by 132 avoidance. Iteration proves the characterization. Reversing the list of lengths inverts the permutation.

A balanced composition has the form $(U,\operatorname{rev}V)$ for ordered compositions $U,V$ of $m$. Draw the $m$ vertices in order. Above them reverse each block of $U$ by joining its first vertex to its last, second to penultimate, and so forth, leaving the middle vertex of odd blocks unmatched. Do the same below for $V$. Retain parallel edges. Call the two block reversals $u,v$, counting unmatched vertices as fixed. The original permutation exchanges halves, acting by $u$ on the way over and $v$ on the way back when the second half is numbered from right to left. Hence cyclicity means that $vu$ has one cycle. On each path component, alternating reflections give one cycle of the product, and on each even cycle they give two (traverse two edges per step, turning at unmatched ends). Isolated vertices count as paths. Thus cyclicity is equivalent to the entire diagram being a **single path**. This is the standard seaweed graph interpretation of the balanced product criterion.

For $m>1$ a path has exactly two odd blocks, one unmatched incidence per endpoint. There cannot be a common internal cut, since it disconnects the diagram. In particular the terminal blocks have distinct sizes (if both are the entire row the two reflections coincide). Write $t$ for the smaller terminal size. Each path gives one balanced object of size $2m$ and, by deleting the smaller terminal block from the composition, exactly one unbalanced object of size $2m-t$. For $m=1$ the corresponding sizes are 2 and 1.

Here are details of the latter correspondence, using [Huang's equalization, Lemma 4.1](https://arxiv.org/abs/1808.08462v2). In an unbalanced composition write the block straddling the halfway point as $x$, with total lengths $p,q$ before and after it. If $p=q$, this block gives fixed points, so only size 1 is cyclic. By reversal suppose $p<q$. Then $t=p+x-q$ satisfies $0<t<x$. Insert a block of length $t$ just after $x$. This balances the composition and the new block is precisely the smaller terminal block. After shifting old positions greater than $p+x$ by $t$, the sole change to the permutation arrows is subdivision of the arrows from the first $t$ positions of the $x$ block. Their old targets $q+1,\ldots,q+t$ are now reached through the inserted positions, in order. Thus cyclicity is preserved in both directions. Conversely deleting a smaller terminal block $t$ opposite $x>t$ gives exactly these inequalities, so the construction is bijective. For $m>1$ the smaller block belongs to a row with at least two blocks. Consequently the last layer has size 1 exactly when the bottom row begins with a singleton, for both sizes.

## 2. Splitting at neighboring cuts

A cut at $i$ separates vertices $i$ and $i+1$. In a diagram with no common internal cuts, call $j$ a junction if one row has a cut at $j-1$ and the other at $j$, with $2\le j\le m-1$. Split into the two intervals $[1,j]$ and $[j,m]$. In the row cut at $j-1$, add a singleton $j$ to finish the left interval. In the other row add a singleton $j$ to begin the right interval. All edges lie in one interval or the other. The two diagrams share just vertex $j$ and are paths if the original was a path.

Conversely, take two path diagrams of sizes at least 2. Require a terminal singleton of the left one and an initial singleton of the right one in **opposite** rows. Delete those two singleton blocks and concatenate the remaining lists row by row. This identifies the indicated endpoints and produces a path. The two cuts flanking the shared vertex are present. All other internal cuts are inherited with the same rows, so the set of junctions is exactly the union of the old ones and the new one. This includes the case of two consecutive junctions.

Call a diagram without junctions or common internal cuts *unsplit*. In the following series only single paths are counted. Use length $\ell=m-1$ so gluing adds lengths.

* $P(x)$ counts unsplit paths of size at least 2 with an initial top singleton and a terminal singleton in either row, weighted by $x^\ell$.
* $F(x)$ drops the terminal condition, keeping the initial top singleton and $m\ge2$.
* $H(x)$ counts all unsplit paths, including size 1, weighted by $x^m$.

For a marked last piece define

$$
G(z)=\sum_{D\in F}\big(z^{2\ell}+z^{2\ell-t}\big),\qquad
J(z)=z+z^2+\sum_{D\in H,\ m\ge2}\big(z^{2m}+z^{2m-t}\big).
$$

The symbol for a series in a summation denotes its class. The last piece retains its two terminal block sizes under gluing, since its removed singleton is initial and the piece has size at least 2.

There are two row choices for the terminal singleton of the first piece. Reversing the order of vertices converts that piece to the class counted by $F$. Each later piece has its initial row prescribed, so the intervening pieces contribute a sequence of $P$'s and the final one contributes $F$ or $G$. For the last-layer condition, fixing the initial bottom singleton makes the first piece a $P$ with one choice of orientation, or a single $G$ if there is no split. Hence

$$
\begin{aligned}
\sum_{m\ge1} B_m x^m &=H(x)+\frac{2x F(x)^2}{1-P(x)},\\
\sum_{N\ge1} C_N z^N &=J(z)+\frac{2z^2 F(z^2)G(z)}{1-P(z^2)},\\
\sum_{N\ge1} A_N z^N &=z+z^2+\frac{z^2 G(z)}{1-P(z^2)}.
\end{aligned}
$$

## 3. Convergence of the unsplit series

Consider the first $L$ potential internal cut positions in an unsplit diagram. Suppose $h$ cuts there end odd blocks. Specify these positions and their rows in at most $\binom Lh 2^h$ ways. Between successive specified positions, each row can cut only in a fixed parity, determined by its previous odd cuts and the starting boundary 0. For an interval of $s$ unspecified positions there are two cases.

* Equal parities allow at most $3^{\lceil s/2\rceil}$ choices, since a common cut is forbidden.
* Opposite parities prescribe the row at each position. Adjacent selected positions would be a junction, so there are at most $\mathrm{Fib}_{s+2}$ choices, with $\mathrm{Fib}_0=0,\mathrm{Fib}_1=1$.

Each bound is at most $2(\sqrt3)^s$. Thus there are at most

$$
2\binom Lh 4^h(\sqrt3)^{L-h}
$$

possible cut lists. For paths $h\le2$. Taking $L=m-1$ proves convergence of $H,F,P$ in $|x|<1/\sqrt3$. For the marked terms with $t$ deleted, every internal cut is at most $L=m-t$, so this same count determines both rows once $m,t$ are given. Since $2m-t=2L+t$, summing over $t\ge1$ proves convergence of $J,G$ in $|z|<3^{-1/4}$. The factor $z^{-2}$ for $G$ merely shifts exponents. These bounds give effective geometric tails with polynomial factors.

## 4. A finite threshold and rigorous bounds

For $P$, both odd blocks are prescribed singletons at the extremes. Thus internal cuts are top at odd positions and bottom at even positions. Their set contains $1,\ell$ and has no adjacent positions. Conversely each such set gives the two rows uniquely, and one tests whether their reflection product has one cycle. Here is complete pseudocode to obtain $p_i=[x^i]P$ through any limit $M$.

~~~
visit(S):
    i = max(S)
    n = i + 1
    u = reversal of blocks on [n] cut at the odd members of S
    v = reversal of blocks on [n] cut at the even members of S
    if v composed with u has one cycle: p[i] += 1
    for j from i+2 to M: visit(S union {j})
initialize p to zero and visit({1})
~~~

The first 18 values are

$$
1,0,0,1,0,3,0,4,2,13,4,14,14,49,30,73,58,181.
$$

They give $\sum_{i=1}^{18}p_i(15/26)^i>1$ and $15/26<1/\sqrt3$. Hence $P(r)=1$ at a unique positive $r<1/\sqrt3$ within that disk. The derivative is positive. Equality in the triangle inequality and $p_1=1$ exclude any other root of $1-P$ on $|x|\le r$.

For the tighter interval the next twelve values are

$$
154,324,270,721,656,1425,1206,2886,2746,6022,5318,11769.
$$

Writing $P_{30}$ for the truncation, $P_{30}((500/661)^2)>1$. For $i\ge4$ there are at most $\mathrm{Fib}_{i-2}$ candidate sets since only positions $3,\ldots,i-2$ remain optional. With $q=(50/67)^2$ this gives

$$
P(q)\le P_{30}(q)+q^{31}
\frac{\mathrm{Fib}_{29}+q\mathrm{Fib}_{28}}{1-q-q^2}<1.
$$

All finite inequalities use rationals. Run `python3 results/enumerative-combinatorics/r117-cyclic-pattern-avoidance/checks/replay.py` from the repository root to reproduce them. The [script](checks/replay.py) additionally compares the bivariate splitting formula with all ordered composition pairs through size 8 and the two-size correspondence with direct cyclic enumeration through size 13.

## 5. Asymptotics

Set $\lambda=r^{-1/2}$ and write $G(z)=G_0(z^2)+zG_1(z^2)$. Both series have nonnegative coefficients and are positive at $r$ by the size-2 path. All numerator series, after separating odd and even parts, are analytic in a disk strictly larger than $|x|\le r$. By isolated zeros one can choose such a disk in which the only denominator zero is $r$. Subtracting the simple pole and applying Cauchy's estimate to the remainder gives the asserted exponential relative error. Explicitly,

$$
b=\frac{2F(r)^2}{P'(r)},\qquad
c_j=\frac{2F(r)G_j(r)}{\lambda^j P'(r)},\qquad
a=\frac1{2F(r)}.
$$

Thus the balanced proportion tends to $F(r)/G_0(r)$, strictly between 0 and 1 (a path with even $t$ exists, for example rows $(1,2)$ and $(3)$). The convergence bounds and finite tests make each constant computable to arbitrary precision.

## Literature and scope

The avoidance problem and balanced reduction come from [B. Huang (2018, revised 2019)](https://arxiv.org/abs/1808.08462v2). [R. Laudone (2026)](https://arxiv.org/abs/2607.21466v1) gives a four-move generation procedure, the previous lower bound and the balanced product criterion. [He](https://doi.org/10.5281/zenodo.25034262) gives a spin sum for the exact fixed-size counts. Our claim concerns asymptotics. The seaweed connection uses the classical block-reflection model, discussed by [Archer, Geary and Laudone](https://arxiv.org/abs/2512.05890v3) and [Lu](https://arxiv.org/abs/2610.25547v1). Decomposition at **common** cuts is standard in this literature. The additional split one vertex apart and the strict radius comparison are the steps driving these proposed asymptotics. A December 2026 search of arXiv for cyclic avoidance and seaweed meanders, and checks of the Kiwi catalog and solved-conjectures contents, found no matching theorem. This search cannot exclude parallel or unindexed work.
