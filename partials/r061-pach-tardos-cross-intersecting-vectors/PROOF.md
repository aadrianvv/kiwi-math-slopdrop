# Cross-intersecting vectors over arbitrary sufficiently large alphabets

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r061.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

For $1\le r\le n$, consider $\mathcal A,\mathcal B\subseteq\prod_{i=1}^n[p_i]$ such that every $x\in\mathcal A,y\in\mathcal B$ agree in at least $r$ coordinates. A ball on coordinates $T$ of radius $i$ consists of all vectors differing from a given center in at most $i$ coordinates of $T$, with all coordinates outside $T$ unrestricted.

**Theorem.** If $\min_i p_i\ge512$, every pair maximizing $|\mathcal A||\mathcal B|$ consists of balls on the same coordinates with common center. In particular this proves [Pach–Tardos, Conjecture 3](https://arxiv.org/abs/1405.2805) above an absolute alphabet threshold independent of $r$. Their Theorem 7 has a sufficient threshold $r/2+o(r)$. We make no attempt to optimize 512.

The radii sum to $|T|-r$ and differ by at most one. For each size of $T$ take the smallest alphabets in $T$, as in their Theorem 4, so the exact maximum is obtained by comparing $n-r+1$ products. We will use their Lemmas 9 and 10 and the log-concavity from Theorem 4.

## Reduction to shifted supports

Suppose there is a maximizing pair that is not a pair of balls. By Lemma 10 there is such a monotone pair. That is, membership depends only on the support of deviations from the all-ones vector, and the two support families $A,B$ are down-sets. The condition becomes
$$
                 |S\cup T|\le t=n-r\qquad (S\in A,\ T\in B),          \tag{1}
$$
since we can avoid agreement everywhere in the union. Discard all irrelevant coordinates, those unrestricted on both sides, renaming $n,t$ accordingly. This preserves maximality and the failure to be balls. The two sides have the same irrelevant coordinates by maximality. We may assume $t\ge1$ since $t=0$ forces singleton balls.

Order the coordinates so $w_i=p_i-1$ is nonincreasing, and put $p=\min_i p_i$. Write $w(S)=\prod_{i\in S}w_i$ and $w(A)=\sum_{S\in A}w(S)$, so $w(A)=|\mathcal A|$. A random member of $A$ always means with probabilities proportional to these weights. Lemma 9 gives
$$
          \Pr_A(i\in S),\ \Pr_B(i\in T)\le 1/p_i.                    \tag{2}
$$
In fact the value in that lemma must be 1, since each noncentral letter has frequency at most $1/p_i$ by monotonicity.

Apply ordinary simultaneous left shifts to both support families. For $i<j$ replace $j$ by $i$ in sets containing only $j$ of this pair if the replacement was absent. Down-sets remain down-sets by the replacement rule. This preserves (1). Indeed a union can increase only if one set changes and the other contains $j$ but not $i$. The latter, being unchanged, originally had its replacement present, and that replacement with the first original set already gives the larger union size. The weights can only increase, so nontrivial shifts are possible only for equal weights. No coordinate becomes irrelevant, since after a shift even the receiving coordinate has frequency at most $2/p$ by (2), whereas an unrestricted coordinate has frequency at least $1-1/p$. Thus (2) holds anew after every shift. A nontrivial shift cannot produce a ball on all coordinates from a nonball, since the number of supports at each cardinality is preserved. The process terminates by decrease of the sum of indices. Both families are now closed under all left replacements.

In particular, for $S\in A,T\in B$ with $|S|+|T|>t$, some prefix satisfies
$$
             |S\cap[m]|+|T\cap[m]|\ge m+|S|+|T|-t.                    \tag{3}
$$
To see this, list all indices from both sets in increasing order with multiplicities. Holding at most $h=\max_{m\ge0}(|S\cap[m]|+|T\cap[m]|-m)$ jobs aside, one can assign the remaining indices distinct positions no later than their listed values. Simply hold aside the first $h$ and assign positions in order starting at one. In each family separately, complete its assigned positions to the original set size by adjoining the smallest unused positions within that set. Every prefix now contains at least its original number of indices, since the retained indices moved left and the added positions fill the earliest vacancies. The resulting two sets are therefore left shifts of the originals. Their union has size at least $|S|+|T|-h$, proving (3) by (1).

## A common scale for the two families

Let $F_l=\sum_{|S|\le l} w(S)$ and $W=\sum_i w_i$. Put $k=\lceil t/2\rceil$ and $R=F_k/F_{k-1}$. These ball sizes are log-concave (equivalently, convolve the coefficient sequence of $\prod_i(1+w_i z)$ with the constant sequence of ones). Extending a set in all ways by one element and counting each resulting set at most $k$ times gives
$$
          R\ge(n-k+1)(p-1)/k\ge p-1 .
$$

For each family take the least integer $s$ such that at least $3/4$ of its mass has size at most $s$. The two integers sum to at least $t$. Otherwise by log-concavity their ball product is at most $F_{\lfloor t/2\rfloor}F_{\lceil t/2\rceil}/R$, and even multiplying by $(4/3)^2$ gives less than the balanced ball product, a contradiction. Thus in at least one family the expected size is at least $t/8$. By (2), $t\le8n/p$. In this same family replace each possible element of a set missing 1 by 1. Each resulting set containing 1 is charged at most its weight times $W/w_1$, summing over the removed element. Consequently
$$
 t/8\le t/p_1+W/(w_1 p_1),\qquad w_1^2\le16W/t.
$$
Since $W/t\ge p(p-1)/8$ we obtain
$$
 \frac{t w_1}W\le4\sqrt{t/W}<1/40,\qquad
 R\ge (W-tw_1)/t\ge W/(2t)\ge p^2/20,\qquad w_1\le6\sqrt R.          \tag{4}
$$
The second bound again counts single-element extensions.

Write $\widehat F_l=F_k R^{l-k}$ also for real $l$. This dominates $F_l$ at integer arguments and gives the balanced product $\widehat F_l\widehat F_{t-l}=F_kF_{t-k}$. Choose $\alpha$ with $w(A)=\widehat F_\alpha$, so $w(B)\ge\widehat F_{t-\alpha}$ by optimality. Since both weights are at most $F_t$ we have $0\le\alpha\le t$. Round $\alpha$ to a nearest integer $i$ and put $j=t-i$. Then
$$
 w(A)\ge R^{-1/2}\widehat F_i,\qquad
 w(B)\ge R^{-1/2}\widehat F_j .                                    \tag{5}
$$
The probability of size below the corresponding radius is at most $R^{-1/2}$ on either side.

## Long dense prefixes

For a side of radius $i$ (interchange $i,j$ for the other), the following event has probability at most $(3/4)^M$ whenever $M\ge64$.

* The set has size $i+x$ for some integer $x\ge0$, and for some $m\ge\max(M,64x)$ it contains at least half the prefix $[m]$.

Indeed for fixed $m,x$ and any $s=\lceil m/2\rceil$ prescribed elements of this prefix, the weight at that size containing those elements is at most
$$
      w_1^s F_{i+x-s}\le \widehat F_i R^x(6/\sqrt R)^s,
$$
taken as zero if $i+x<s$. Summing over choices and using (5), the probability at fixed $m,x$ is at most
$$
  R^{1/2+x}2^m(6/\sqrt R)^{m/2}
      \le (2\sqrt6 R^{-29/128})^m\le(2/3)^m
$$
by $m\ge64$, $x\le m/64$ and (4). Summing $(1+m/64)(2/3)^m$ over $m\ge M$ gives the stated bound.

We next show that on either side the probability of exceeding the radius is below $1/4$. Otherwise let $X\ge1$ be the largest integer such that on one of the two sides at least $1/4$ of the mass reaches its radius plus $X$, say on the first. Choose $S\in A$ with $|S|=i+x,\ x\ge X$ outside the long dense prefix event with $M=64$. In $B$ more than half of the mass has size $j+y$ with $0\le y\le X$ and also avoids that event. For any such $T$, (3) requires a prefix $m<64x$, as both sets occupy less than half of every longer prefix. Since $|S\cap[m]|\le m$, this requires
$$
                |T\cap[\min(n,64x)]|\ge x+y\ge x.
$$
But (2) and Markov's inequality give probability at most $64/p<1/2$ for this, a contradiction.

In fact every $S\in A$ with $|S|=i+x,\ x\ge1$ has some dense prefix $m\ge64x$. Otherwise repeat the argument with this $S$ and the more than half of $B$ of size exactly $j$ avoiding the long dense prefix event. The same holds with the sides exchanged.

## Every extra set costs more than it adds

Suppose there is any set above its radius on either side. For each such set take its largest prefix length with at least half the prefix present. Let $M$ be the smallest of these lengths, attained by $S\in A$ after interchanging sides if necessary. We have $64\le M\le2t$ by the preceding argument and the size bound in (1). Thus on either side the extra mass above its radius is at most an $\epsilon=(3/4)^M$ fraction by the long dense prefix bound. Hence
$$
      (1-\epsilon)w(A)\le F_i,\qquad(1-\epsilon)w(B)\le F_j.          \tag{6}
$$

Now any $j$-set avoiding $[M]$ and occupying less than half of each prefix longer than $M$ cannot belong to $B$. Indeed it has no witness for (3) with $S$. We bound the weight of these missing sets from below.

On $j$-sets of the full ground set with probabilities proportional to their weights, even conditional on avoiding at most $M$ fixed elements, the probability of containing any further given element is at most
$$
        \frac{t w_1}{W-(M+t)w_1}\le\frac1{16}.                       \tag{7}
$$
This remains true after prescribing the presence of any other elements, provided the conditioning is possible. To see it, from a set containing the given element replace it in every way by an available one. The total new weight per set is at least the old weight times $(W-(M+t)w_1)/w_1$, and the multiplicity at any new set is at most $t$. Use (4).

It follows that the chance to avoid $[M]$ is at least $(15/16)^M$. Conditional on avoidance, the probability of occupying at least half the prefix of length $m>M$ is at most $2^m(1/16)^{m/2}=2^{-m}$ by successive use of (7). Thus at least half the avoiding mass satisfies every required prefix bound. The weight of the $j$-sets is at least $F_j/2$ by the single-element extension bound $(W-tw_1)/t>2$ for the successive ratio $F_j/F_{j-1}$ when $j\ge1$, and trivially for $j=0$. Hence in the second inequality of (6) the right-hand side can be reduced to
$$
        F_j(1-\tfrac14(15/16)^M).
$$
Since $(15/16)^M/4>2(3/4)^M$ for $M\ge64$, multiplying in (6) gives $w(A)w(B)<F_iF_j$, impossible. There are therefore no extra sets. Maximality gives both full balls, the desired contradiction. $\square$

## Prior work and what is new

[Pach and Tardos, Conjecture 3 and Theorems 4, 7, 8](https://arxiv.org/pdf/1405.2805#page=4) ask for a maximizing pair of balls in general and require all maximizers to be such pairs if all alphabets have size at least three. Their threshold in Theorem 7 grows with $r$; their Theorem 8 covers few relevant coordinates. The proof here uses their monotone reduction and marginal bound but obtains an absolute sufficient threshold. It does not settle the general conjecture. See [the prior-work discussion](PRIOR.md) and [the report](../../review/reports/r061.md#5-prior-work).

The same argument applies to [common heterogeneous product measures](weighted.md). A [boundary exchange](mixed/PROOF.md) gives a second sufficient condition for alphabets of size at least three. For [one nonbinary alphabet](mixed/ONE.md) there is a maximizing pair of balls; with [at least $2r$ binary coordinates](mixed/MANY.md), every maximizing pair leaves the nonbinary coordinates free. The [binary argument](mixed/BINARY.md) includes the known Matsumoto–Tokushige optimum, not a separate novelty claim. See also the [mixed-alphabet sources](mixed/PRIOR.md).

## Reproducibility

None of the proofs needs computation. From this directory `python3 mixed/check.py` (Python 3.10 or later, standard library, about one second) checks the one-nonbinary formula by optimizing over four compressed sections for at most eight binary coordinates, five choices of the other alphabet size, and all admissible agreement thresholds. Expected output: `All 225 cases passed`.
