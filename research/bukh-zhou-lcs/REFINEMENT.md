# Recursive refinement: an exponent below $0.382$

**Update:** The [sharp-order proof](SHARP.md) reaches the optimal power (1/3), superseding the upper exponent below.

Companion to the Bukh–Zhou counterexample. This is a quantitative
improvement of the same result, not a second problem.

Let $F(n)$ denote the least expected longest common subsequence length of
two independent permutations drawn from a common law on $S_n$. A minimum
exists by continuity on the probability simplex. The following improves
the elementary $O(n^{4/9})$ counterexample:
$$
 \boxed{n^{1/3}\le F(n)\le C n^\alpha,\qquad
 \alpha=(3-\sqrt5)/2=0.381966\ldots .}
$$
The lower bound is known from
[Houdré and Xu (2018)](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v25i2p50).
The exact exponent is not determined here.

## 1. Recurrence

Use the companion proof's $A_i=i^2x+iy+z$ and $B_i=2ix+y$ over
$\mathbb F_p$, where $p$ is an odd prime. Given $1\le t\le p$ put
$s=\lfloor p/t\rfloor$. Retain only the alphabet
$$
 \{0,\ldots,s-1\}\times\mathbb F_p\times\mathbb F_p
$$
of size $sp^2$. Choose $i$ uniformly, sort by
$([A_i],\lfloor[B_i]/t\rfloor)$, and break ties independently in each
block of size $m$ using an optimal law for $F(m)$ after a fixed
relabelling of that block. Both permutations are independent draws
from this same construction.

Restriction to a fixed subalphabet shows $F(n)\le F(N)$ whenever
$n\le N$. In the equal-index case there are $p\lceil p/t\rceil$ blocks,
each of size at most $st\le p$ since every combination of $(A_i,B_i)$
admits exactly $s$ letters. The unconditional contribution to the
expectation is therefore at most
$$
 \frac1p\,p\lceil p/t\rceil F(p)\le (2p/t) F(p).
$$

For distinct indices fix $d=i-j\ne0$. Let
$$
 H(d)=\#\{h\in\mathbb Z: |h|<s,\ 
                 \|dh\|_p<t\},\qquad
 \|v\|_p=\min([v],[-v]).
$$
The main point is that a **single** $H(d)$ bounds the contribution
from each integer carry of **every** primary cell, for all choices of
tie-breaks. Indeed on a cell $A_i=a,A_j=b$ one has
$$
 B_i=(a-b)/d+dx,\qquad B_j=(a-b)/d-dx.
$$
As in the elementary argument, $[B_i]+[B_j]$ has at most two values,
and on the selected letters having one fixed integer sum one of the
two coarse keys is constant. To see the latter, compare the first and
last letters in the common subsequence having that sum in that cell:
one representative does not increase, while its coarse key cannot
decrease. By monotonicity that coarse key stays constant throughout
these selected letters.

If this class is nonempty, fix any one of its $x$ values, $x_0$.
Every other $x$ in it yields $h=x-x_0$ with $|h|<s$ and
$\|dh\|_p<t$, since two representatives in one coarse bin differ by
less than $t$ and their field difference is $\pm dh$. Also $x$
determines the letter in the cell. Hence each class has size at most
$H(d)$. There are at most $2p-1$ primary cells on the subsequence,
so its total length is at most $4p H(d)$.

Conditional on distinct indices, $d$ is uniform over the nonzero field
elements. The term $h=0$ always counts. For each of the $2(s-1)$
nonzero integers $h$ with $|h|<s\le p$, $dh$ is uniform and nonzero,
so $\Pr(\|dh\|_p<t)\le 2(t-1)/(p-1)$. Thus
$$
 \mathbb E H(d)\le1+\frac{4(s-1)(t-1)}{p-1}\le5
$$
because $(s-1)(t-1)\le st-1\le p-1$. There is no union bound over
cells, and no independence between cells is needed. We have proved
$$
 \boxed{F(n)\le20p+\frac{2p}{t}F(p)\qquad
           (n\le p^2\lfloor p/t\rfloor).} \tag{R}
$$

## 2. Solving the recurrence

The choice $t$ of order $p^\alpha$ balances the terms if
$F(p)=O(p^\alpha)$. Since $n$ then has order $p^{3-\alpha}$, the
fixed point is $\alpha(3-\alpha)=1$. Here are explicit constants
to handle the endpoint exponent, rounding and the small cases.

Put $K=2^{16}$ and $C=2^{64}$. Induct strongly on $n$. For
$n\le 2^{96}$, $F(n)\le n\le Cn^\alpha$ since $\alpha>1/3$.
For larger $n$ choose by Bertrand's postulate a prime $p$ between
$\lceil(4Kn)^\alpha\rceil$ and $2\lceil(4Kn)^\alpha\rceil$. Then
$$
 2^{32}<p\le 4(4K)^\alpha n^\alpha < 2^{10} n^\alpha < n,
$$
where $1/3<\alpha<2/5$. Let $t=\lceil Kp^\alpha\rceil$. We have
$t\le2Kp^\alpha\le p$ since $p^{1-\alpha}>2^{32\cdot3/5}>2K$.
Therefore
$$
 p^2\lfloor p/t\rfloor\ge p^3/(2t)
   \ge p^{3-\alpha}/(4K)\ge n.
$$
By (R) and the induction hypothesis,
$$
 F(n)\le (20+2C/K)p
   \le (20\cdot 2^{10}+C/32)n^\alpha
   \le Cn^\alpha.
$$
This concludes the proof.

## 3. Known lower bound and the remaining gap

For completeness, given any three permutations, assign each letter
three integers: for each pair of permutations the longest common
subsequence length ending at that letter. The triples are distinct:
for any two different letters, at least two permutations agree on their
relative order, and appending the later letter strictly increases the
corresponding integer. Thus $n\le L_{12}L_{13}L_{23}$. By AM–GM and
taking expectations for three iid draws we obtain the known
$F(n)\ge n^{1/3}$.

The exponent of $F$ exists in the logarithmic sense: $F(mn)\le F(m)F(n)$
by using an optimal order of $m$ blocks and an independently chosen
single optimal order of $n$ letters copied identically inside every
block of a draw. For two draws the longest common subsequence length
is the product of those for the block orders and the within-block
orders, since the used blocks must form a common subsequence and each
can contribute at most the common within-block optimum. For fixed
$m>1$, bounding $n$ by the next power of $m$ and using monotonicity
shows $\limsup_{n\to\infty}\log F(n)/\log n\le\log F(m)/\log m$.
Taking the infimum over $m$ gives equality with the liminf. The
resulting exponent lies in $[1/3,(3-\sqrt5)/2]$.

