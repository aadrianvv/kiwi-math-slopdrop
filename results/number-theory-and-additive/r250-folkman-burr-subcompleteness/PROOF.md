# Linear-growth multisets and the exact perturbation threshold for polynomial sequences

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r250.md)

For an indexed sequence $`A=(a_n)`$ of positive integers, let $`P(A)`$ be its finite subset sums, including zero. We use **distinct indices**; equal values at different indices are allowed. A sequence is *subcomplete* if $`P(A)`$ contains an infinite arithmetic progression of positive step, and *complete* if $`P(A)`$ contains every sufficiently large integer. Prefixing either word with *strongly* means that the property persists after every finite deletion.

## Results and scope

**Theorem 1 (linear growth).** If $`a_n=O(n)`$, with any implied constant and without a monotonicity assumption, then $`A`$ is strongly subcomplete.

In particular this answers the first question of [J. Folkman, *On the representation of integers as sums of distinct terms from a fixed sequence*, Canad. J. Math. 18 (1966), 643–655, §4, p. 655](https://doi.org/10.4153/CJM-1966-065-2). His terminology on p. 643 makes "increasing" nondecreasing. [Erdős and Graham, *Old and New Problems and Results in Combinatorial Number Theory* (1980), p. 54](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=50), ask explicitly about $`a_n<cn`$ for **some** $`c`$ and all $`n`$.

There is a quantifier distinction with the solved formulation of [Erdős Problem 343](https://www.erdosproblems.com/343). [Szemerédi and Vu, *Long arithmetic progressions in sumsets: thresholds and bounds*, J. Amer. Math. Soc. 19 (2006), 119–169, Theorem 6.3](https://arxiv.org/pdf/math/0507539#page=28), prove that **there exists** $`C`$ such that $`A(x)\ge Cx`$ for all large $`x`$ suffices, counting occurrences. Their proof takes $`C`$ sufficiently large (see [p. 30 of the preprint](https://arxiv.org/pdf/math/0507539#page=30)). Theorem 1 gives this implication for **every** $`C>0`$: if no value occurs infinitely often, sort the occurrences to see the equivalence with a linear upper bound, changing constants. For a discussion of the distinction and formalizations see [the separate formulations here](https://erdosproblems.ai/wiki/problems/additive_bases/E0343). We make no claim to the already known sufficiently-large-constant theorem or to the distinct-set square-root question.

**Theorem 2 (perturbed polynomials).** Let $`f`$ be a real polynomial of degree $`d\ge2`$ with positive leading coefficient. Let $`E(n)\ge1`$ be nondecreasing with $`E(n)=o(n^d)`$. The following are equivalent:

1. $`\sum_{n\ge1}1/E(n)=\infty`$.
2. Every positive integer sequence $`s_n=f(n)+O(E(n))`$ is strongly subcomplete.
3. Every such sequence is subcomplete.

The implication $`3\Rightarrow1`$ is the destructive perturbation theorem of Burr and Erdős. In the other direction no smoothness beyond monotonicity of $`E`$ is required. For instance $`O(n\log(2n))`$ errors always preserve subcompleteness, whereas $`O(n\log^{1+\epsilon}(2n))`$ errors can destroy it.

Together these theorems answer **yes** to [Burr's Question 6 in R. L. Graham, *On sums of integers taken from a fixed sequence* (1971), p. 35](https://mathweb.ucsd.edu/~ronspubs/71_08_integer_sums.pdf#page=14): $`s_n=f(n)+O(n)`$ is subcomplete for *any* polynomial $`f`$. Degrees at most one follow from Theorem 1, and positive terms force positive leading coefficient in higher degrees. For comparison, [Burr (1979)](https://msp.org/pjm/1979/85-2/pjm-v85-n2-p06-s.pdf#page=2) proves the polynomial assertion with errors $`O(n^\alpha)`$ for $`\alpha<1`$, and [Burr and Erdős (1981), p. 447](https://users.renyi.hu/~p_erdos/1981-02.pdf#page=2) explicitly discuss the missing endpoint.

**Additional conclusions.** In both positive results one may even delete any set of indices of natural density zero and still obtain subcompleteness. Under these same positive hypotheses, the original sequence is strongly complete if and only if for every prime $`p`$ infinitely many terms are not divisible by $`p`$.

## Prior work and what is new

The proof uses a fixed-step progression principle in the tradition of [Bergelson and Simmons, *New examples of complete sets, with connections to a Diophantine theorem of Furstenberg*, Theorem 2.1](https://arxiv.org/abs/1507.02208). The [28 November 2026 formalization submitted by @cjchaffin of the square-root-two variant of Erdős 344](https://github.com/lefttosolve2/open-math-agents/blob/cdfb68e941c805e1922e1a8c0099eb383ac1fc9f/proofs/Erdos344.erdos_344.variants.sqrt_two.lean) uses two bounded-gap summands, a piecewise Bohr theorem and irrational phase divergence in its superlinear case for **sets**. [A. Guo, *Subcompleteness under subexponential perturbations*, v2, 11 December 2026, Lemmas 2.1–2.2](https://arxiv.org/pdf/2612.09355v2#page=3), already gives an indexed fixed-step principle sufficient here with only **two** bounded-gap summands before the final reserve. The proof below instead uses three and finite Fourier inversion, so it needs no sumset structure theorem. The linear result then needs only a short continued-fraction estimate.

[Guo's Theorem 1.1](https://arxiv.org/pdf/2612.09355v2#page=2) gives the reciprocal-series threshold for **existence** of a specially constructed reference sequence of exponential growth. The proof of Lemma 2.4 there also uses successive convergent denominators to transfer divergence and avoid counting a block repeatedly. We do not claim either technique or the threshold in that existence problem. The point of Theorem 2 here is that **every prescribed polynomial** of the specified degree and sign works under subleading errors. A finite-difference estimate forces phase divergence at suitable convergent-denominator scales even after density-zero deletions; a positive proportion estimate on every dyadic interval is not required.

The [unranked companion](RECIPROCAL.md) records a different issue from the next question on Graham's page: what can fail when the sequence being perturbed is not a polynomial and the perturbation makes its values nonintegral.

## 1. A fixed-step principle

Call an infinite sequence $`B=(b_j)`$ of positive integers balanced here if

```math
\sup_j\left(b_j-\sum_{i<j} b_i\right)<\infty. \qquad\text{(1)}
```

This property survives every finite deletion. Then $`P(B)`$ has bounded gaps: for a prefix, adjoining $`b_j`$ takes the union of the previous set and its translate by $`b_j`$. The two spans overlap or leave a gap bounded by (1); induction bounds all successive differences, since the endpoints belong to the sets. The prefix spans tend to infinity.

For every fixed integer $`q\ge1`$, the normalized set

```math
Y_q(B)=\{v\in\mathbb Z_{\ge0}:qv\in P(B)\}
```

also has bounded gaps. Take a finite initial segment containing all occurrences of residue classes modulo $`q`$ which appear finitely often and at least $`q`$ copies of every infinitely recurring class. Subset sums of this segment cover the subgroup generated by the recurring classes, since coefficients may be reduced modulo $`q`$. Every tail sum can therefore be corrected to a multiple of $`q`$ by adding a bounded initial sum. Apply the bounded-gap argument to the tail and divide by $`q`$.

We write $`\mathbb T=\mathbb R/\mathbb Z`$ and use $`\|x\|`$ for distance to zero in $`\mathbb T`$, with the maximum metric on $`\mathbb T^r`$.

**Lemma 1.** Suppose $`C=(c_j)`$ is a sequence of positive integers satisfying

```math
\sum_j\|c_j\alpha\|=\infty\qquad(\alpha\text{ irrational}). \qquad\text{(2)}
```

For each $`\theta\in\mathbb T^r`$ there is $`q\ge1`$ such that every integer multiple of $`q\theta`$ is in the closure of $`\{m\theta:m\in P(C)\}`$.

*Proof.* Let $`H`$ be the intersection over $`k`$ of the closures of the sets of $`m\theta`$ for subset sums $`m`$ of the tail $`j\ge k`$. This is a closed subsemigroup containing zero: approximate two points successively, starting the second approximation after the finitely many indices of the first. It is a subgroup, since for $`x\in H`$ compactness gives positive integers $`l\to\infty`$ with $`lx\to0`$, hence $`(l-1)x\to-x`$.

If $`h\in\mathbb Z^r`$ annihilates $`H`$ then $`h\cdot\theta`$ is rational modulo one. Otherwise, representing $`c_j h\cdot\theta`$ in $`[-1/2,1/2]`$, the terms of one sign have divergent sum of absolute values by (2). In every tail take terms of that sign up to the first time their absolute sum reaches $`1/4`$. It is at most $`3/4`$, so the resulting $`m\theta`$ has $`\|m h\cdot\theta\|\ge1/4`$. A limit point as the tail starts tend to infinity belongs to $`H`$, a contradiction.

The annihilator is a subgroup of $`\mathbb Z^r`$, hence finitely generated. Let $`q`$ clear the denominators of the generators evaluated on $`\theta`$. Then $`q\theta\in H`$. Indeed the continuous function $`x\mapsto\mathrm{dist}(x,H)`$ is $`H`$-invariant, so its Fourier coefficients vanish outside the annihilator, by translating the integral. Its product Fejér means therefore agree at $`q\theta`$ and $`0`$; uniform convergence gives distance zero. This proves the lemma. $`\square`$

**Lemma 2.** Suppose a sequence contains five disjoint subsequences $`B_1,B_2,B_3,C,R`$, disjoint in indices. If $`B_1,B_2,B_3,R`$ satisfy (1) and $`C`$ satisfies (2), it is subcomplete.

*Proof.* For large integers $`M`$, take in $`\mathbb Z/M\mathbb Z`$ the sets

```math
X_i=P(B_i)\cap[M/8,M/4],\qquad 1\le i\le3.
```

By bounded gaps all have density at least a constant $`\rho>0`$ independent of $`M`$. Write $`f_i=1_{X_i}`$ and $`F=f_1*f_2*f_3`$, with normalized counting measure for convolution and Fourier transform. Some $`u_M`$ has $`F(u_M)\ge\rho^3`$ by the mean. Every triple sum lies in $`[3M/8,3M/4]`$ with no wraparound, so the representative of $`u_M`$ is in this interval.

Put $`\eta=\rho^3/8`$, and select the frequencies $`k`$ with $`|\widehat f_1(k)|\ge\eta`$. Their number is bounded by $`\eta^{-2}`$ by Parseval. Write $`\theta_M`$ for the vector of their $`k/M`$ in $`\mathbb T`$, in increasing order of representatives $`0\le k<M`$. For every integer $`t`$, Fourier inversion gives

```math
|F(u_M+t)-F(u_M)|\le 2\eta+2\pi\|t\theta_M\|_\infty. \qquad\text{(3)}
```

Indeed $`\sum_k|\widehat f_2(k)\widehat f_3(k)|\le1`$ by Cauchy–Schwarz and Parseval. On omitted frequencies use the factor $`2\eta`$, and on selected ones use $`|\widehat f_1(k)|\le1`$ and the phase difference bound.

Pass once to a subsequence $`M\to\infty`$ with fixed vector length and $`\theta_M\to\theta`$. Choose **one** $`q`$ for this limit by Lemma 1. Given $`L`$, for each $`0\le l\le L`$ fix $`m_l\in P(C)`$ with

```math
\|(lq-m_l)\theta\|_\infty<\rho^3/(16\pi).
```

For sufficiently large $`M`$ in the chosen subsequence all the finitely many inequalities hold with $`\theta_M`$ and twice the tolerance. By (3), $`F(u_M+lq-m_l)>0`$. The integers $`u_M+lq-m_l`$ belong to $`[0,M)`$ since the shifts are fixed while $`M`$ grows. Thus these are actual triple sums, not just congruent to triple sums. Adding back $`m_l`$ gives

```math
u_M+q[0,L]_{\mathbb Z}\ \subset\ P(B_1\cup B_2\cup B_3\cup C).
```

The index sets from $`C`$ used for different $`l`$ need not be disjoint; each equality is a separate representation.

Choose $`L`$ at least the maximum gap of $`Y_q(R)`$. Since $`0\in Y_q(R)`$, we have $`Y_q(R)+[0,L]_{\mathbb Z}=\mathbb Z_{\ge0}`$. This extends the displayed progression to an infinite one. $`\square`$

## 2. Linear growth

Allow any deletion of a density-zero set of indices. If a surviving value occurs infinitely often, its multiples give the result. Otherwise the surviving values tend to infinity. Split the remaining indices cyclically into five subsequences. The $`j`$th index in each is $`O(j)`$, so each resulting sequence $`(b_j)`$ has $`b_j=O(j)`$ and $`\sum_{i<j}b_i/j\to\infty`$. This proves (1).

In fact **any** sequence $`c_j\le K j`$, $`K\ge1`$, satisfies (2). For irrational $`\alpha`$ take infinitely many reduced fractions $`p/q`$ with $`|\alpha-p/q|<q^{-2}`$. For

```math
q/(4K)\le j\le q/(2K)
```

we have $`1\le c_j\le q/2`$, whence

```math
\|c_j\alpha\|\ge 1/q-c_j/q^2\ge 1/(2q).
```

Each such interval for large $`q`$ contributes a positive constant depending only on $`K`$, and infinitely many can be taken disjoint. Lemma 2 proves Theorem 1.

The jump construction in [Folkman, §4](https://doi.org/10.4153/CJM-1966-065-2) also shows that the linear envelope is sharp in a uniform sense. If $`G(n)\ge1`$ is nondecreasing and $`G(n)/n`$ is unbounded, some nondecreasing positive integer sequence $`a_n\le G(n)`$ is not subcomplete. Start with value $`1`$ and extend the current constant value $`v`$ until a new index $`n`$ with $`G(n)\ge (v+2)n`$, then jump to $`\lfloor G(n)\rfloor`$ and repeat. At each such index $`a_n-\sum_{i<n}a_i\to\infty`$ along the jumps, leaving unbounded gaps among the subset sums.

## 3. Perturbed polynomials

Assume $`\sum_n1/E(n)=\infty`$, and take $`|s_n-f(n)|\le K E(n)`$, increasing the constant $`K\ge1`$ to cover all indices. Write $`a>0`$ for the leading coefficient. Since $`s_n\sim a n^d`$, after deleting any density-zero set $`D`$ and splitting the survivors by **original index** modulo $`5`$, each of the five sequences has $`j`$th term asymptotic to $`a(5j)^d`$. Four may therefore be used in (1). We prove (2) for the fifth, say the surviving indices $`n\equiv0\bmod5`$.

Fix an irrational $`\alpha`$, with convergents $`p_j/q_j`$, ignoring finitely many initial terms. Set

```math
Q_j=q_{j+1},\qquad \delta_j=|q_j\alpha-p_j|,\qquad
\frac1{2Q_j}<\delta_j<\frac1{Q_j}.
```

Choose a constant $`\lambda>0`$ so small that $`2^d K\lambda\le1/32`$. If $`E`$ is unbounded put

```math
N_j=\max\{n:E(n)\le\lambda Q_j\}
```

for all large $`j`$. Two facts are essential:

```math
N_j/Q_j^{1/d}\longrightarrow\infty,\qquad
\sum_j N_j/q_j=\infty. \qquad\text{(4)}
```

For the first, $`E(N_j+1)>\lambda Q_j`$ while $`E(N_j+1)=o((N_j+1)^d)`$. For the second, the indices with $`\lambda q_j<E(n)\le\lambda Q_j`$ contribute at most $`N_j/(\lambda q_j)`$ to $`\sum_n1/E(n)`$, and these bands exhaust a tail. When $`E`$ is bounded simply take $`N_j=Q_j`$ instead. Inequalities (4) and $`E(N_j)\le\lambda Q_j`$ then hold for all large $`j`$ since $`d\ge2`$.

Let $`h_j`$ be a positive multiple of $`5`$ nearest to

```math
(4a d!\,\delta_j)^{-1/d}.
```

Thus $`h_j=O(Q_j^{1/d})=o(N_j)`$ and $`\delta_j a d! h_j^d\to1/4`$. For each starting multiple $`n`$ of $`5`$ in $`[N_j/2,3N_j/4]`$, all $`n+i h_j`$, $`0\le i\le d`$, lie in $`[N_j/2,N_j]`$ for large $`j`$. Excluding starts for which at least one of the indices was deleted costs at most $`(d+1)|D\cap[1,N_j]|=o(N_j)`$. There remain $`\gg N_j`$ starts.

For each remaining start the $`d`$th finite difference of $`f`$ is exactly $`a d!h_j^d`$. Consequently

```math
\left|\delta_j\sum_{i=0}^d(-1)^{d-i}\binom di s_{n+i h_j}-\frac14\right|
\le o(1)+2^d K \delta_j E(N_j)<\frac18. \qquad\text{(5)}
```

The expression inside the absolute value before subtracting $`1/4`$ thus has distance at least $`1/8`$ from the integers. By the triangle inequality on the circle, some index $`m=n+i h_j`$ satisfies

```math
2^{-d}/8\ \le\ \|\delta_j s_m\|=\|q_j\alpha s_m\|\ \le\ q_j\|\alpha s_m\|.
```

The equality uses **integer $`s_m`$**, not integer coefficients for $`f`$. Each $`m`$ can occur in at most $`d+1`$ starts, so

```math
\sum_{\substack{N_j/2\le m\le N_j\\5\mid m,\ m\notin D}}\|\alpha s_m\|
\gg_d N_j/q_j. \qquad\text{(6)}
```

To eliminate overlaps, group $`j`$ by $`2^k\le N_j<2^{k+1}`$. In each nonempty group the sum of $`N_j/q_j`$ is at most a constant times the first term, since $`q_{j+2}\ge2q_j`$. Keep only those first terms and then a parity of $`k`$ for which the sum still diverges. Their intervals $`[N_j/2,N_j]`$ are pairwise disjoint: a chosen band ending below $`2^{k+1}`$ is followed by one starting at or above $`2^{k+1}`$. Equations (4) and (6) give (2). Lemma 2 proves $`1\Rightarrow2`$, and $`2\Rightarrow3`$ is immediate.

For $`3\Rightarrow1`$, suppose $`\sum_n1/E(n)<\infty`$. By [Burr and Erdős, *Completeness properties of perturbed sequences*, J. Number Theory 13 (1981), Theorem 2.1](https://users.renyi.hu/~p_erdos/1981-02.pdf#page=3), a sufficiently large constant multiple of $`E(n)`$ permits a destructive perturbation, starting for example at $`\max(1,\lceil f(n)\rceil)`$. Here is the short argument. Fix the golden ratio $`\beta`$. Every interval of $`m\ge1`$ consecutive integers contains a $`t`$ with $`\|t\beta\|\le4/m`$: take a convergent denominator $`q\le m`$ with $`q>m/2`$ and compare the first $`q`$ phases to the translated grid of mesh $`1/q`$, with error at most $`1/q`$. Choose $`s_n`$ this way in an interval of $`\lceil H E(n)\rceil`$ consecutive integers starting at the above initial value. Taking $`H`$ large makes $`\sum_n\|s_n\beta\|<1/4`$. All subset sums then have $`\beta`$-phase within $`1/4`$ of zero, impossible for an infinite arithmetic progression by density of irrational rotations. This proves the equivalence.

## 4. Strong completeness

Necessity of the stated prime condition follows by deleting the finitely many exceptions for a prime violating it. Conversely, after an arbitrary finite deletion, reserve a density-zero set of surviving indices containing infinitely many terms coprime to each prime: list the primes with every prime repeated infinitely often, and at stage $`j`$ select a suitable new index larger than both $`j^2`$ and the previous index. By the density-zero deletion results the unreserved terms yield a progression of some step $`q`$.

Modulo $`q`$, the infinitely recurring residue classes of the reserve generate the entire group, since for each prime dividing $`q`$ some such class is not divisible by that prime. A finite portion of the reserve thus represents every residue, using coefficients between $`0`$ and $`q-1`$. Adding these bounded representatives to the progression gives all sufficiently large integers, as required.

**Reproducibility.** No finite computation or numerical threshold check is used.
