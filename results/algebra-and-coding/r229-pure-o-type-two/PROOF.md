# Unimodality of type-two pure $O$-sequences

*A proof-and-literature review is linked in the repository review index.*

## 1. Statement

A monomial order ideal is a finite collection of monomials closed under taking divisors. It is pure of type $r$ if its $r$ maximal monomials have a common degree $e$. Its rank numbers $h_k$, the numbers of monomials of degree $k$, form a pure $O$-sequence.

**Theorem 1.** Every pure $O$-sequence of type two is unimodal, in arbitrary codimension and socle degree. In fact, it increases strictly up to its interval of maxima and decreases strictly thereafter.

This answers Question 9.2 of Boij, Migliore, Miró-Roig, Nagel and Zanello [1], posed in 2010. The case of three variables and a small-gcd criterion appear in [1, Corollaries 6.8 and 7.6]; Boyle proved the four-variable case [2]. A recent computer-assisted proof [3, supplement, p. 52] addresses the stronger log-concavity property in codimension three. The claim here concerns the numerical shape of the sequence, not differentiability or a Lefschetz property.

We prove the following extension. Call the maximal monomials a *sunflower* if their pairwise greatest common divisors are all the same monomial. Any two monomials satisfy this condition.

**Theorem 2.** For a pure monomial order ideal of any type $r\ge2$ whose maximal monomials form a sunflower, all equalities between consecutive rank numbers occur at the maximum, and the rank numbers are unimodal.

The main step is a comparison of the right-hand first differences for two nested products of chains. It is important to compare differences at the **same degree**, even when the products have different ranks.

## 2. Differences for a single box

For a vector $V$ of nonnegative integers, put $n_V=\sum_i V_i$ and $M_V=\max_i V_i$, taking the empty maximum to be zero. Write

$$
P_V(q)=\prod_i(1+q+\cdots+q^{V_i}),\qquad p_V(k)=[q^k]P_V(q).
$$

Extend $p_V$ by zero outside $[0,n_V]$. Symmetry gives $p_V(k)=p_V(n_V-k)$. Define the truncated right drops

$$
D_V(k)=
\begin{cases}
p_V(k)-p_V(k+1),& 2k\ge n_V,\\
0,&2k<n_V.
\end{cases}
$$

For $V=(R,a)$, put $n=n_R$, $f=D_R$, and $F(i,j)=\sum_{s=i}^j f(s)$, zero for $i>j$. Then for all integers $k$,

$$
D_{(R,a)}(k)=F\big(\max\{k-a,n+a-k\},\,k\big). \tag{1}
$$

Indeed, the full difference equals $p_R(k-a)-p_R(k+1)$. By symmetry the first term can be evaluated at the larger of $k-a$ and $n+a-k$, necessarily at least $n/2$. When $2k\ge n+a$ we can therefore telescope; otherwise the interval in (1) is empty.

**Lemma 3.** The sequence $D_V$ is nonnegative, log-concave, and positive precisely on the integer interval

$$
[B_V,n_V],\qquad B_V=\max\{\lceil n_V/2\rceil,M_V\}.
$$

*Proof.* Induct on the number of coordinates, starting with the unit mass at zero. By (1), positivity is equivalent to the summation interval meeting $[B_R,n]$. This is equivalent to $2k\ge n+a$, $k\ge a$, $k\ge B_R$ and $k\le n+a$, giving the support formula.

By induction $f$ is log-concave with interval support. Thus

$$
 f(x-1)f(y)\le f(x)f(y-1)\quad(x\le y), \tag{2}
$$

by monotonicity of consecutive ratios when the left side is positive, and trivially otherwise.

At any $k$ with $2k\le n+2a$ the sum in (1) uses the interval $[i,j]=[n+a-k,k]$. The preceding and following sums are bounded above by $F(i+1,j-1)$ and $F(i-1,j+1)$, respectively. We have

$$
F(i+1,j-1)F(i-1,j+1)\le F(i,j)^2.
$$

This is immediate for an empty inner interval. Otherwise, multiply $F(i+1,j-1)$ by each of $f(i-1)$ and $f(j+1)$, and sum (2) over the inner interval. The results are at most $f(i)F(i,j)$ and $f(j)F(i,j)$, respectively. Adding $F(i+1,j-1)F(i,j)$ proves the inequality.

At $2k\ge n+2a$ we instead use $[i,j]=[k-a,k]$. The neighboring sums are bounded above by $F(i-1,j-1)$ and $F(i+1,j+1)$. Write $W=F(i,j)$ and $W_+=F(i+1,j+1)$. Summing (2) gives

$$
f(i-1)W_+\le f(i)W,\qquad
f(j+1)W\le f(j)W_+.
$$

Since $F(i-1,j-1)=W+f(i-1)-f(j)$ and $W_+=W-f(i)+f(j+1)$, these inequalities give $F(i-1,j-1)W_+\le W^2$. Both cases bound the neighboring sums by extending the chosen rule for the left endpoint; taking the maximum in (1) can only shrink a neighboring interval. This also handles the transition between the two rules. $\square$

## 3. Nested boxes

**Lemma 4.** Suppose $C\le A$ coordinatewise and $d=n_A-n_C$. Then

$$
D_A(k+d)\ge D_C(k)\quad\text{for all }k, \tag{3}
$$

and

$$
D_C(k)D_A(\ell)\ \ge\ D_C(\ell)D_A(k)\quad\text{for }k<\ell. \tag{4}
$$

*Proof.* First take $C=(R,a)$ and $A=(R,a+1)$, with the notation of (1). The sums for $D_A(k+1)$ and $D_C(k)$ start in the same place and the first extends one place farther, proving (3).

On the positive support of $D_A$ consider $D_C(k)/D_A(k)$. If $2k\le n+2a$, put $i=n+a+1-k$ and $j=k$. By (1) the ratio is

$$
1+\frac{f(i-1)}{F(i,j)}.
$$

As $k$ increases by one within this region, the interval expands to $[i-1,j+1]$. The ratio does not increase because (2) gives

$$
f(i-2)F(i,j)\le f(i-1)F(i-1,j+1).
$$

If $2k\ge n+2a+2$, put $i=k-a-1$ and $j=k$. The ratio now is

$$
1-\frac{f(i)}{F(i,j)}.
$$

Here the interval slides to $[i+1,j+1]$, and (2) gives $f(i)F(i+1,j+1)\le f(i+1)F(i,j)$. Again the ratio does not increase. In the possible intervening case $2k=n+2a+1$, the two sums agree. As the first expression is at least one and the last at most one, the comparison holds across the transition.

For general $C\le A$, enlarge one coordinate by one at a time. Inequality (3) iterates directly. For (4), if $D_C(\ell)D_A(k)=0$ there is nothing to prove. Otherwise, for each intermediate box $V$, Lemma 3 gives

$$
B_V\le B_A\le k<\ell\le n_C\le n_V.
$$

Hence all intermediate drops are positive at both indices. Multiplication of the single-step ratio inequalities gives (4), without dividing by any zero. $\square$

## 4. Unimodality and plateaux

Let $A_1,\ldots,A_r$ be the exponent vectors of the maximal monomials, and let their common pairwise minimum be $C$. Put $c=n_C<e$, $S(k)=\sum_i p_{A_i}(k)$ and $D(k)=\sum_i D_{A_i}(k)$. Counting divisors gives

$$
h_k=S(k)-(r-1)p_C(k). \tag{5}
$$

Indeed, the monomials counted more than once are exactly the divisors of the common gcd, each counted $r$ times. For $r=2$ this is [1, Proposition 7.2].

Put $b=\min_i B_{A_i}$ and $T=e-b$. By symmetry and Lemma 3, $S$ increases strictly for steps $k\to k+1$ with $0\le k<T$, stays constant for $T\le k<b$, and decreases strictly for $b\le k<e$.

For $0\le k<T$, if $p_C$ does not increase then $h_{k+1}>h_k$ immediately. Otherwise its gain equals $D_C(c-k-1)$ by symmetry. Each summand of $S$ has gain $D_{A_i}(e-k-1)$, at least this large by (3). Thus $h$ again increases strictly.

For $b\le k\le e$, the sign of $h_k-h_{k+1}$ equals the sign of

$$
1-(r-1)\frac{D_C(k)}{D(k)}.
$$

The denominator is positive, and summing (4) over $A_i$ shows this expression is nondecreasing. Thus on this last range there is strict increase, possibly a plateau, then strict decrease, allowing empty phases.

If $T=b$ we are done. Otherwise $b>e/2$. Suppose first that some $A_i$ has largest coordinate smaller than $b$. By the definition of $b$, this forces $b=\lceil e/2\rceil$ and $e=2T+1$. Then $M_C\le T$ and $c\le e-1=2T$, so $B_C\le T$. At the single central step $k=T$ the sequence $h$ increases strictly if $c\ge T$; otherwise $C$ has vanished and the step is flat, followed by strict decrease. This settles that case.

We may now assume that every $A_i$ has a unique largest coordinate of size at least $b$. There are two possibilities.

* If two of the largest coordinates occur in different positions, each of these two vectors has total at most $T$ away from its largest coordinate. Their common minimum therefore has $M_C\le T$ and $c\le2T$: on the first vector's largest position the minimum is bounded by the second vector's remaining total, and off that position it is bounded by the first vector's remaining total. Thus $B_C\le T$. On $T\le k<b$, the sequence $h$ increases strictly as long as $k\le c$, and then stays constant. If any constant step occurs here, $C$ contributes nothing at any subsequent step and $h$ decreases strictly from degree $b$.

* If all largest coordinates occur in the same position, the minimum exponent there is $b$. At most one vector can have exponent greater than $b$ there, by the pairwise minimum condition. Write $C=(R,b)$ after permuting coordinates. Since $c-b\le T$, the coefficients of $P_C$ are constant on $[T,b]$, so $h$ is constant there. For each of the at least $r-1$ vectors of the form $A_i=(R_i,b)$ and every $k\ge b$ we have

$$
D_{A_i}(k)=p_{R_i}(k-b)\ge p_R(k-b)=D_C(k),
$$

because $R_i\ge R$ and $n_{R_i}=T<b$. Thus $h$ cannot increase after this plateau.

In both cases the three ranges join to give the asserted shape. This proves Theorems 1 and 2. $\square$

The [sharpness companion](SHARP-THRESHOLD.md) gives an explicit nonunimodal sequence of type three. Thus the universal threshold is exactly two; this does not assert a threshold in each fixed codimension.

## References

1. M. Boij, J. C. Migliore, R. M. Miró-Roig, U. Nagel and F. Zanello, [*On the shape of a pure O-sequence*](https://doi.org/10.1090/S0065-9266-2011-00647-7), Memoirs of the American Mathematical Society **218** (2012), no. 1024. [Question 9.2 in the first version, March 2010](https://arxiv.org/pdf/1003.3825v1#page=72); [revised version](https://arxiv.org/abs/1003.3825).
2. B. Boyle, [*The unimodality of pure O-sequences of type two in four variables*](https://doi.org/10.1216/RMJ-2015-45-6-1781), Rocky Mountain Journal of Mathematics **45** (2015), 1781–1799.
3. G. Tsoukalas et al., [*Advancing Mathematics Research with AI-Driven Formal Proof Search*](https://arxiv.org/abs/2605.22763), preprint (2026), supplementary material, p. 52.


## Independent checks

The proof has had a separate mathematical read-through, including the odd middle-degree case. Run `node check_type_two.mjs` for a reproducible finite stress test: 217,056 coordinate increments and 1,062,853 unordered pairs of different equal-degree boxes. This computation is not part of the proof.

A targeted search found known low-codimension cases, including the 2026 codimension-three log-concavity result above, but no proof of unimodality in arbitrary codimension in the papers and research collections checked. This is not a guarantee of priority.

## Formalization status

✅ The complete ranked result is formalized as `KiwiLean.R229.r229_ranked_closure`. The positive theorem `ranked_type_two_unimodal` in [Closure.lean](../../../formalization/KiwiLean/R229/Closure.lean) covers arbitrary codimension and socle degree with an explicit maximal plateau and strict outer ranges. [Sharp.lean](../../../formalization/KiwiLean/R229/Sharp.lean) proves an explicit nonunimodal type-three witness in 25 variables of common degree 1240, with `h803 < h802` and `h803 < h804`. The strict nineteen-module cold replay passes with 137 allowed-axiom reports, 600 random statement checks, and exact sharpness-drop checks; see the [R229 scope](../../../formalization/R229-SCOPE.md).
