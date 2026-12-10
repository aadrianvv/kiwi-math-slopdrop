# Deletion monotonicity of the top coefficient, and a mixed-flag theorem

This proves the top monotonicity and signed terminal formulas needed for the structured deletion–contraction arguments.

## 1. Top coefficient is monotone under a spanning connected restriction

**Theorem.** If $`T`$ is connected and $`N=T|E`$ is a connected restriction of the same rank $`r`$, then $`\omega(T)\geq\omega(N)`$, where $`\omega=[t^r]g`$.

It suffices first to prove this when $`T=N+e`$: every intermediate spanning restriction containing $`N`$ is connected, as each nonloop added element belongs to a circuit with old elements. The rank-one singleton case has $`\omega(N)=0`$, so use known nonnegativity in that case. In the rest, assume $`\omega(N)>0`$.

Write $`D(L,L)`$ for the diagonal Dilworth truncation and $`\Delta_w(L,L)`$ for the external activity complex of a pair of identical matroids. We use [Berget–Fink, Lemma 4.10, Definition 4.18 and Theorem E](https://arxiv.org/html/2412.11759v2). By their theorem and its zero case, $`D(N,N)`$ has the expected rank $`2r-1`$. Restriction commutes with $`D`$, so $`D(T,T)`$ has the same rank: it is at least $`2r-1`$ and this is the general upper bound. In particular every old $`D`$-basis remains a $`D`$-basis.

Fix generic old weights and take the new difference $`w_{y,e}-w_{x,e}`$ sufficiently large and positive, preserving genericity. For an old basis of $`D`$, fundamental circuits on old elements have not changed. Its fundamental circuit on $`e`$ admits an independent bipartition with $`e`$ on either side, because the two input matroids are identical. In the weight-maximizing monomial $`y_{I_1}x_{I_2}`$ it therefore has $`e\in I_1`$. The external-activity facet then uses $`x_e`$, not $`y_e`$, in addition to precisely the old facet. This works simultaneously for the finitely many old bases, so

```math
\Delta_w(N,N)*\{x_e\}\subseteq\Delta_w(T,T).
```

For each $`r`$-element subset $`S\subseteq E`$, put $`F_S=x_{E\setminus S}y_S`$. If it is a face of the old complex, the inclusion sends

```math
\mathrm{link}_{\Delta_w(N,N)} F_S
\ \hookrightarrow\
\mathrm{link}_{\Delta_w(T,T)}(F_Sx_e).
```

Both links have dimension $`2r-2`$: every facet has its ground-set size plus $`2r-1`$ vertices, and the tested face has one vertex per ground element. Inclusion injects reduced homology in that dimension, since there are no chains in the next dimension. If the tested face is absent its old contribution is zero. Berget–Fink’s expression for $`\omega`$ sums exactly these homology dimensions over all $`S`$, together with additional nonnegative terms on the larger ground set. This proves the theorem.

**Connectedness of the restriction matters.** Take $`N`$ to be the direct sum of three copies of the cycle matroid of $`K_4`$, and freely extend by $`e`$, obtaining connected $`T`$. The common rank is nine and $`\omega(N)=1`$ by multiplicativity and the known $`K_4`$ calculation. But $`D(N,N)`$ has rank at most $`3(2\cdot3-1)=15`$, by direct-sum compatibility. Adding one element gives $`D(T,T)`$ rank at most $`16<17`$, so $`\omega(T)=0`$. Thus the theorem cannot just be extended to arbitrary deletions.

## 2. A signed terminal formula for the deletion–contraction difference

Let $`P`$ be connected with connected deletion $`N=P\setminus e`$ of rank $`r`$ and connected contraction $`K=P/e`$ of rank $`r-1`$, on old ground $`E`$. Assume $`e`$ is neither loop nor coloop. Put $`\delta(F)=r_N(F)-r_K(F)`$. The [mixed formula proved in the quadratic argument](../proofs/quadratic.md) gives, for $`2\le i\le r`$,

```math
\Delta_i(P,e):=g_i(P)-g_i(N)-g_i(K)
= \deg\bigl(c_{r-i}(\mathcal S_N^*)\cap
(e_{i-2}(y'_N)\cap\mathrm{Berg}(K))\bigr).
```

Here $`y'_N`$ omits $`\alpha=-\min \xi`$ from the quotient roots. The mixed calculation uses the greedy threshold $`m`$ for the new element: $`(-m)\cap\mathrm{Berg}(N)=\mathrm{Berg}(K)`$ and the quotient roots of $`K`$ add $`-m`$ to those of $`N`$. This is also the greedy quotient-root identity established in the linked proof.

Evaluate the inner cycle on a flag of $`r-i`$ proper $`K`$-flats. Each is also an $`N`$-flat. The star factorization from [Fink–Shaw–Speyer, Lemma 4.1](https://arxiv.org/abs/2411.19521v2) applies with both $`N`$- and $`K`$-intervals. Precisely one interval has a rank jump $`\delta`$ from 0 to 1. In each nonterminal interval, the degree is that of an ordinary quotient Chern class of the $`N`$-interval against the Bergman fan of the $`K`$-interval; the subscript is the $`K`$-interval rank minus one. The degree is nonnegative by effectiveness. The terminal interval is the only one with a root omitted, because $`\alpha`$ restricts to its minimum-coordinate function.

Write $`F`$ for the last proper flat, or $`\varnothing`$ for the empty flag, $`L=N/F`$, and $`U=P/F`$. Contraction preserves coloop-freeness: if an element outside $`F`$ becomes a coloop, the rank difference between the full ground and its removal was already one before contraction. Consequently all these positive-rank terminal matroids, including $`K/F`$, are coloop-free, and their omitted root really is $`\alpha`$. For any such matroid define $`s(Q)=(-1)^{c(Q)-1}\omega(Q)`$. The exact terminal weight is

```math
\begin{cases}
s(L), & \delta(F)=1,\\
s(U)-s(L), & \delta(F)=0.
\end{cases}
```

Indeed in the first case the interval matroids coincide and this is [Fink–Shaw–Speyer, Corollary 3.9](https://arxiv.org/abs/2411.19521v2). In the second, $`U`$ is a rank-preserving nonloop extension of $`L`$ and $`K/F=U/e`$ has rank one less. On $`\mathrm{Berg}(U)`$ we may choose a hidden maximizing basis containing $`e`$, and projection forgetting $`e`$ pushes $`\mathrm{Berg}(U)`$ onto $`\mathrm{Berg}(L)`$ with multiplicity one. If $`q=\mathrm{rank}L`$, the difference of the two signed top formulas is

```math
\deg\bigl((e_{q-1}(y'_{U/e})-e_{q-1}(y'_L))\cap\mathrm{Berg}(L)\bigr)
=\deg\bigl(e_{q-2}(y'_L)\cap\mathrm{Berg}(U/e)\bigr).
```

The right-hand side is the required terminal degree. No connectedness assumption is used in this signed terminal identity.

Thus **if $`N/F`$ is connected for every proper $`K`$-flat $`F`$, then $`g(P)\ge g(N)+g(K)`$ coefficientwise**. In the equal-rank terminal case use $`\omega(L)\ge0`$. In the rank-jump case $`U`$ and $`L`$ are connected and the preceding theorem gives $`\omega(U)-\omega(L)\ge0`$. The inner cycle is therefore effective, and its intersection with the effective Chern cycle gives nonnegative degree. The linear coefficient obeys ordinary beta deletion–contraction. The result is not merely the older condition on $`P`$: the sufficient terminal test is now on $`N`$ and on the pair of minors. For example, even if $`N/F`$ has exactly two components, its rank-jump terminal weight is favorable when $`P/F`$ connects them, since it is then the *sum* of two nonnegative top coefficients.
