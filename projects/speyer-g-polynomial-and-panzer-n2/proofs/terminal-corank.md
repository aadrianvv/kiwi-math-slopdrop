# A signed formula with all local signs in one terminal block

There are two versions of the formula. In the **ordinary** version let $`M`$ be connected on at least two elements, put $`N=K=M`$, and set $`D=r(M)-1`$. In the **marked** version let $`M`$, $`N=M\setminus e`$ and $`K=M/e`$ be connected, with $`N,K`$ both on at least two elements, and set $`D=r(M)-2`$. Write $`q'_N`$ for the quotient-root list with its first hyperplane root removed, $`\beta(A)`$ for the beta invariant, and $`c(A)=|E(A)|-r(A)`$ in this note.

By the [mixed difference identity](quadratic.md) in the marked version, and [the corrected Fink–Shaw–Speyer formula](https://arxiv.org/html/2411.19521v2#S3.SS4) in the ordinary version, the polynomial to evaluate is

```math
H(t)=\sum_{b\ge0} t^b\deg\bigl(c_{D-b}(\mathcal S_N^*)e_b(q'_N)\ast\mathrm{Berg}(K)\bigr).
```

It equals $`g_M(t)/t`$ in the ordinary version and $`(g_M(t)-g_N(t)-g_K(t))/t^2`$ in the marked version. The latter numerator has no linear term by ordinary beta deletion–contraction.

**Theorem.** For a generic displacement, evaluate the stable intersection with the fine Bergman fan of $`K`$ on cones of codimension $`D`$ in the permutahedral fan of the old ground set. In each contributing cone let $`A_1,\dots,A_m`$ be the consecutive-block matroids of $`N`$ in descending coordinate order, and $`T=A_m`$ be the last one. Let $`I`$ be the indices of nonsingleton blocks before $`T`$. The local polynomial, multiplied by the intersection lattice multiplicity, is

```math
(-t)^{c(T)-1}\prod_{i\in I}\left(\beta(A_i)t^{c(A_i)-1}(1+t)\right). \qquad (1)
```

A disconnected nonsingleton block before $`T`$ makes the contribution zero; the same convention applies when the displayed expression would otherwise have a negative exponent because the block is free. Singleton blocks before $`T`$ contribute $`1`$. The sum of (1) with these multiplicities is $`H(t)`$. This is a signed formula, not a proof of coefficientwise positivity.

## Proof

The permutahedral orbit closure for the cone is a product of the permutahedral varieties of its consecutive blocks, and the tautological roots split by their block matroids by [Fink–Shaw–Speyer, Lemma 3.3](https://arxiv.org/html/2411.19521v2#S3.SS2). The removed root $`\alpha=-\min z`$ restricts only to the hyperplane root of the last block, whose coordinates are lowest throughout the star calculation. Taking the top multidegree in that product computes the Minkowski weight on the cone. The stable-intersection displacement rule then multiplies the weight by the lattice index and sums over the transverse intersections.

For any nonterminal block $`A`$ of size $`s>1`$, rank $`a`$, and corank $`c=s-a`$, its ordinary local degree polynomial is

```math
\sum_b t^b \deg\bigl(c_{s-1-b}(\mathcal S_A^*)c_b(\mathcal Q_A)\bigr).
```

The only allowed $`b`$ are $`c-1`$ and $`c`$, by the two bundle ranks. If $`A`$ is loopless and coloopless, the $`b=c`$ term replaces top quotient by $`\mathrm{Berg}(A)`$; the remaining degree is $`\beta(A)`$, by [Fink–Shaw–Speyer, Theorem 3.6 and Corollary 3.10](https://arxiv.org/html/2411.19521v2#S3.SS4). For $`b=c-1`$ apply Cremona and duality to obtain the same calculation for $`A^*`$, with $`\beta(A^*)=\beta(A)`$. If $`A`$ has a loop or coloop, its loop or coloop coordinate contributes a trivial line to the corresponding nonequivariant tautological bundle; the other roots are pulled back from the fan forgetting that coordinate, whose dimension is $`s-2`$. Thus every degree in dimension $`s-1`$ vanishes. This also covers the all-loop and free cases. In a singleton the product in dimension zero has only its constant term. This gives the factors before $`T`$.

The terminal matroid $`T`$ is coloopless, as contraction of a coloopless matroid preserves colooplessness. Since $`T`$ is nonempty, $`c=c(T)\ge1`$. Its quotient list has only $`c-1`$ remaining roots. Comparing that upper bound on $`b`$ with the rank bound on $`c_{s-1-b}(\mathcal S_T^*)`$ shows that the only degree to compute is at $`b=c-1`$. Cremona replaces the top subbundle class with the Bergman weight of the loopless $`T^*`$. It replaces the retained quotient roots by the greedy basis roots of $`T^*`$ except its **first**, maximum-coordinate root. With $`x_1,\ldots,x_c`$ denoting greedy basis roots in descending order, we need

```math
\deg\bigl(x_2(T^*)\cdots x_c(T^*)\ast\mathrm{Berg}(T^*)\bigr).
```

For any loopless matroid $`B`$ of rank at least two, capping its Bergman weight with $`\alpha`$ truncates one rank. This follows, for example, from the greedy-root identity for the contraction of the free extension $`B^+`$: the contraction is the truncation, and its quotient list adds one root equal to $`-\min z=\alpha`$ along $`\mathrm{Berg}(B)`$, since the pivot is its last basis root. The top quotient identity then gives the asserted cap. After $`j`$ truncations the old matroid $`B`$ has at most $`r(B)-j-1`$ greedy roots above the minimum: the subset strictly above the minimum is either empty or a proper flat of the truncation, with the same rank as in $`B`$ there. Thus the last $`j+1`$ roots of $`B`$ equal $`-\alpha`$ on the support of the $`j`$-fold truncation. Apply this successively to $`x_c,x_{c-1},\dots,x_2`$. The resulting rank-one Bergman weight has degree $`1`$, with total sign $`(-1)^{c-1}`$. If $`c=1`$ it already has degree $`1`$ with no cap. This proves the terminal factor and hence (1).

Equivalently, on reversing $`H`$ about degree $`|E(N)|-r(N)-1`$, a packet (1) becomes

```math
(-1)^{c(T)-1}\left(\prod_{i\in I}\beta(A_i)\right)t^\ell(1+t)^{|I|},
```

where $`\ell`$ counts the singleton loop blocks before $`T`$. The exponent follows by adding the block coranks: the omitted singleton loop blocks contribute one each to the total corank, and singleton coloops contribute zero.
