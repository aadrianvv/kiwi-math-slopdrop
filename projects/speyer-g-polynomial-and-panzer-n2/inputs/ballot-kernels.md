# Ballot kernels and compulsory-marker convolution

We use [Fink–Shaw–Speyer, Theorem 3.8](https://arxiv.org/html/2411.19521v2#S3.SS4) and permutahedral fixed-point localization. All greedy scans below are from first to last.

Let $`M`$ be loopless and coloopless on a nonempty ground set of size $`n`$, with rank $`r`$, corank $`c=n-r`$, and $`b`$ components. Fix an order on its labels. For each permutation $`\sigma`$, form its greedy basis $`B`$, choose $`i`$ zeros $`Z\subseteq B`$ and $`i-1`$ doubles $`D\subseteq E\setminus B`$, and prohibit the final element of $`\sigma`$ from belonging to $`D`$. Put

```math
W_j=|D\cap \{\sigma_1,\ldots,\sigma_j\}|-|Z\cap \{\sigma_1,\ldots,\sigma_j\}|.
```

A decoration is admissible if at each $`j<n`$ the adjacent labels descend when $`W_j\ge0`$ and ascend when $`W_j<0`$. Then $`g_i(M)`$ is the sum of $`(-1)^{b-1+c+i-1+\mathrm{asc}(\sigma)}`$ over all admissible decorations, where $`\mathrm{asc}`$ counts the ascents.

**Proof.** In the localization numerator at $`\sigma`$, use the basis-root selection of size $`r-i`$, the filtered quotient-root selection of size $`i-1`$, and the top quotient roots. The exponents of the resulting term are zero on $`Z`$, two on $`D`$, and one elsewhere. The quotient-root sign is $`(-1)^{c+i-1}`$, to which the formula adds the component sign $`(-1)^{b-1}`$. The root removed from the quotient list is the one corresponding to the final element, because the matroid has no coloops. The denominator is $`\prod_{j<n}(z_{\sigma_j}-z_{\sigma_{j+1}})`$ in this convention, and degree balance means the sum of the localization fractions is a constant.

Expand each denominator in the iterated Laurent field so the larger label of the edge contributes the inverse leading monomial, and the geometric ratio is the variable of the smaller label divided by the variable of the larger one. There is one extra minus sign for each ascent. Each edge transfers a nonnegative integer exponent from its larger label to its smaller one after removing one unit of exponent at its larger label. The required net flow at a vertex is its initial exponent minus the number of oriented edges leaving that vertex. On this path the flow is uniquely determined by the cut at each prefix: the single boundary edge carries $`W_j`$ if oriented out and $`-1-W_j`$ if oriented in. Hence a constant term exists precisely under the stated adjacency rule; it has coefficient one before the denominator signs. Extract the constant term of the (finite) sum of fractions to obtain the formula.

## Compulsory marker and a product of two kernels

Let $`p`$ be the smallest label. It cannot be last: the last element is rejected by the greedy basis because it is not a coloop, so the no-last-double restriction gives $`W_{n-1}=-1`$; the descent into $`p`$ would require $`W_{n-1}\ge0`$. If it is internal, its incoming edge is a descent and its outgoing edge an ascent. The walk must cross from nonnegative to negative in one step at $`p`$, so $`p`$ is a zero and its preceding walk height is zero. The same holds if it is first, by the initial height.

Define kernels on any ordered matroid by summing $`(-1)^{\mathrm{asc}}`$ over decorated permutations, now with equally many zeros and doubles. For $`L_j`$, choose $`j`$ each and start the walk at zero, with the last double allowed. For $`R_j`$, choose $`j`$ each and start the walk at $`-1`$, prohibiting the last double. Both use the same test on each internal adjacent pair. The empty left interval has $`L_0=1`$ and all higher $`L_j=0`$. Cutting at $`p`$ gives the exact formula

```math
g_i(M)=(-1)^{b+c+i-1}
\sum_{\substack{X\subseteq E\setminus p\\p\notin\mathrm{cl}_M(X)}}\
\sum_{j=0}^{i-1} L_j(M|X)R_{i-1-j}(M/(X+p)). \qquad (1)
```

Indeed, $`p`$ is selected by the greedy scan precisely under the indicated closure test. The left scan is on the restriction to $`X`$ and the right scan on the contraction of $`X+p`$. The right interval is nonempty since $`p`$ is not a coloop. The left adjacency to $`p`$, if present, is a descent; the right adjacency is an ascent and supplies the extra minus sign. Any pair of eligible decorations assembles uniquely into a decoration of $`M`$. These identities are signed.
