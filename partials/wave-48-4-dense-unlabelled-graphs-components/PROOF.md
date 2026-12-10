> **ID:** `Wave 48.4` · **Category:** Partial Theorem
> **Field:** Permutations, words and enumeration · **Source Year:** 2023
> **Target / Source:** [MathOverflow 452500](https://mathoverflow.net/q/452500)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-dense-components.py`](checks/check-dense-components.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Dense unlabelled graphs with a prescribed number of components

**Substantial asymptotic answer to [tony's MathOverflow question 452500 (2023)](https://mathoverflow.net/questions/452500/compute-estimate-the-number-of-non-isomorphic-graphs-with-n-nodes-a-edges), with the standard exact formula also given.** Let $`U(n,m,b)`$ count unlabelled simple graphs with $`n`$ vertices, $`m`$ edges and $`b`$ components. Write $`N=n-b+1`$, $`M=\binom N2`$, $`p=m/M`$, $`d=-\log(1-p)`$, and $`T_0=\binom M m/N!`$. Fix $`0<\eta<1/2`$, and assume $`N\to\infty`$ with $`\eta\le p\le1-\eta`$. Uniformly for all $`b\ge1`$,

```math
U(n,m,b)= T_0(1+O_\eta(e^{-c_\eta N})).
```

Write $`c(t,u)`$ for the connected unlabelled count at $`t`$ vertices and $`u`$ edges. For $`b\ge2`$,

```math
U(n,m,b)=c(N,m)+c(N-1,m-1)+T_0\exp(-2dN+O_\eta(\log N)),
```

where the last term denotes a nonnegative error *bounded above* by the displayed scale. Thus conditional on not consisting of a connected $`N`$-vertex graph and isolated vertices, almost every graph consists of a connected $`(N-1)`$-vertex graph, a separate $`K_2`$, and isolates. The same proof gives arbitrarily many exponential corrections. Sparse analogues are not claimed.

## Exact coefficients (classical)

For a partition $`\lambda\vdash t`$, take a permutation of cycle type $`\lambda`$ and its orbits $`\mathcal O_\lambda`$ on unordered vertex pairs. Put

```math
A(z,y)=1+\sum_{t\ge1}z^t
\sum_{\lambda\vdash t}\frac{1}{\prod_i i^{m_i(\lambda)}m_i(\lambda)!}
\prod_{O\in\mathcal O_\lambda}(1+y^{|O|}).
```

Weighted Burnside gives the all-graph series. Formal multiset inversion gives $`C(z,y)=\sum_{j\ge1}(\mu(j)/j)\log A(z^j,y^j)`$, the connected series, and

```math
U(n,m,b)=[z^ny^mv^b]\prod_{t\ge1,u\ge0}(1-vz^ty^u)^{-[z^ty^u]C(z,y)}.
```

This is classical Burnside plus the multiset transform, not claimed as a new enumeration technique.

## The connected building block

For $`t\to\infty`$ and $`q=u/\binom t2\in[\eta/2,1-\eta/2]`$, both the all-graph count and $`c(t,u)`$ equal $`\binom{\binom t2}{u}/t!\,(1+O_\eta(e^{-c t}))`$. In the independent-edge model with parameter $`q`$, any moved orbit of length $`s\ge2`$ has all indicators equal with probability $`q^s+(1-q)^s\le(q^2+(1-q)^2)^{s/2}`$. A permutation moving $`j\ge2`$ vertices moves at least $`j(t-2)/2`$ pairs, since at most $`\binom{t-j}{2}+j/2`$ are fixed. The sum of nonidentity Burnside probabilities is at most $`\sum_{j\ge2}t^j e^{-cjt}=O(e^{-c't})`$. Conditioning on exactly $`u`$ edges, an event of probability $`\Omega_\eta(1/t)`$ by Stirling, preserves exponential decay. Connectivity in the labelled model has the same error: sum $`\binom tj(1-q)^{j(t-j)}`$ over $`1\le j\le t/2`$ and again condition. For connected unlabelled graphs the nonidentity contribution is bounded by the all-graph one, while the identity contribution is the labelled connected count. See [Wright's fixed-edge theorem](https://projecteuclid.org/journals/acta-mathematica/volume-126/issue-none/Graphs-on-unlabelled-nodes-with-a-given-number-of-edges/10.1007/BF02392023.pdf) for a wider density range without the component constraint.

## Dominance by the largest component

For a graph with $`b`$ components, $`\sum_i(s_i-1)=N-1`$, with $`s_i`$ the component sizes. Let $`k=N-\max_i s_i`$. If $`k\ge H\log N`$, total internal edge capacity is at most $`\sum_i\binom{s_i}{2}\le(N-k)(N-1)/2`$. There are at most $`2^N`$ profiles: partition the total excess $`N-1`$ into the positive $`s_i-1`$, then fill with the prescribed isolates. For each profile count placements of $`m`$ edges on fixed labelled blocks of the listed sizes, an upper bound needing no factor in $`b`$ because every isomorphism type has such a block realization. Dividing by $`\binom M m`$, the ratio is at most $`(1-p)^{k(N-1)/2}`$, by requiring all unavailable edges to be absent in the fixed-size model. Multiplying by $`2^N N!`$, for large enough fixed $`H=H_\eta`$ this is negligible on every fixed $`e^{-CN}`$ scale relative to $`T_0`$.

For $`0\le k<H\log N`$, the largest component is unique. The excess outside it is exactly $`k`$. After removing isolates, the other components use at most $`2k`$ vertices, at most $`2k^2`$ edges, and have at most $`\exp(O(k^2))`$ isomorphism types for $`k\ge1`$. Given one such residual type $`R`$ with $`e`$ edges and at most $`b-1`$ components, the contribution is $`c(N-k,m-e)`$; the remaining isolates are forced. The giant has density in $`[\eta/2,1-\eta/2]`$. Put $`F=M-\binom{N-k}{2}=kN-O(k^2+k)`$. With falling-factorial notation,

```math
\frac{\binom{M-F}{m-e}}{\binom{M}{m}}
=\frac{(m)_e(M-m)_{F-e}}{(M)_F}.
```

This is the probability that a prescribed set of $`F`$ edge slots outside the giant has a prescribed $`e`$-edge pattern. Uniform log estimation of the falling products gives $`e\log p+(F-e)\log(1-p)+O_\eta(F^2/M)=-dkN+O_\eta(k^2+k)`$. The factorial ratio and residual multiplicity bound the total at deficit $`k\ge1`$, relative to $`T_0`$, by $`\exp(-dkN+O_\eta(k^2+k\log N))`$. For each specified residual pattern of fixed $`k`$, the exact connected count divided by $`T_0`$ is likewise $`\exp(-dkN+O_{\eta,k}(\log N))`$.

This proves the leading term. For fixed $`J\ge1`$, sum the exact $`c(N-k,m-e(R))`$ over $`0\le k<J`$ and all unlabelled residual graphs $`R`$ without isolates, with excess $`k`$ and at most $`b-1`$ components (the empty graph at $`k=0`$). The error is at most $`T_0\exp(-JdN+O_{\eta,J}(\log N))`$: use the fixed-$`J`$ bound at $`k=J`$, the $`O(\log^2N)`$ error bound only for $`k\ge J+1`$ so another $`\Omega(N)`$ absorbs it, and the far-range estimate above. The only possible $`k=1`$ type is $`K_2`$. At $`k=2`$ the types are $`P_3`$, $`K_3`$, and (when $`b\ge3`$) $`K_2\sqcup K_2`$. With fixed effective size $`N`$, allowing arbitrarily many isolates does not change any stated estimate.

**Novelty boundary.** [Stanley's reply](https://mathoverflow.net/questions/452500/compute-estimate-the-number-of-non-isomorphic-graphs-with-n-nodes-a-edges/452579) supplies the labelled identity, suggests Burnside, and conjectures a labelled-divided-by-$`n!`$ comparison under unspecified restrictions. Wright's all-graph and earlier connected work does not by itself state the fixed-component hierarchy above. No matching conditioned expansion found by targeted literature, archived target, or public exact-ID PR searches. The all-parameter formal formula is classical; the dense fixed-component expansion is the candidate contribution. Categorize as partial on the broad original target, not a second all-regime solution.
