> **ID:** `Wave 53.8` · **Category:** Result on Externally Posed Problem
> **Field:** Posets, set systems and topology · **Source Year:** 2026
> **Target / Source:** [arXiv:2604.00245](https://arxiv.org/abs/2604.00245)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# 53.08 | Which graded sets admit a symmetric interval enumerator?

**Original source.** [*Deficit and (q,t)-symmetry in triangular
partitions*, arXiv:2604.00245, Problem 2](https://arxiv.org/html/2604.00245v1#S5.SS2)
asks for a partial order on triangular Dyck paths with a fixed sim-sym
tableau so that the specified two-variable interval polynomial is symmetric
and Schur positive. The paper then separately asks for a stronger
three-variable Schur-positive lift. We solve the explicit **two-variable
statement** in a classification valid for arbitrary finite sets and
show exactly when our constructed polynomial has the stronger lift.
We do not claim the general three-variable problem or the $`\nu`$-Tamari
Conjecture 3.

**Theorem.** Let $`X\ne\varnothing`$ be finite and give it a statistic
$`\sigma:X\to\mathbb Z_{\ge0}`$. Let $`m_j=|\sigma^{-1}(j)|`$.
There exists a partial order on $`X`$ for which

```math
B(q,t)=\sum_{x\preceq y} q^{d(x,y)}t^{\sigma(y)}
```

is symmetric if and only if the statistic assumes every value from
zero to its maximum $`M`$. Here $`d(x,y)`$ is the maximum length,
counting edges, of a chain in the interval. Whenever such an order
exists one can choose one upward-rooted tree and possibly isolated roots to obtain the
explicit Schur-positive polynomial

```math
B(q,t)=\sum_{j=0}^{M}m_j\,s_{(j)}(q,t).
```

For $`X=\varnothing`$, the zero polynomial needs no condition.

**Necessity.** The coefficient of $`q^0t^j`$ is $`m_j`$, because the
intervals at distance zero are precisely the diagonal intervals.
If $`B`$ is symmetric this also counts the intervals of distance $`j`$
ending at a $`\sigma=0`$ vertex. Choose an interval of distance $`M`$
ending at such a vertex $`y`$, and take a longest chain in the interval.
For each $`0\le j\le M`$, its segment formed by the last $`j`$ edges
also has maximum possible length between its own endpoints: a longer
segment could be substituted into the original chain and contradict
its maximal length. Thus $`q^jt^0`$ occurs for every $`j`$, forcing
$`m_j>0`$.

**Sufficiency.** Choose a distinguished vertex $`u_j`$ with
$`\sigma(u_j)=j`$ for every $`j`$. Choose $`u_0`$ as root. Give every
vertex of grade $`j>0`$ parent $`u_{j-1}`$, declaring the parent higher
in the order. The other vertices of grade 0, if any, are isolated.
From a starting vertex of grade $`j`$, there is exactly one ancestor
of each grade $`b\in[0,j]`$, at distance $`j-b`$. (The starting vertex
itself is the ancestor at grade $`j`$.) All its intervals thus
contribute

```math
\sum_{b=0}^j q^{j-b}t^b=s_{(j)}(q,t).
```

Summing by starting grade proves the formula. This uses only the statistic,
not geometric relations among the paths.

**Application to the exact published clause.** For a sim-sym tableau,
the distribution of its sim values is the distribution of areas,
by specialization and the $`(q,t)`$-symmetry used in the paper.
A saturated corner-deletion chain from $`\lambda`$ to the empty
partition shows that every area from 0 to $`|\lambda|`$ occurs.
Choose the representatives in lexicographic order of subpartitions
within each grade to make the construction fully specified. This
solves Problem 2 as first displayed in the paper; it does not model
the actual Tamari order.

**Limit for the separate trivariate requirement.** For the polynomial
just constructed, a Schur-positive lift $`A(q,t,r)`$ with
$`A(q,t,1)=B(q,t)`$ exists if and only if $`m_0\ge m_1\ge\cdots\ge m_M`$.
Indeed the one-variable branching rule for
$`s_\lambda(q,t,r)`$ expands $`s_\lambda(q,t,1)`$ in two-variable
Schur functions for interlacing shapes, with positive coefficients.
A shape of length 2 or 3 contributes its two-row truncation with
positive coefficient and so cannot be used: $`B`$ has only
single-row Schur terms. Shapes of length at least four vanish in
three variables. The only possible terms are therefore rows, and

```math
s_{(j)}(q,t,1)=\sum_{i=0}^j s_{(i)}(q,t).
```

The only possible row coefficients are $`m_i-m_{i+1}`$ (set
$`m_{M+1}=0`$), proving both directions. For example, whenever
$`\lambda`$ has more than one removable corner, $`m_0=1<m_1`$
for a sim-sym tableau. Thus this same tree construction cannot be
promoted to the stronger form even on ordinary small examples.
This obstruction concerns our polynomial, not all partial orders.
