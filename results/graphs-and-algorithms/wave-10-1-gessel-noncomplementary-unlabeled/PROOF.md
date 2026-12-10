> **ID:** `Wave 10.1` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2022
> **Target / Source:** [Gessel, ECA 2022 S3I8, question 3](https://ecajournal.haifa.ac.il/Volume2022/ECA2022_S3I8.pdf#page=3)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_gessel_noncomplementary.py`](checks/replay_gessel_noncomplementary.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# An exact enumeration of unlabeled noncomplementary-neighborhood graphs

First candidate for Wave 10. [Gessel 2021/2022, interview question
(3)](https://ecajournal.haifa.ac.il/Volume2022/ECA2022_S3I8.pdf#page=3)
asks for an unlabeled count when no two open neighborhoods
are complementary relative to the entire vertex set.
The labeled inclusion–exclusion formula is already known.
Here is a recursion for every unlabeled count, using signed
permutation types and set partitions, without enumeration of
all labeled graphs or graph isomorphism tests. Internal draft,
priority not independently certified.

Encode adjacency by a symmetric matrix $`S`$ of signs
$`S_{ij}=(-1)^{[ij\in E]}`$ with diagonal $`+1`$.
Equal or opposite sign rows correspond to equal or complementary
neighborhoods. Allow a signed permutation $`(\sigma,d)`$ to fix a
matrix if

```math
S_{\sigma i,\sigma j}=d_i d_j S_{ij},\qquad d_i\in\{+1,-1\}.
```

Let $`F(\sigma,d)`$ count all fixed matrices and $`R(\sigma,d)`$
count fixed matrices whose rows are distinct even up to sign.

Compute $`F`$ without generating matrices: follow every orbit of
$`\sigma`$ on unordered pairs of different vertices and multiply
the signs $`d_i d_j`$ along the orbit. If any product is negative
then $`F=0`$; otherwise each orbit gives two independent choices,
so $`F=2^{\#\text{orbits}}`$. Diagonal entries cause no constraint.

## Signed-partition recursion

Rows of $`S`$ partition the vertices by equality up to sign.
Choose the least representative of each block $`B`$, and store
a sign $`u_i`$ with $`u_i=+1`$ at that representative, such that
row $`i`$ is $`u_i`$ times the representative's row. The original
matrix is uniquely

```math
S_{ij}=u_i u_j Q_{B(i),B(j)}
```

for a smaller diagonal-$`+1`$ symmetric sign matrix $`Q`$.
Its rows must be distinct up to sign: proportional rows in $`Q`$
would merge the corresponding classes of $`S`$. Conversely any
such $`Q`$ and normalized signs give exactly the stipulated
class partition and signs, including the correct diagonal.

In an $`S`$ fixed by $`(\sigma,d)`$, its partition $`\pi`$ is
$`\sigma`$-invariant. Let $`\bar\sigma`$ act on the blocks.
The sign $`\bar d_B=d_i u_i u_{\sigma i}`$ must be constant
over $`i\in B`$, as is seen by transporting two proportional
rows under $`\sigma`$. Conversely whenever this condition holds,
the displayed expansion is fixed precisely when $`Q`$ is fixed
by $`(\bar\sigma,\bar d)`$. Consequently

```math
R(\sigma,d)=F(\sigma,d)
-\sum_{\substack{\pi\text{ invariant, nondiscrete}\\
u\text{ normalized, compatible}}}
R(\bar\sigma,\bar d).
```

The discrete term is exactly $`R(\sigma,d)`$; each other term
has strictly fewer vertices, so this is a finite integer recursion
starting at 1 on zero vertices. One can cache by the signed cycle
type: relabel the cycles and switch vertex signs to put the product
of their signs on just one step of each cycle. Such signed
conjugation preserves both fixed counts and reducedness.

## Unlabeled answer

When $`d`$ is identically $`+1`$, a noncomplementary graph
is exactly one whose signed classes use only $`u_i=+1`$ in
the above normalized description. Equal rows are allowed.
For each ordinary permutation $`\sigma`$ its fixed count in
the required subclass is therefore

```math
C(\sigma)=\sum_{\pi\text{ invariant}}R(\bar\sigma,+).
```

If $`\lambda=(1^{m_1}2^{m_2}\cdots)`$ is a partition of $`n`$,
take $`\sigma_\lambda`$ of that cycle type and put
$`z_\lambda=\prod_{j}j^{m_j}m_j!`$. The required unlabeled count is

```math
a_n=\sum_{\lambda\vdash n}\frac{C(\sigma_\lambda)}{z_\lambda}.
```

This final Burnside sum uses the **ordinary** symmetric group,
not the switching group. Switching appears only inside the
recursion used to compute its fixed counts.

The recurrence and its base/orbit computations specify all $`a_n`$
from partitions and integer arithmetic. For scale, direct
implementation runs in $`2^{O(n\log n)}`$ elementary operations,
using signed conjugacy types and enumerating set partitions and
normalized signs along the way; it does not scan $`2^{\binom n2}`$
graphs. The companion replay checks the signed fixed counts and
unlabeled counts independently on small orders.
