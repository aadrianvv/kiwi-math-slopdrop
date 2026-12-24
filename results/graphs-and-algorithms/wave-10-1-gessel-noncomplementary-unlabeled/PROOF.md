> **ID:** `Wave 10.1` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2022
> **Target / Source:** [Gessel, ECA 2022 S3I8, question 3](https://ecajournal.haifa.ac.il/Volume2022/ECA2022_S3I8.pdf#page=3)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_gessel_noncomplementary.py`](checks/replay_gessel_noncomplementary.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Answers Gessel's question (3) by an exact Burnside formula, computed through a signed-partition recursion, for the number of unlabeled graphs with no complementary open neighbourhoods; values through n = 10. The labeled generating function is Gessel's. The same question is answered, by a Möbius-inversion formula over signed partitions with closed block-cycle weights and values through n = 6, in Z. He, Zenodo [10.5281/zenodo.24859268](https://doi.org/10.5281/zenodo.24859268) (created 5 Dec 2026, 10:13 UTC).
> **Independent overlapping work.** This result was also obtained independently by Zixuan He ([Zenodo 10.5281/zenodo.24859268](https://doi.org/10.5281/zenodo.24859268)) as part of a large-scale rapid publication campaign preceding the public release of this collection. The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED (the same question is answered in a December 2026 Zenodo note, see Prior work) — [report](../../../review/reports/wave-10-1.md)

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

## Statement

For a finite simple graph on $`V`$ write $`N(v)`$ for the open neighbourhood. Two distinct vertices
$`v,w`$ have **complementary neighbourhoods** if $`N(v)=V\setminus N(w)`$ (complement in the whole
vertex set, so such $`v,w`$ are adjacent); equal neighbourhoods and disconnected graphs are allowed.
Gessel ([Mansour, *Interview with Ira Gessel*, Enumer. Combin. Appl. 2(2) (2022) #S3I8, p. 3,
question (3)](https://ecajournal.haifa.ac.il/Volume2022/ECA2022_S3I8.pdf#page=3)) shows by
inclusion–exclusion that the labeled exponential generating function of graphs with no such pair is
$`G(\tfrac12\log(2e^x-1))`$, $`G(x)=\sum_n 2^{\binom n2}x^n/n!`$ (labeled counts
$`1,1,1,5,33,629,21937,\dots`$), and says he has "no idea how to count" the unlabeled ones.

**Theorem.** Let $`a_n`$ be the number of isomorphism classes of such graphs on $`n`$ vertices. With
$`R`$ defined by the signed-partition recursion below (an integer recursion on signed cycle types,
started at $`R=1`$ on zero vertices), for every $`n\ge0`$

```math
a_n=\sum_{\lambda\vdash n}\frac{1}{z_\lambda}\sum_{\pi\ \sigma_\lambda\text{-invariant}}R(\bar\sigma_\lambda,+),
```

computable in $`2^{O(n\log n)}`$ operations. Values (bundled replay):
$`a_0,\dots,a_{10}=1,1,1,3,7,24,108,788,9930,237561,10954051`$.

## Derivation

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

## Prior work and what is new

- **Source and labeled count.** Gessel's question (3) in the ECA interview (2022); the labeled
  generating function $`G(\frac12\log(2e^x-1))`$ and the labeled values through $`n=7`$ are his
  (also in his seminar slides *Counting neighborhood-restricted graphs*, Brandeis, 19 Nov 2019, which
  list the unlabeled count as an open question). The method parallels the point-determining reduction
  (Read; Gessel and Li, [arXiv:0705.0042](https://arxiv.org/abs/0705.0042)), with signs added.
- **The same question elsewhere.** Z. He, *Unlabeled graphs with no complementary open
  neighborhoods: exact enumeration by signed partitions*, Zenodo
  [10.5281/zenodo.24859268](https://doi.org/10.5281/zenodo.24859268) (created 5 Dec 2026, 10:13 UTC),
  Theorem 3, gives an exact Burnside formula for the same count with the same conventions: for each
  permutation it groups the inclusion–exclusion over complementary-pair events by signed partitions,
  with Möbius coefficients and an explicit weight $`2^{b}`$ tested by block-cycle parity conditions
  (Theorem 2), a $`2^{O(n\log(n+1))}`$ bit-complexity bound, and values $`u_0,\dots,u_6`$
  $`=1,1,1,3,7,24,108`$, which agree with the values here.
- **What this writeup adds relative to that note.** A different route to the fixed counts (a
  subtraction recursion over reduced sign matrices, cached by signed cycle type, instead of Möbius
  inversion with closed weights), and the values $`a_7,\dots,a_{10}=788,9930,237561,10954051`$. The
  values through $`n=7`$ were also confirmed independently by isomorphism-class enumeration in the
  review. No OEIS entry was found for either the labeled or the unlabeled sequence (Dec 2026).

## Reproducibility

The theorem is proved by the argument above; the script is **SANITY-ONLY** for the recursion and is
what produces the listed values.

`python3 checks/replay_gessel_noncomplementary.py` (Python 3, standard library; options
`--max N` (default 10) and `--brute N` (default 6)). It prints `n a_n` for $`n=0,\dots,10`$ as listed
above and ends with `297 signed brute-force controls passed`; exit 0, about 30–120 s. For every signed
cycle type on at most 6 vertices it checks the recursion's $`R(\sigma,d)`$, and for unsigned types
the fixed count $`C(\sigma)`$, against direct enumeration of the matrices fixed by $`(\sigma,d)`$.
