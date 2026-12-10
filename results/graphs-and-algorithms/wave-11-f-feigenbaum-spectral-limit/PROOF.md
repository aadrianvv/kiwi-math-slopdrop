> **ID:** `Wave 11.F` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2019
> **Target / Source:** [Flanagan–Lacasa–Nicosia, arXiv:1903.00754, §3.2](https://arxiv.org/abs/1903.00754)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/verify_feigenbaum_bound_2_13.py`](checks/verify_feigenbaum_bound_2_13.py)) · Lean 4 not started
> **Supporting Proofs:** [`supporting/FEIGENBAUM-PERRON.md`](supporting/FEIGENBAUM-PERRON.md)
> **Scope & Prior-Work Credit:** Analytic empirical spectral-distribution limit (paper §3.1) plus companion Perron upper bound (§3.2, with bundled exact rational replay for n=2..13); distinct from Audit 2.5 (simple spectrum).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The Feigenbaum empirical spectral distribution has a continuous limit

Companion result to the Perron-root draft (not a second roster slot by
default). In §3.1/Figure 3.2, Flanagan–Lacasa–Nicosia (2019 preprint,
2020 journal), https://arxiv.org/abs/1903.00754, observe that the sorted
spectra appear to approach a shape. The following theorem puts this
observation on a CDF footing, not the separate conjecture of
distinct eigenvalues or the k-dependent Toeplitz-band problem.

**Theorem.** With $`N_n=2^n+1`$, let $`H_n`$ be the CDF of the
uniform measure on all $`N_n`$ adjacency eigenvalues of $`F_n`$, counting
multiplicity. Then $`H_n`$ converges uniformly to a continuous CDF,
at rate $`O(2^{-n})`$. Every eigenvalue of every $`F_n`$ has
multiplicity at most two.

**Rank argument.** Delete both endpoints and the midpoint of $`F_n`$.
The remaining adjacency matrix is two copies of the interior of
$`F_{n-1}`$, which is also obtained by deleting four vertices from two
disjoint copies of $`F_{n-1}`$. At any real threshold, interlacing shows
that the counting functions of the undeleted matrices differ by
at most four: their differences from the common submatrix's count
lie in [0,3] and [0,4], respectively. The matrix sizes are $`N_n`$
and $`N_n+1`$, so $`\|H_n-H_{n-1}\|_\infty\le 5/N_n`$. Sum the
geometric bound. The uniform limit is a CDF: monotonicity and
right-continuity are preserved, and comparison to any sufficiently
large fixed $`H_n`$ gives the endpoints 0 and 1 at infinity.

**Uniform multiplicity.** Let $`x`$ be an eigenvalue, so $`x`$ and its
algebraic conjugates are real (all are roots of the monic integral
characteristic polynomial). Use the Schur recursion in
FEIGENBAUM-PERRON.md. If $`y_0,\dots,y_{n-1}`$ are nonzero, the
interior eliminations leave a matrix of size two, so nullity is
at most two. Otherwise let $`j<n`$ be the first index with $`y_j=0`$.
We claim $`d_j\ne 0`$. This is immediate for $`j=0`$; for $`j=1`$,
a simultaneous zero would force $`d_0^2=2`$, impossible.
In general, if both vanished, then
$`y_j+2d_j=y_{j-1}+2`$ would give $`y_{j-1}=-2`$, and the
recursion would give $`d_{j-1}^2=2`$. Choose an embedding of
$`\mathbb Q(x)`$ into $`\mathbb R`$ taking $`d_{j-1}`$ to the positive
$`\sqrt 2`$; such an embedding exists because the map on
$`\mathbb Q(\sqrt2)`$ extends to a complex embedding, and all
conjugates of $`x`$ are real. All denominators before j stay nonzero
under the embedding. In the embedded recursion,
$`y_{j-2}=y_{j-1}+2d_{j-1}-2=-4+2\sqrt2<0`$, which would imply
$`d_{j-1}=1+d_{j-2}^2/y_{j-2}\le1`$, a contradiction.

After all lower-level eliminations, there are $`2^{n-j-1}`$
midpoints of pairs of $`F_j`$ blocks. They have zero diagonal and
no mutual edges. Their connections to the remaining $`2^{n-j-1}+1`$
vertices form the unsigned vertex-edge incidence matrix $`B`$ of
a path, scaled by the nonzero $`-d_j`$. All edges at higher levels
lie among the remaining vertices. In the kernel, the remaining
coordinates belong to $`\ker B^\top`$, which has dimension 1.
For each such choice there is at most one assignment of midpoints,
since $`B`$ has full column rank (successively use the first row
and walk down the path). Thus even in the vanishing-pivot case the
nullity is at most one.

**Continuity.** Each finite CDF has maximum jump at most $`2/N_n`$.
The uniform limit's largest possible jump is at most
$`2\|H-H_n\|_\infty+2/N_n`$, which goes to zero.
$`\square`$

Prior-work screen: The source provides numerical shape evidence, not
this uniform convergence and atom-free law. Looked for the same
limit under Feigenbaum, Haros and Farey terminology; the basic
low-rank convergence proof is standard, and priority of this
application is not yet certified.
