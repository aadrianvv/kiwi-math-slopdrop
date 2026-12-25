> **ID:** `Wave 11.F` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2019
> **Target / Source:** [Flanagan–Lacasa–Nicosia, arXiv:1903.00754, §3.2](https://arxiv.org/abs/1903.00754)
> **Verification Status:** ✅ Ranked claim checked in Lean 4 · [exact scope and replay](../../../formalization/SCOPES.md)
> **Supporting Proofs:** [`supporting/FEIGENBAUM-PERRON.md`](supporting/FEIGENBAUM-PERRON.md)
> **Scope & Prior-Work Credit:** Analytic empirical spectral-distribution limit (paper §3.1) plus companion Perron upper bound (§3.2, with bundled exact rational replay for n=2..13); distinct from Audit 2.5 (simple spectrum).
> **Epistemic Status:** AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened and kernel-checked in Lean 4. Peer review remains open.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-11-f.md)

---

# The Feigenbaum empirical spectral distribution has a continuous limit

Companion result to the Perron-root draft (not a second roster slot by
default). In §3.1/Figure 3.2, Flanagan–Lacasa–Nicosia (2019 preprint,
2020 journal), https://arxiv.org/abs/1903.00754, observe that the sorted
spectra appear to approach a shape. The following theorem puts this
observation on a CDF footing, not the separate conjecture of
distinct eigenvalues or the k-dependent Toeplitz-band problem.

*Definitions and source (verification campaign, 2026-12).* $`F_n`$ ($`n\ge0`$) is the graph on $`\{0,1,\dots,2^n\}`$ with edges $`\{q2^j,(q+1)2^j\}`$ for $`0\le j\le n`$ and $`0\le q<2^{n-j}`$; equivalently $`F_0=K_2`$ and $`F_n`$ is two copies of $`F_{n-1}`$ glued at one terminal, plus an edge joining the two outer terminals. This is the Feigenbaum graph $`F_n=F_n^1`$ of Flanagan–Lacasa–Nicosia (arXiv:1903.00754, §2.1, $`k=1`$), and it is isomorphic to the Farey graph $`F(n)`$ of Zhang–Comellas (Theoret. Comput. Sci. 412 (2011) 865–875, Definition 2.1 and the remark after it). The source's §3.1 remarks, from Figure 3.2, that "the spectrum appears to be converging to a particular shape as n increases"; it states no precise conjecture. The theorem below makes this precise as uniform convergence of the empirical eigenvalue CDF. The companion theorem in [`supporting/FEIGENBAUM-PERRON.md`](supporting/FEIGENBAUM-PERRON.md) addresses §3.2: the source's aim "to explain this scaling" ($`\lambda_{\max}(F_n)\sim n^{1/2}`$, fitted numerically for $`n\le26`$) and its conjectured bound (3.1), $`\lambda_{\max}(F_n)\le(\tfrac43n(n+1)(n+2))^{1/3}`$; it proves $`\rho_n/\sqrt n\to2`$, $`\rho_n=2\sqrt n+2+O(n^{-1/2})`$, and (3.1) for all $`n\ge1`$ (with equality at $`n=1`$; (3.1) fails at $`n=0`$, where $`\rho_0=1`$ and the right side is $`0`$).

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

## Prior work and what is new

*(Verification campaign, 2026-12.)* Flanagan–Lacasa–Nicosia, *On the spectral properties of Feigenbaum graphs*, J. Phys. A 53 (2020), DOI 10.1088/1751-8121/ab587f (arXiv:1903.00754), give the numerical spectrum (§3.1, Fig. 3.2), the conjecture that all eigenvalues are distinct (§3.1), the $`\sqrt n`$ fit and the bounds (3.1)–(3.7) for $`\lambda_{\max}`$, including the lower bound $`\sqrt{2n}`$ from the maximum degree $`2n`$ (Prop. 2, (3.6)). Their bound (3.1) is the Gelfand bound $`\rho\le\|A_n^3\|_\infty^{1/3}`$ combined with the formula $`\|A_n^3\|_\infty=\tfrac43n(n+1)(n+2)`$, which they found numerically but did not prove. The Feigenbaum graphs $`F_n`$ are the Farey graphs $`F(n)`$ of Zhang–Comellas (2011) (Farey graphs in the sense of Matula–Kornerup 1979 and Colbourn 1982); in that language Zhang–Wu–Comellas, *Counting spanning trees in a small-world Farey graph*, Physica A 391 (2012) 3342–3349 (arXiv:1201.4228), eq. (38), already give the number of spanning trees, which settles the source's tree-number conjecture (3.10) (values 3, 21, 945, 1845585 checked against the source's Table 1). Neither a precise limit of the empirical spectral distribution nor the asymptotics of the Perron root was found for Feigenbaum or Farey graphs. Ingredients that are not new: Cauchy interlacing for principal submatrices (the "rank argument" is the standard low-rank comparison of counting functions), Schur complements, and Perron–Frobenius. The bound "multiplicity at most two" is superseded by [Audit 2.5](../audit-2-5-feigenbaum-simple-spectrum/PROOF.md), which proves that every eigenvalue of $`F_n`$ is simple for $`n\ne1`$ (so the jumps of $`H_n`$ are $`1/N_n`$); the zero-pivot step here is the same argument. What this writeup adds: the uniform $`O(2^{-n})`$ convergence of $`H_n`$ to a continuous CDF, and (in the supporting file) $`\rho_n=2\sqrt n+2+O(n^{-1/2})`$ together with a proof of the conjectured bound (3.1) for all $`n\ge1`$.

## Reproducibility

The theorem on this page uses no computation. The original written supporting Perron-bound proof relies on [`checks/verify_feigenbaum_bound_2_13.py`](checks/verify_feigenbaum_bound_2_13.py) for the finite range $`2\le n\le13`$ of bound (3.1) (**THEOREM-CRITICAL for that written proof only**; $`n\ge14`$ and $`n=1`$ are analytic). It runs the Schur pivot recursion in exact rational arithmetic (`fractions.Fraction`) at $`x=n+1`$ and asserts that the interior pivots $`y_0,\dots,y_{n-1}`$ are positive and $`a_n>d_n`$, i.e. that $`(n+1)I-A(F_n)`$ is positive definite. Replay (Python 3, standard library only), from this folder:

```
python3 checks/verify_feigenbaum_bound_2_13.py
```

Expected output: `All 12 exact rational Feigenbaum Perron bound checks (n = 2..13) passed.` (exit 0, under 0.1 s).

## Lean ranked closure

[`wave11_f_ranked_closure`](../../../formalization/KiwiLean/Wave11FClosure.lean)
proves the complete ranked statement for the actual adjacency matrices: a continuous
monotone limiting empirical CDF with uniform error `5*(1/2)^n`, multiplicity at most
two, the cube-root spectral-radius bound for every `n≥1`, the explicit
`26004/√n` deviation from `2√n+2` for `n≥34`, and spectral-radius ratio limit two.
The small rational pivot certificate is proved locally with `decide +kernel`; the
Python replay above is historical sanity, not a premise of the Lean closure.

From `formalization/`, run `./replays/check-wave11-f-cold.sh`. The strict 24-module
cold replay passed with source hashes, warnings as errors, `--error=hasSorry`, and
40 axiom reports using only `propext`, `Classical.choice`, and `Quot.sound`. See
[the scope and verification record](../../../formalization/WAVE11-F-SCOPE.md).
