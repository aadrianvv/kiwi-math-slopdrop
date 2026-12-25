> **ID:** `Audit 2.5` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2019
> **Target / Source:** [Flanagan–Lacasa–Nicosia (2019), §3.1 (arXiv:1903.00754)](https://arxiv.org/abs/1903.00754)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/structure-feigenbaum-replay.py`](checks/structure-feigenbaum-replay.py)) · ✅ Full statement checked in [Lean 4](../../../formalization/KiwiLean/Audit2_5Feigenbaum.lean)
> **Scope & Prior-Work Credit:** Flanagan–Lacasa–Nicosia §3.1 gave numerical evidence and a diameter lower bound; retained scope is all-level simplicity for n >= 2.
> **Epistemic Status:** AI-assisted proof (GPT-6.2 / Dot), kernel-checked for the stated scope, pre-release literature-screened and not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/audit-2-5.md)

---

# The Feigenbaum adjacency spectrum is simple from level two onward

**Statement (added in the verification campaign).** For $`n\ge0`$ let $`F_n`$ be the graph on $`\{0,1,\ldots,2^n\}`$ with edges $`\{q2^j,(q+1)2^j\}`$, $`0\le j\le n`$, $`0\le q<2^{n-j}`$ (the Feigenbaum graph $`F_n=F_n^1`$ of the source) and $`A_n`$ its adjacency matrix. *Claim:* for every $`n\ne1`$ all $`2^n+1`$ eigenvalues of $`A_n`$ are simple; for $`n=1`$ ($`F_1`$ is a triangle) the eigenvalue $`-1`$ is double. Source: R. Flanagan, L. Lacasa, V. Nicosia, *On the spectral properties of Feigenbaum graphs*, arXiv:1903.00754, J. Phys. A (2019), doi:10.1088/1751-8121/ab587f, §3.1 (after Theorem 5, diameter $`D_n=n`$, which gives $`q(A_n)\ge n+1`$ distinct eigenvalues): "numerical evidence suggests instead that $`q(A_n)=V_n=2^n+1`$, i.e. all eigenvalues seem to be distinct, something that we leave as a conjecture" (also the caption of their Figure 3.2). The conjecture as literally stated fails only at $`n=1`$.

**Target 2.5 / Wave 11.F′.** Flanagan–Lacasa–Nicosia's
[§3.1 distinctness conjecture](https://arxiv.org/html/1903.00754#S3.SS1)
holds for every $`n\ge2`$. The level-zero graph is a single edge and
also has simple spectrum. The literal all-level statement has the
exception $`n=1`$: the triangle has the double eigenvalue $`-1`$.

Write $`F_0`$ for an edge with distinguished endpoints. To form $`F_{j+1}`$
join two copies of $`F_j`$ at one endpoint and add an edge between the
remaining endpoints; this agrees with the graph $`F_n=F_n^1`$ in the source.
More explicitly, on $`\{0,\ldots,2^n\}`$ the edges are
$`\{q2^j,(q+1)2^j\}`$ for $`0\le j\le n`$ and
$`0\le q<2^{n-j}`$; this follows immediately by induction from the
inflation rule. Schur complementation in $`xI-A`$, in the order of the dyadic midpoints
from smallest blocks to largest, gives symmetric two-endpoint blocks
with diagonal $`a_j`$ and off-diagonal $`-d_j`$. With $`y_j=2a_j-x`$,
the pivot at the shared midpoint is $`y_j`$ (the original term $`x`$
was counted twice), and the original outer edge contributes $`-1`$.
Thus the recurrence whenever $`y_j\ne0`$ is

```math
y_0=x,\qquad d_0=1,\qquad
y_{j+1}=y_j-\frac{2d_j^2}{y_j},\qquad
d_{j+1}=1+\frac{d_j^2}{y_j}.
```

It follows also that

```math
y_j=y_{j+1}+2d_{j+1}-2,\qquad
d_j^2=y_j(d_{j+1}-1). \qquad (1)
```

**Zero pivots.** For an eigenvalue $`x`$, all embeddings of $`\mathbb Q(x)`$
are real, since the adjacency matrix is real symmetric and has monic
integer characteristic polynomial. If $`j<n`$ is the first index with
$`y_j=0`$, then $`d_j\ne0`$. For $`j=0`$ this is immediate; if both were
zero for $`j\ge1`$, (1) would give $`y_{j-1}=-2`$ and $`d_{j-1}^2=2`$.
This is impossible for $`j=1`$, and for $`j\ge2`$ take the embedding
with $`d_{j-1}=\sqrt2`$ (the embedding of $`\mathbb Q(\sqrt2)`$ extends
to $`\mathbb Q(x)`$). Now $`y_{j-2}=-4+2\sqrt2<0`$, and the forward
recurrence implies $`d_{j-1}\le1`$, a contradiction.

After eliminating vertices not divisible by $`2^j`$, the remaining
coordinates are the multiples of $`2^j`$. There is an effective
coupling $`-d_j`$ between consecutive multiples, since each length-$`2^j`$
interval has had exactly its interior eliminated. All original edges
at coarser levels still run between multiples of $`2^{j+1}`$ and
remain unchanged. Consequently the zero-pivot coordinates
$`(2q+1)2^j`$ are independent and each has precisely two couplings
$`-d_j`$, to $`q2^{j+1}`$ and $`(q+1)2^{j+1}`$. There are
$`2^{n-j-1}`$ such midpoints and $`2^{n-j-1}+1`$ coarse endpoints. This gives a matrix of the form
$`\begin{pmatrix} C & -d_j B\\-d_jB^\top&0\end{pmatrix}`$,
where $`B`$ is the unsigned vertex-edge incidence matrix of the path
on the surviving endpoints. The path has one fewer edge than vertex
and its incidence matrix has full column rank, by successively considering
the first row and then the adjacent rows. Every kernel vector therefore
projects injectively onto $`\ker B^\top`$, a one-dimensional space.
The eigenvalue is simple. This part recovers the earlier draft.

**Nonzero pivots: backwards invariant.** A repeated eigenvalue with
all interior pivots nonzero must have both entries of the final
$`2\times2`$ Schur block zero: $`y_n=-x`$ and $`d_n=0`$.
For every algebraic conjugate $`x'`$, conjugate the recurrence and
drop the prime for notation; all denominators stay nonzero. Equation
(1) first gives

```math
y_{n-1}=-x-2=-d_{n-1}^2<0.
```

At index $`n-1`$ the state $`(r,d)=(-y_{n-1},d_{n-1})`$ satisfies
$`r>0`$ and $`r+2>2|d|`$, since $`d^2+2-2|d|=(|d|-1)^2+1`$.
These two strict inequalities are preserved when taking a predecessor.
Indeed by (1), the predecessor $`(r_*,d_*)`$ satisfies

```math
r_*=r-2d+2>0,\qquad d_*^2=r_*(1-d).
```

Using $`r_* - 4(1-d)+4=r+2d+2`$,

```math
(r_*+2)^2-4d_*^2=r_*(r+2d+2)+4>0.
```

Since $`r_*+2>0`$, this proves $`r_*+2>2|d_*|`$. Induction back to
$`y_0=x`$ gives $`x<0`$, and $`y_{n-1}=-x-2<0`$ gives $`x>-2`$.
Consequently **every conjugate of the algebraic integer $`x+1`$ has
absolute value less than one**. Its norm is an integer of absolute
value less than one, so $`x+1=0`$.

Finally $`x=-1`$ gives $`y_1=x-2/x=1`$. If $`n\ge2`$, index 1
belongs to the predecessor chain for which we proved $`y_1<0`$.
This contradiction disposes of the last case, without any modular or
finite-level computation. $`\square`$

**Independently checkable points.** The new argument is the invariant
$`r+2>2|d|`$ and the norm step. The Schur recurrence and zero-pivot path
argument were present in the earlier work and are reproduced here to
make the draft self-contained. The theorem concerns $`k=1`$, not the
distinct spectral-curve question with general $`k`$. The original
article contains numerical evidence and a diameter lower bound, not
this proof. Flanagan's
[thesis, §5.3.1, pp. 116–118](https://qmro.qmul.ac.uk/xmlui/bitstream/handle/123456789/68587/Flanagan_RE_PhD_final_150520_edited.pdf?sequence=3#page=116)
likewise calls distinctness a conjecture; it adds a numerical spectrum
comparison through level 13, not a proof. Targeted searches for later
work found no exact solution; this is not formal priority certification.

### Prior work and what is new (verification campaign, 2026-12)

The source proves only the diameter bound (Theorem 5) and states distinctness as a conjecture from numerics. "The earlier work" and "the earlier draft" above evidently refer to a superseded internal draft of this entry (the campaign found no publication containing them): the Schur-complement recurrence and the zero-pivot argument are, as far as the campaign could find, first written here. No later proof was found among the works citing the source. New here: the whole proof — the dyadic Schur recurrence, the zero-pivot kernel argument, the backward invariant $`r+2>2|d|`$ and the norm argument forcing $`x=-1`$.

**Reproducibility.** `python3 checks/structure-feigenbaum-replay.py` (run from this folder; SymPy; under 2 s) checks for $`n\le5`$ that the recurrence reproduces the characteristic polynomial computed directly from the graph, and for $`n\le7`$ that $`\gcd(f,f')`$ is $`1`$ except $`x+1`$ at $`n=1`$; last line `n=7: degree 129, repeated-factor gcd 1`. Role: `SANITY-ONLY` (the proof is computer-free).

## Lean ranked closure

[`audit_2_5_ranked_closure`](../../../formalization/KiwiLean/Audit2_5Closure.lean)
proves that the actual real adjacency characteristic polynomial has distinct roots
at every level `n≥2` and at level zero. At level one it proves both that the roots
are not nodup and that the polynomial is exactly `$(X-2)(X+1)^2$`. The closure also
includes `adj_dyadic`, identifying the formal adjacency predicate with exactly the
dyadic edges above.

From `formalization/`, run `./replays/check-audit-2-5-cold.sh`. The strict
two-module cold replay passed with source hashes, warnings as errors,
`--error=hasSorry`, and seven axiom reports using only `propext`,
`Classical.choice`, and `Quot.sound`. No Python replay, floating-point computation,
or finite-level search is a premise. See
[the verification record](../../../formalization/AUDIT-2-5-SCOPE.md).
