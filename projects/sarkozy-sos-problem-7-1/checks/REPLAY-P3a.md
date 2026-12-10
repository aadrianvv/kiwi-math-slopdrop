# Replay: positive weights (P3a)

Files: [`weighted-representations-all-lengths.md`](../weighted-representations-all-lengths.md),
[`weighted-representations-constants.md`](../weighted-representations-constants.md).
Environment used in the verification campaign: Linux x86-64, Python 3.13, standard library only.

| Command (from the project root `projects/sarkozy-sos-problem-7-1/`) | Role | Runtime |
|---|---|---|
| `python3 verify_125.py` | **THEOREM-CRITICAL** for the three exact onsets 101, 331, 201 of $`(1,2,32)`$ (constants file, Section 5): exhaustive list of excess multisets with dyadic cost at most the claimed minimum satisfying the necessary condition $`S(\rho)=-\rho^2`$, plus the forced-cover test | < 1 s |
| `python3 checks/p3a_positive_weights_check.py` | **SANITY-ONLY**, independent of `verify_125.py` (no use of $`\rho`$) | about 1 s |

Neither the classification theorem nor the constant criterion relies on computation; the
finite check is used only for the three onsets of $`(1,2,32)`$, which are small enough to
verify by hand from the displayed vectors as well.

## Expected output

`python3 verify_125.py` prints exactly

```
2 (1, 6) 66 101
3 (3, 5, 8) 296 331
4 (1, 2, 5, 7) 166 201
```

(sha256 of stdout `9a38538a6ae4323da50ab9e44036dccad05c330fd36090d16b01696239d97309`).

`python3 checks/p3a_positive_weights_check.py` ends with `ALL PASS` and exit status 0
(sha256 of stdout `196358c3f805932e4740b213d887febdcf2049ef028163f0d7fcfaf2a08d1489`).
It checks:

1. cyclic tiling by backtracking: $`\{0,1,5\}`$ tiles $`\mathbb Z/3`$, $`\{0,1,4,5\}`$ tiles $`\mathbb Z/8`$; $`\{0,1,3\}`$ (weights $`1,2,8`$) and $`\{0,2,3\}`$ (weights $`1,4,8`$) tile no $`\mathbb Z/N`$, $`N\le40`$ (for these the mask has no root of unity, so no $`N`$ at all);
2. least finite excess per residue class for $`B=\{0,1,5\}`$ is $`2,3,4`$ (so $`\mathcal E(B)=\{2,3,\dots\}`$), by exhaustive enumeration of covers;
3. the least dyadically weighted excess for $`(1,2,32)`$ at excess $`2,3,4`$ is $`66,296,166`$, each attained by a unique cover (exhaustive search over all covers with cost $`\le300`$, an argument independent of $`\rho`$);
4. the explicit witnesses $`T=3\mathbb N_0\cup\{1\}`$, $`(2+3\mathbb N_0)\cup\{0,3\}`$, $`(1+3\mathbb N_0)\cup\{0,2\}`$ (translated by 1) have exact ordered counts $`4,8,16`$ from onsets $`101,331,201`$ (exact counts up to $`n<1400`$);
5. the $`(1,2)`$ example of the constants file (count 1 from 6, $`r(1)=r(5)=0`$);
6. the sufficiency constructions (digit sets, disjoint translates multiplying the constant by $`m^d`$, dilation $`qA+\{0,\dots,q-1\}`$ multiplying it by $`q^{d-1}`$, mixed radix at base 6);
7. an exhaustive finite-window search: no set $`A\ni0`$ has $`r(n)=c`$ on the listed windows for $`(1,1,2)`$, $`(1,2,3)`$, $`(1,2,6)`$, $`(1,2,8)`$, $`(1,4,8)`$, for $`(1,2,4)`$ with $`c=3`$, $`(1,3,9)`$ with $`c=2`$, $`(1,2,32)`$ with $`c=1,2,4`$ (onset $`\le12`$), while windows for admissible pairs ($`(1,2,4)`$ with $`c=1,2,4`$; $`(1,3,9)`$ with $`c=4`$) have solutions. This is rigorous only for the finite windows stated and is consistent with the theorems.

## Lean replay

From `formalization/` run `bash replays/check-p3a.sh` with the pinned toolchain.
`KiwiLean.P3a.positive_weights_sufficiency` gives the existence direction of the
classification. `KiwiLean.P3a.prescribed_constant_sufficiency` realizes every
positive constant allowed by the two prime-valuation conditions. Both results
count ordered tuples from one infinite set of positive integers. The construction
uses a cyclic complement, independent mixed-radix slots, disjoint translates,
and a dilation. The proof establishes the required packing and counting bounds
for those sets.

For a fixed normalized plain digit set, `repCount_plainCover_iff` gives the
first target with the full count and proves the count stays full thereafter.
The separate lower-bound problem compares arbitrary representing sets. That
analytic reduction and the resulting least-onset theorems are still open in Lean.
