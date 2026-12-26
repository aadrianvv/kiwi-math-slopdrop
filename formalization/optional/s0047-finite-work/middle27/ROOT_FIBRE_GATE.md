# Bounding the square twist from a few source characters

**Status.** The finite character budgets below are exact-integer diagnostics for the split-square campaign. The general inequality is separate from the symmetric-group cycle-product computation. No degree or complete entry is asserted by this note.

Let `C_i` be the original class size, `N=n!`, and `x_i` an irreducible integer character with `Σ C_i x_i²=N`. For a representative `π` of class `q`, write `r_q=#{g:g²=π}`. Conjugation identifies the root sets of any two representatives. Consequently `C_q r_q = Σ_{i:sq(i)=q} C_i`, including `r_q=0`. For the squared-class source energy used by Cauchy–Schwarz,

```
U = Σ_i C_i x_{sq(i)}² = Σ_q C_q r_q x_q²
  ≤ Σ_{q∈H} C_q r_q x_q² + R (N − Σ_{q∈H} C_q x_q²),
```

provided `R ≥ r_q` for every unpinned output. There is no assumption about the omitted character values. The same proof applies to any set of input classes, using their restricted fibre weights. In particular a separate exact cancellation term can be removed before the estimate. The finite inequality only needs weighted fibre sums; the extra identity with a root count is needed to evaluate them via the next formula.

## Exact root count

Write `a_j` for the number of cycles of length `j` in `π`, including fixed points at `j=1`. Any square root `g` commutes with `π`. Squaring the induced permutation of the `j`-cycles gives the identity, so it leaves cycles single or pairs them. A single `j`-cycle must be preserved by a cyclic rotation; its square is the prescribed cycle in exactly one way when `j` is odd, and in no way when `j` is even. For any chosen pair of `j`-cycles, `g` must interleave them into one `2j`-cycle. Choosing where a fixed basepoint in the first cycle maps in the second gives exactly `j` interleavings: commutation then determines all images in the forward direction, and `g²=π` determines all images back. Thus, with `(-1)!!=1`,

```
F_j(a) = Σ_b binom(a,2b) (2b−1)!! j^b,       r_q = Π_j F_j(a_j).
```

For odd `j`, take every `0 ≤ 2b ≤ a`; for even `j`, allow only `2b=a`. In particular `I_a=F_1(a)` counts involutions, including the identity. Distinct cycle lengths make independent choices in the counting sense. This argument concerns ordinary permutations, not a conjectured character-table formula.

## Largest unpinned root count without listing partitions of n

For unpinned types moving `s` points, the fixed-point contribution is `I_(n−s)`. Initialize `D_1(0)=1`, `D_1(s>0)=0`. For successive lengths `j=2,…,n`, set

```
D_j(s) = max_{0≤ja≤s} D_(j−1)(s−ja) F_j(a).
```

By induction `D_j(s)` is the largest product from cycles of lengths `2,…,j` summing to `s`. Removing the `a` cycles of length `j` proves both inequalities. Hence `R = max_{s>k} I_(n−s) D_n(s)` is the exact largest root count outside moved support at most `k` (zero if empty). For smaller, partly selected supports, one may also take the maximum of the explicit unselected small types. This maximum uses polynomially many integer max/product operations, not a scan of all partitions or any unpinned character value. Sources need only be read at the positive-root small types that were pinned.

## Reproduction

Run in the directory containing the existing `audit27.py`:

```
python root_fibre_gate.py 8,6,4,3,2,2,1,1 --check
python root_fibre_gate.py 10,7,6,3,3,3,2,1,1,1 --check
```

The optional independent exhaustive check accumulates original class weights directly by their squared classes, checks the product formula for **every** class, compares the DP with the exact maximum at **every** moved-support size, and compares each sparse energy budget with the full true rim-hook source energy. It covered all 3,010 degree-27 and 21,637 degree-37 classes. Without `--check` the method uses no full class enumeration.

Degree 37 illustration (comparisons rounded, not proof thresholds):

| Maximum pinned support | Source types read | Upper bound / exact U |
|---:|---:|---:|
| 3 | 2 | 2.50849 |
| 6 | 5 | 1.00660 |
| 8 | 10 | 1.00094 |
| 10 | 16 | 1.000062 |
| 12 | 28 | 1.000002 |

The identity is one of the source reads. The gain concerns the squared-character energy, not automatically the independent ordinary-term or final gap test. A target that fails with the exact energy is not made positive by this upper bound. The already-running degree-27 336-read proof uses its original, independently valid energy bill; it does not depend on these numerical improvements.
