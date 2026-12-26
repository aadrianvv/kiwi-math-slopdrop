# Simultaneous rim moves and the finite near-column layer

**Scope.** The 39 prescribed finite sources of S0047 in degrees 26 through 64, and the targets obtained by transposing `(n−k,τ)` for every partition `τ` of `4≤k≤13`. This gives 14,274 distinct degree–shape pairs within one entry. This document and its reproducible integer checks are not a complete native Lean proof of this entire layer, and do not close any whole degree or certify another ranked entry. The separate zero-hypothesis degree-27 hard edge has its own strict native receipt at `86ff0dc3975fdb5372a003f8d01ce05cb56dd3f0`.

## Why a single trace works

Let `a` be the prescribed self-conjugate source, `w=(n−k,τ)`, and `w'` its transpose. If the absolute character of `w` on split classes is bounded by `B`, the kernel-checked associator theorem gives `2 m_b(w') ≥ |T(w)|−B` for each exchange sign `b`, where `T(w)=m_+(w)−m_−(w)` is the *untransposed* trace difference. Split means all cycles, including any fixed point, have distinct odd lengths. It suffices to obtain a strict margin; no division or rounded floating-point comparison is used.

Take `q=min(k,τ₁+length(τ)−1)`. A border strip avoiding the first row has length at most `q`: it fits within the off-row area and its length fits within the hook starting at the first square of the second row, by the literal endpoint inequalities. A larger cycle therefore forces the unique possible starting row, and its length fixes the ending row. It has at most one surviving child, with coefficient ±1. The gate cannot increase under containment. Accordingly remove all cycles greater than `q` first. The terminal list `c` is a descending subset of the odds up to `q`, with sum ≤n. In particular there are at most 128 subsets to consider in this audit, not a degree-n character table.

**A second elementary bound for this terminal.** For a diagram `μ` of size `s`, a length-`r` rim removal can be performed at at most `⌊s/r⌋` locations (`r>0`). In beta coordinates `b_i=μ_i+h−1−i`, for row indices `0≤i<h`, an endpoint from row `i` means that `b_i−r` is nonnegative and not already among the beads. There is at most one such rim per starting row. Move *all* available starting beads down by `r` simultaneously. The new positions are nonnegative and still distinct: the moved ones land in distinct old holes and no old unmoved bead has moved. The sum of `h` distinct nonnegative positions is at least `h(h−1)/2`, while the old sum was `s+h(h−1)/2`. Thus the number of moves times `r` cannot exceed `s`. This argument does **not** assert that the drawn border strips are disjoint.

Induction in the Murnaghan–Nakayama formula gives the absolute bound `∏_i floor((c_i+...+c_t)/c_i)` for every diagram of the required size. Take the maximum over the terminal subsets just described. It is at most 36 even at `q=13`; in degrees 27 and 41 the area bound improves that maximum to 4 and 12 respectively. This bound is independent of every individual target character. It is deliberately conservative.

The untransposed trace uses the previously documented small ordinary-block calculation: for each vertical-strip removal `κ⊆τ` of any size `j`, restrict to `S_j×S_(n−j)`, take the character on squares, and average the long block. Every ordinary Specht has Frobenius–Schur indicator +1, so only the signed count of the surviving small-block Murnaghan–Nakayama chains remains. Alternating these counts with signs `(−1)^(|τ|−|κ|)` gives `T(w)` by vertical inversion of ordinary Pieri. This is a calculation of the *difference*, not a claim that the long-block representation is one-dimensional. See `NEAR-COLUMN-SIGNED-FORMULA.md` and the small-block source trace notes for the full inverse/character expressions.

## Checked finite numbers

* On all 14,274 targets, `|T(w)|−B_packed > 0`. Its minimum is 13; thus the estimate gives at least 7 copies in **each** transpose sector for every member of this layer. This is a lower bound, not an exact multiplicity.
* Even the coarser split-column bound, `floor(sqrt(∏_{odd j≤q}j))` (with the elementary `q≤6` bound one), passes 14,263. For all 11 coarse misses the supplement independently computes the exact target character on **every** split class. Its actual maximum is just 1 or 2 in each case.
* Fourteen separate checks at degrees 26 and 27 compare the small-block `T(w)` directly to the unreduced exact original sum `∑_{c⊢n} |C_c| χ_a(c²)χ_w(c)/n!`, including all 3,010 conjugacy classes at degree 27. The hard n27 two-column case gives 2,067; the packed cap 4 gives a lower bound of 1,032 in each sector. The actual verified existence is independent of this estimate.

## Replay

These two Python scripts use only integer arithmetic and the adjacent `near-column-lr.py` helper. From this directory:

```sh
python3 near-row-single-chain.py --formalization /path/to/formalization --degrees 26-64 --max-depth 13 --output /tmp/near-row-chain-full.json
python3 finite-near-column-audit.py --formalization /path/to/formalization --raw /tmp/near-row-chain-full.json --output /tmp/near-row-chain-supplement.json
```

The compressed raw table is complete, not a random sample. The supplement records source and raw SHA-256, all 11 fallback split columns, all 14 full comparison numerators, and every bounded terminal-subset maximum used. Neither Git dates nor this calculation establish a literature priority claim.
