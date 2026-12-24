# Both regular staircase base covers: geometric certificate

This is progress on #33 (S0047), not completion of the ranked entry.

For m=8 and m=9, respectively, Lean now evaluates both full decision trees to `true` for the geometry alone. These move partitions of area 36 and 45 to the indicated geometric leaves. The regular shapes have at least three rows, width at least two, and either contain the second diagonal box or have width different from m. There are 17,956 and 89,109 such shapes, respectively, by ordinary partition enumeration. These are counts of shapes, not separate ranked claims. The two compressed trees have 1,613 and 5,625 nodes.

The kernel theorems are `KiwiLean.S0047.BaseCert.cbb8_0000` and `cbb9_0000`; both use the constant-true predecessor predicates. Neither asserts the predecessor itself genuinely occurs, nor does either prove the signs. The next step is to discharge the separate `Supported` proof tree (3,327 predecessor nodes), apply `level_of_tree` at each base, then the existing `Cut.regular_from_eight_nine` induction. The exceptional hook and the wider all-degree/enlarged-staircase parts remain independent.

## Reproduction

Use the repository's pinned Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. From `formalization/`, generate the files:
```sh
python3 optional/s0047-split-square/finite-cyclic-bases/emit-signed-replay.py --output KiwiLean/S0047
```
Then replay `KiwiLean.S0047.BaseGeo8Join008` and `KiwiLean.S0047.BaseGeo9Join031` in dependency order with Lean's `-DwarningAsError=true --error=hasSorry`. The untrusted producer chooses splits and kernel witnesses; the leaves are reduced with `decide +kernel`. No native evaluator is trusted.

The adjacent TSV binds all 96 transitive local modules to their source and exact local object SHA-256, with all dependencies bound. SHA-256 of the entire manifest is `3ec03483679a3504dbb285b50c7e9784e84621913f62749c985881dbaef2afc0`. These object hashes document this run; rebuilt binaries can vary with the particular build and toolchain.

## Separate structural improvement

`CriticalHookPieriTransfer.lean` was also strictly compiled: the ordinary Young-subgroup Pieri identity on irreducible characters implies the actual adjacent-hook decomposition separately in each of the two flip eigenspaces. It does **not** assume an eigenspace-specific Pieri rule or conclude the critical hook itself occurs. All theorems printed in that module use only Lean's three standard axioms.
