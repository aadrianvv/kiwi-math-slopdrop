# S0047, degree 26: reproducible signed-character certificate

**Status: partial native replay. This checkpoint does not certify degree 26 or the complete Bessenrodt–Bowman statement.** The intended endpoint is `KiwiLean.S0047.FiniteAtlas26.Compact.degree_26_optimal`, for the prescribed source `[7,6,4,4,2,2,1]`. It asks for the two genuine exchange sectors, not just ordinary Kronecker positivity.

## Why the certificate is small enough to replay

* The previous degree-22 donor and exact three- to six-row and tall-boundary packet theorems handle the structural cases. Exactly 1,110 remaining targets need a numerical signed-prefix check; the character and norm data range over all 2,436 partition classes. A separate [integer audit of every required target](../verify_all_targets.py) does not assume these structural reductions.
* The 6,585 requested character values use 22,931 recursive states, but only 10,807 expensive states are memoized. A table hit checks the **full shape and cycle type**; a miss runs the actual recursive evaluator. The local recurrence soundness theorem uses only `propext` and `Quot.sound`.
* For a given finite prefix let `r₊,r₋` be its two weighted correlations and `E₊,E₋,Y` its two signed source energies and target energy. Prove these five integers by summing contributions on short, disjoint slices. The sign-specific test is `r > 0` and `r² > (U−E)(26!−Y)`. Here `U` is the full signed energy in the same normalization. The general five-moment assembly and its eight-class pilot are kernel-checked. The first two full-length target prefixes now pass Lean's two strict sign tests on **277** and **171** classes, for shapes (2⁴,1¹⁸) and (2⁵,1¹⁶), respectively ([exact source and native-object receipts](first-long-prefixes.json)). Remaining targets, source-oracle binding, and the actual Specht endpoint still need their own checks. The standalone integer audit is not used as an axiom.

## Source reconstruction and independent check

Start from the public `formalization/` at `53bbc4553b900fb20db009d9fdcb1aa7691473f6`. Keep this directory of generator files intact. Set `F` to that formalization, `G` to this generator directory, and `W` to a new scratch directory. The sources are generated in a distinct overlay, not in the original checkout:

```sh
python3 -B "$G/reconstruct26.py" "$F" "$W/generated"
cmp "$G/reconstruct-manifest.json" "$W/generated/MANIFEST.json"
```

This reconstructs 785 reachable Lean modules, byte for byte, using standard Python only. Source hashes are **not** Lean acceptance receipts. The generated numerical modules are deliberately split to permit a single memory-bounded compiler to yield between small batches.

Recover the optional dependency sources from the pinned manifests, or supply matching local copies. Run these commands from `F`:

```sh
cd "$F"
python3 optional/s0047-split-square/reconstruct-saxl.py --output "$W/saxl"
python3 optional/s0047-finite-work/reconstruct-tauceti.py "$W/tau" --include-lr
python3 -B "$G/check_replay26.py" --formalization "$F" --overlay "$W/generated" \
  --saxl "$W/saxl" --tau "$W/tau" --plan-only
```

The manifest-checked plan has 785 generated modules, 284 canonical Kiwi, 52 OAI and 229 TauCeti, plus the pinned mathlib/toolchain. For a strict native run, prepare the normal Lean 4.35.0/mathlib installation in `F`, replace `--plan-only` by `--objects "$W/objects"`, and optionally add `--kernel` for a final standalone `leanchecker` run. The replay verifies the source/import fingerprint and the native object hash on resume. It does not merge files or change the ranked badge.
