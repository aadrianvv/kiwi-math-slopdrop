# R400: the unrestricted holomorphic Goldberg constant

The entry is [`BEGoldberg.goldberg`](KiwiLean/R400/BEGoldberg.lean). It gives the exact infimum over the unrestricted holomorphic class, its attainment, and both directions of the extremizer classification. [`GoldbergClass.Eligible`](../../KiwiLean/R400/GoldbergClass.lean) requires an analytic function on the open unit disk with a finite exact marked set and positive unequal sums of the actual zero and one-point multiplicities. No pair of counts is prescribed. The companion `BEGoldberg.fixed_counts` includes the real version and coalescence. The separate polynomial identity and the decimal approximation are not part of this verification.

## Optional dependency and attribution

This proof uses the Jordan-domain boundary extension in [TauCeti, Jordan/UpperHalfPlane.lean](https://github.com/TauCetiProject/TauCeti/blob/1f9b4414105d86e487a4ac4c3d3397076a44d0d2/TauCeti/Analysis/Complex/Conformal/Jordan/UpperHalfPlane.lean#L49-L62), copyright (c) 2026 The Tau Ceti contributors, released under the [Apache License 2.0](https://github.com/TauCetiProject/TauCeti/blob/1f9b4414105d86e487a4ac4c3d3397076a44d0d2/LICENSE). No TauCeti source is copied into this packet. The replay extracts the exact 152-file source cone, preserving its original headers, and checks its SHA-256 manifest before compilation. All 152 files compiled unchanged with Kiwi's Lean 4.35.0 and mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The provider's Lake configuration is not used.

## Reproduction

Use a fresh Kiwi checkout containing this proof. The project keeps its original Lean and Mathlib pins. The four donor-dependent modules `BEFromTauCeti`, `BEActualCover`, `BEActualSmallCover` and `BEGoldberg` are isolated under `formalization/optional/r400/` so that neither the default build nor the standard recursive checker imports the provider. `BESmallCover`, `GoldbergSharp` and their predecessors have no provider import. The project must already have its pinned Lean binaries and mathlib dependencies available.

Run from the repository root:

```bash
set -euo pipefail
export REPO="$PWD"
export PACKET="$REPO/formalization/optional/r400"
export TAU_STAGE="$(mktemp -d)"
rev=1f9b4414105d86e487a4ac4c3d3397076a44d0d2
curl -fsSL "https://codeload.github.com/TauCetiProject/TauCeti/tar.gz/$rev" |
  python3 "$PACKET/serial.py" extract
cmp "$PACKET/source-manifest.json" "$TAU_STAGE/source-manifest.json"
cd formalization
lake env bash -c 'export LEAN_PATH="$TAU_STAGE:$LEAN_PATH"; python3 "$PACKET/serial.py"'
lake env python3 "$PACKET/check-kiwi.py" "$REPO"
```

The source-checked replay builds each named project module with strict Lean options. It includes the generated arithmetic certificates, which are replayed in the kernel. `manifest.json` lists all 440 Kiwi modules, including the earlier covering endpoint retained for the audit. `source-manifest.json` covers the 152 TauCeti sources. Only source hashes, not cross-machine artifact hashes, are replay gates. The driver ends with [the statement and axiom checks](audit-cover.lean).
