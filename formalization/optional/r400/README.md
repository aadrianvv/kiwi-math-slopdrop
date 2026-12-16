# R400: actual normalized two-puncture covering

The entry is `KiwiLean.R400.BEActualSmallCover.exists_small_real_cover`. It constructs a real normalized covering at the exact parameter of a conformal quadrilateral and proves that this parameter is strictly below 1/39. Unrestricted extremality is a separate statement.

## Optional dependency and attribution

This proof uses the Jordan-domain boundary extension in [TauCeti, Jordan/UpperHalfPlane.lean](https://github.com/TauCetiProject/TauCeti/blob/1f9b4414105d86e487a4ac4c3d3397076a44d0d2/TauCeti/Analysis/Complex/Conformal/Jordan/UpperHalfPlane.lean#L49-L62), copyright (c) 2026 The Tau Ceti contributors, released under the [Apache License 2.0](https://github.com/TauCetiProject/TauCeti/blob/1f9b4414105d86e487a4ac4c3d3397076a44d0d2/LICENSE). No TauCeti source is copied into this packet. The replay extracts the exact 152-file source cone, preserving its original headers, and checks its SHA-256 manifest before compilation. All 152 files compiled unchanged with Kiwi's Lean 4.35.0 and mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The provider's Lake configuration is not used.

## Reproduction

Use a fresh Kiwi checkout containing this proof. The project keeps its original Lean and Mathlib pins. The three donor-dependent modules `BEFromTauCeti`, `BEActualCover` and `BEActualSmallCover` are isolated under `formalization/optional/r400/` so that neither the default build nor the standard recursive checker imports the provider. `BESmallCover` and its predecessors have no provider import. The project must already have its pinned Lean binaries and mathlib dependencies available.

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

The recorded run used an isolated native Lean search path with previously compiled unchanged project prerequisites, then the one-keyword visibility overlay, then the remaining named source files and a fresh top import. The fresh-order script above instead builds the whole Kiwi closure from source. `manifest.json` lists all 202 Kiwi source paths, module names and accepted source hashes; `source-manifest.json` separately covers the 152 TauCeti sources. Only source hashes, not cross-machine artifact hashes, are replay gates. The driver ends by replaying the named endpoint and the axiom audit in `audit-cover.lean`.
