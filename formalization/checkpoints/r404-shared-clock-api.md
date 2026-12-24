# Preserving the existing clock API

The existing imports `TriangularClockSquare`, `TriangularClockDisk`, `TriangularClockBoxes`, `TriangularClockWindow` and `TriangularClockPower` remain valid. They now reuse the already verified `Dec23ClockSquareCore`, `Dec23ClockDiskCore`, `Dec24GPSPivotalWindowCore` and `Dec24GPSPivotalWindowPower`, rather than redeclaring the same named constants in parallel branches. The original public names and statements, including `Clock.four_prob_le_origin`, `Clock.Window` and `Clock.Window.multipoint`, are preserved. The historical umbrella also retains `PeelConvex` and its transitive API; the new spatial source need not load the unused conformal peeling material. This is a compatibility change, not a new percolation theorem.

The new ordinary-source spatial theorem and its independent 448-module audit are archived in `r404-cofinal-spatial-eq6.md` and `.tsv` at d8872e1fa0a84acd11f7723ceab8df20cf66e274. No research ranking or badge is changed.

Both public front doors are imported together in the attached smoke module, including `four_from_comparisons` and the new published-plane theorem.

Lean 4.35.0; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; warnings and `sorry`s are errors. The adjacent manifest records exact source and olean hashes **and** matching direct dependency receipts for all 553 local modules; SHA-256 `fb0a4a3fd8505ce31e965b373ce1b600db894114210ec7a8cee021c5fc270e9a`. No claim of completion of the full ranked entry.
