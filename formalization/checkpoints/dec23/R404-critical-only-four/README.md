# R404: critical-only input for the physical balanced four-arm estimate

**Status.** The original finite/infinite Bernoulli laws on the triangular lattice now satisfy an honest two-sided four-arm bound throughout a nontrivial natural nearcritical window:

`ArmMenger.four_window_from_critical_orders disks orders env : ∃ b K, 0<b ∧ 1≤K ∧ Clock.Window b K`.

This means actual four arms from the unit box to radius t have probability at most K t^(-5/4), on either side of criticality, when |p−1/2| t^(3/4)≤b. The preceding `positive_phase_window_from_critical_orders` also handles genuine two-white/two-black and four-white/two-black annuli on the *positive-bias* side, with the fixed-small/variable-start exponents stated in `anchorWeight`. We do not infer every oriented six-arm estimate on both sides from this theorem. We do not assume any nearcritical arm comparison, correlation length, positive pivotal lower bound, or critical arm quasi-multiplicativity. The remaining paper inputs are **critical**: a two-sided one-arm envelope plus fixed-start ordinary sharp P4 and moving critical P4/P6 order bounds. [Du–Gao–Li–Zhuang, (1.6), Lemma 2.6(3) and Remark 2.7](https://arxiv.org/pdf/2205.15901) distinguish ordinary polychromatic Pj from alternating Aj. Our separate `critical_orders_from_literature` derives the input inequalities from ordinary sequential logarithmic limits and the fixed-start polynomially normalized limit. The elementary strict finite-rank proof and spatial gluing do not deduce DGLZ's theorem. For the architecture of arm defects and nearcritical power stability compare [Nolin, Proposition 17 and Theorem 26](https://arxiv.org/pdf/0711.4948). This formalization is not a priority claim for nearcritical arm stability.

**Replay.** The 253 local source files in this packet are exactly those imported by the canonical direct four-arm endpoint, not 253 independent results. Every source matches its native receipt, every local dependency's recorded object SHA equals its producer's SHA, and all 253 output objects were present (no missing or mismatched entry). The replay order, source/object/import hash manifest, individual stored logs, Lean toolchain and Lake manifest are inside. Reconstruct in an empty companion directory backed by the pinned mathlib:

```sh
cat bundle.part-*.b64 | base64 -d > four-arm-closure.tar.gz
# SHA256: 7f6f9d24370c0d1684434a0c0bb5a2cef0d714cf43aef226b29deadb5b3bcb36
mkdir -p four-arm-replay && tar -xzf four-arm-closure.tar.gz -C four-arm-replay
```

Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Native checks used `-j1 -DwarningAsError=true --error=hasSorry`. The axiom prints below are actual kernel audits, not textual scans. The full compact-Λ extension has independent source but is not part of this 253-object archive; it is not needed for this small window. The separately direct-checked `true_moving_critical_volumes` yields BOTH actual tail and atom limits at every |2pₙ−1|√n→0, with common positive κ and atom coefficient (5/91)κ, assuming exactly the critical disk limit and [Camia's ordinary critical moving-site connectivity law](https://arxiv.org/abs/2203.08167). That is *not* full λ=0, much less fixed nonzero Stauffer parameter or the full ranked target. New periodic finite-torus comparison sources are separate downstream work; no unverified periodic final is claimed.

```
'KiwiLean.R404.Triangular.ArmMenger.actual_middle_site' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.true_microscopic_site' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.genuine_positive_site_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.positive_phase_window_from_critical_orders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.four_window_from_critical_orders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.BoardExposure.moving_finite_tail_amplitude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.BoardExposure.true_moving_critical_volumes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
09ead7790c56fe1a9c8e9ff147eaa87c6a5be1591fb68393c350fa82dab2b7b5  .lake/build/lib/lean/KiwiLean/R404/Dec23MiddleGatePrices.olean
1c959a5ddc9b3bc9d0e4d0cd5f9144cb342427ce90a1c80c5d55274f58ae2fb8  .lake/build/lib/lean/KiwiLean/R404/Dec23PositiveSiteAssembly.olean
1814290a6e4a6ac9eff997b768cb8d29c7f1f0b99c5bab94c019c68bb9402d5d  .lake/build/lib/lean/KiwiLean/R404/Dec23CriticalOnlyFourWindow.olean
908048327a3e1a08e7a0074df02ccc98f5eac3e85538ae1fa4be74dad38649a3  .lake/build/lib/lean/KiwiLean/R404/Dec23MovingCamiaCriticalAmplitude.olean

```
