import KiwiLean.R400.RadialStarCycle
import KiwiLean.R400.RadialStarTileEnergy
import KiwiLean.R400.RadialStarLift

/-!
# R400: the actual trace-14 exclusion, without a Dubinin assumption

An actual positively marked trace-14 holomorphic lift on the unwrapped
star would have normalized full-turn flux 2 arcosh(7)/π. On the finite
closed tile system inside the source its flux forces a lower bound on
every admissible test's Dirichlet energy. The explicit trimmed polynomial
trial has strictly smaller energy. The geometric supplier is thus proved
for this exact trace-14 situation; no general condenser theorem is used.
-/

set_option autoImplicit false

open Set MeasureTheory unitInterval
open scoped Topology MatrixGroups

namespace KiwiLean.R400.RadialStarTraceFourteen

open RadialStarDomain RadialStarTiles RadialStarAngles RadialStarFlux
open RadialStarEnergy RadialStarEnergyVariation RadialStarLift
open LambdaCompactReduction LambdaMarkedLoops LambdaWordMonodromy

noncomputable section

private theorem normalized_contDiffOn {L : ℝ} {marks : Finset ℂ} {φ : ℂ → ℂ}
    (an : AnalyticOnNhd ℂ φ (star L marks)) (W : ℝ) :
    ContDiffOn ℝ 1 (normalized φ W) (j ⁻¹' star L marks) := by
  intro p hp
  have anAt : AnalyticAt ℂ φ (j p) := an _ hp
  have hc : ContDiffAt ℂ 1 φ (j p) := anAt.contDiffAt
  have hr : ContDiffAt ℝ 1 φ (j p) := hc.restrict_scalars ℝ
  have hj : ContDiffAt ℝ 1 (fun p => (φ (j p)).re) p :=
    Complex.reCLM.contDiff.contDiffAt.comp p (hr.comp p j.contDiff.contDiffAt)
  unfold normalized
  exact (contDiffAt_const.add (ContDiffAt.const_smul W⁻¹ hj)).contDiffWithinAt

/-- Actual holomorphic slit-domain obstruction for a finite family of at
most seven distinct angular gaps. -/
theorem no_trace14_star_lift {marks : Finset ℂ} (P : Partition marks) (cap : P.q ≤ 7)
    (φ : ℂ → ℂ) (an : AnalyticOnNhd ℂ φ (star (Real.log 39) marks))
    (bound : ∀ z ∈ star (Real.log 39) marks, |(φ z).re| < Real.pi^2/(2*Real.arcosh 7))
    (rep : ∀ z ∈ star (Real.log 39) marks, φ (z+turn)=φ z+turn) : False := by
  let L := Real.log 39
  let W := Real.pi^2/Real.arcosh 7
  have ellPos : 0 < Real.arcosh 7 := Real.arcosh_pos (by norm_num)
  have Wpos : 0 < W := by dsimp [W]; positivity
  let S : Fin P.q × Tile → Set R2 := fun i => tile (P.gap i.1) i.2
  let O : Set R2 := j ⁻¹' star L marks
  let u := normalized φ W
  have op : IsOpen O := (star_open L marks).preimage j.continuous
  have inside (i : Fin P.q × Tile) : S i ⊆ O := by
    intro p hp
    change j p ∈ star L marks
    rw [j_apply]
    exact tile_in_star L marks (P.gap i.1) top_inside_star (P.width_le i.1)
      (P.gap_clear i.1) i.2 hp
  have c (i : Fin P.q × Tile) : IsCompact (S i) := isCompact_Icc
  have smoothU : ContDiffOn ℝ 1 u O := normalized_contDiffOn an W
  have rng (i : Fin P.q × Tile) (p : R2) (hp : p ∈ S i) : u p ∈ Icc (0:ℝ) 1 := by
    have size := (bound (j p) (inside i hp)).le
    have eq : W/2 = Real.pi^2/(2*Real.arcosh 7) := by dsimp [W]; ring
    exact normalized_mem_Icc Wpos (by rwa [eq])
  let good (v : (Fin P.q × Tile) → R2 → ℝ) : Prop :=
    (∀ i, ContDiffOn ℝ 1 (v i) O) ∧
      (∀ i : Fin P.q, Matches (P.gap i) (fun t => v (i,t))) ∧
      AngularGlue P (fun i t => v (i,t))
  have closed (v : (Fin P.q × Tile) → R2 → ℝ) (hv : good v) (e : ℝ) (he : 0 < e) :
      good (fun i => vary (v i) u e) :=
    ⟨fun i => vary_smooth he (hv.1 i) smoothU,
      fun i => matches_vary (P.gap i) (P.width_le i) (hv.2.1 i) (fun t p hp => rng (i,t) p hp) he,
      angularGlue_vary rep top_inside_star P hv.2.2 e⟩
  let flux := 2*Real.arcosh 7/Real.pi
  have pair_eq (v : (Fin P.q × Tile) → R2 → ℝ) (hv : good v) :
      (∑ i : Fin P.q × Tile, pairing (S i) (v i) u) = flux := by
    have one (i : Fin P.q × Tile) : pairing (S i) (v i) u =
        W⁻¹ * ∫ p in S i, paired φ (v i) p :=
      pairing_normalized_eq W (v i) (c i).measurableSet (fun p hp => an _ (inside i hp))
    simp_rw [one]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    change W⁻¹ * (∑ i : Fin P.q, gapPair φ (P.gap i) (fun t => v (i,t))) = flux
    rw [cyclic_flux an rep top_inside_star P (fun i t => v (i,t))
      (fun i t => hv.1 (i,t)) hv.2.1 hv.2.2]
    dsimp [flux,W]
    field_simp
  let test (i : Fin P.q × Tile) : R2 → ℝ := trial (P.gap i.1) i.2
  have init : good test :=
    ⟨fun i => (trial_contDiff (P.gap i.1) i.2).contDiffOn,
      fun i => trial_matches (P.gap i), trial_angularGlue P⟩
  have lower : flux ≤ ∑ i : Fin P.q × Tile, energy (S i) (test i) := by
    apply finite_box_energy_ge_flux Finset.univ S (fun _ => O)
      (fun i _ => c i) (fun _ _ => op) (fun i _ => inside i) u
      (fun _ _ => smoothU) good (fun v hv i _ => hv.1 i) closed flux ?_ test init
    intro v hv
    exact pair_eq v hv
  rw [Fintype.sum_prod_type] at lower
  change flux ≤ ∑ i : Fin P.q, ∑ t : Tile, energy (tile (P.gap i) t) (trial (P.gap i) t) at lower
  have tileExact (i : Fin P.q) := trial_energy_eq_trimmed (P.gap i) (P.width_le i)
  simp_rw [tileExact] at lower
  have upper : (∑ i : Fin P.q, trimmedEnergy (P.gap i).width) < flux :=
    total_trimmed_energy_lt_trace14_flux Finset.univ (fun i => (P.gap i).width)
      (fun i _ => (P.gap i).width_pos) P.width_sum (by simpa using cap)
  exact (not_lt_of_ge lower) upper

/-- Actual trace 14 is excluded for the original-size marks, given their
actual free word marking on the middle circle. This replaces the external
Dubinin-style analytic inequality at the corresponding branch. -/
theorem trace14_excluded_of_free_marking {marks : Finset ℂ}
    (marksCount : marks.card ≤ 7) (nonzeroMark : ∃ p ∈ marks, p ≠ (0:ℂ))
    (small : ∀ p ∈ marks, ‖p‖ ≤ Real.exp (-Real.log 39))
    (word : Word) (mag : (wordMatrix word).trace.natAbs = 14) (f : ℂ → ℂ)
    (an : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (complete : ∀ z ∈ Metric.ball (0:ℂ) 1, f z = 0 ∨ f z = 1 → z ∈ marks)
    (y : ℝ) (hy : 1 ≤ y) (H : C(I × I, PuncturedPlane))
    (start : ∀ u, H (0,u) = wordLoop y hy word u)
    (finish : ∀ u, H (1,u) = imageLoop ((by norm_num : (0:ℝ) < 183/50).trans log_thirtyNine_lower)
      (pullback small f an complete) (pullback_shift small f an complete) u)
    (closed : ∀ t, H (t,0) = H (t,1)) : False := by
  have hL : 0 < Real.log 39 := (by norm_num : (0:ℝ) < 183/50).trans log_thirtyNine_lower
  obtain ⟨φ,φan,φbound,φrepeat⟩ := exists_holomorphic_trace14_star_coordinate hL
    small word mag f an complete y hy H start finish closed
  let P := makePartition marks nonzeroMark
  exact no_trace14_star_lift P (P.card_bound.trans marksCount) φ φan φbound φrepeat

end

end KiwiLean.R400.RadialStarTraceFourteen
