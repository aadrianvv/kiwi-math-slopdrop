import KiwiLean.R192.SphereVolumeComparison
import KiwiLean.R192.SpanningLineEquality
import KiwiLean.R192.CanonicalStrictOppositeMoments

/-! # Exact equality characterization for the spanning spherical model -/
namespace KiwiLean.R192.SphereStrictEquality
open MeasureTheory Module Set Matrix
open R192.SphereGaugeApproximation R192.SphereVolumeComparison R192.SphereVolumeLimit
open R192.CanonicalStrictOppositeMoments R192.StableMatrixPositive R192.StrictGeometricPair
open R192.PrintedVolumeBenchmark R192.CoordinateBallVolume R192.SpanningLineEquality R192.CommonCloudVolumeHandoff
open scoped ENNReal
noncomputable section
variable {n : ℕ} [Nonempty (Fin n)]

private theorem two_slots_of_not_covered {S : Set (Fin n → ℝ)}
    (h : ¬ CoveredByLines S n) : 2 ≤ n := by
  by_contra tooSmall
  have positive : 0 < n := by simpa using (Fintype.card_pos (α := Fin n))
  have hn : n = 1 := by omega
  subst n
  apply h
  refine ⟨{(⊤ : Submodule ℝ (Fin 1 → ℝ))}, by simp, ?_, ?_⟩
  · intro P hp
    rw [Finset.mem_singleton.mp hp, finrank_top]
    simp
  · intro x _
    exact ⟨⊤, Finset.mem_singleton_self _, by simp⟩

theorem sphereVolumeProduct_gt_of_not_covered
    (ν : Measure (Directions n)) [IsFiniteMeasure ν] {p : ℝ}
    (hp : 1 < p) (hp₂ : p < 2)
    (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤)
    (noCover : ¬ CoveredByLines (Subtype.val '' ν.support) n) :
    volume (coordinateUnitBall n p) * volume (coordinateUnitBall n (p / (p - 1))) <
      sphereVolumeProduct ν p := by
  have hn := two_slots_of_not_covered noCover
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
  have hβ : 1 / 2 < p / 2 := by linarith
  have hα : 0 < p / 2 := by linarith
  have hα₁ : p / 2 < 1 := by linarith
  have dc (i : Fin n) : Continuous (fun u : Directions n => u.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have nz (u : Directions n) : u.val ≠ 0 := by
    intro h
    have := norm_directionVector u
    simp [directionVector, h] at this
  have strict := canonical_opposite_moment_strict ν (by norm_num : (0 : ℝ) < 1 / 2)
    hβ hα₁ Subtype.val dc unitDirection_bounded span nz noCover i j hij
  have mom : ENNReal.ofReal (halfMomentConstant n (p / 2)) < canonicalHalfRatio ν (p / 2) := by
    rw [canonicalHalfRatio_eq_opposite_moments ν hα hα₁ span]
    exact strict
  exact sphereVolumeProduct_gt_coordinate_of_halfMoment ν hp hp₂ span mom

theorem sphereVolumeProduct_eq_iff_covered
    (ν : Measure (Directions n)) [IsFiniteMeasure ν] {p : ℝ}
    (hp : 1 < p) (hp₂ : p < 2)
    (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤) :
    sphereVolumeProduct ν p =
        volume (coordinateUnitBall n p) * volume (coordinateUnitBall n (p / (p - 1))) ↔
      CoveredByLines (Subtype.val '' ν.support) n := by
  constructor
  · intro he
    by_contra h
    exact (sphereVolumeProduct_gt_of_not_covered ν hp hp₂ span h).ne he.symm
  · intro cover
    rw [coordinate_unitBall_product hp]
    exact sphereBody_volume_equality_of_lines ν hp span cover

end
end KiwiLean.R192.SphereStrictEquality
