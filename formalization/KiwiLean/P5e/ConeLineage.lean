import KiwiLean.P5e.ConeTests
import KiwiLean.P5e.RegularLineage

/-! Regularity under fixed vertical compression. The uncompressed
oscillation estimate controls every compressed lineage. -/
namespace KiwiLean.P5e.Squash
open MeasureTheory ProbabilityTheory KiwiLean.P5d Pieces Real Filter
noncomputable section

variable {N d : ℕ} (m : ℕ) (A : VectorD d →L[ℝ] Plane)

def squashed := (shrink m).comp A

theorem mag_le_original (f : WalkPath d) : mag (squashed m A) f ≤ mag A f :=
  mag_le _ (mag_nonneg A f) (fun t ↦ (shrink_norm m _).trans (mag_point A f t))

theorem total_le_original (hn : 0 < N) (u : ℕ → Fin N) (f : WalkPath d) (n : ℕ) :
    totalMag (squashed m A) hn u f n ≤ totalMag A hn u f n := by
  induction n generalizing f u with
  | zero => exact mag_le_original m A f
  | succ n ih =>
    rw [totalMag,totalMag]
    exact add_le_add (mag_le_original m A f) (ih _ _)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}
    (H : BrownianMesh X μ B)
    (h : (B : Measure (WalkPath d)).map (endpoint A) = planar 1)
include H h

theorem regular :
    ∀ᶠ R : ℕ in atTop, ∃ (hr : 0 < R^2) (ε M : ℝ), 0 < ε ∧ 0 < M ∧
      ∀ᵐ f ∂(B : Measure (WalkPath d)), ∀ᶠ n in atTop, ∀ u : ℕ → Fin (R^2),
        10 * (exceptional (squashed m A) hr
          {g | badParent R ε (project (squashed m A) g)} M u f n).card ≤ n := by
  filter_upwards [parent_small m (projected_law A H h),eventually_ge_atTop 2] with R hh hr
  obtain ⟨ε,hε,hp⟩ := hh
  have hs : 4 ≤ R^2 := by nlinarith
  have hn : 0 < R^2 := by omega
  let S := {g | badParent R ε (project (squashed m A) g)}
  have hp' : (B : Measure (WalkPath d)).real S ≤ (1/(4*((R^2:ℕ):ℝ)))^20 := hp
  obtain ⟨K,hK,hw⟩ := uniform_oscillation A H hn hs h
  refine ⟨hn,ε,20*K,hε,by positivity,?_⟩
  filter_upwards [H.start,uniform_failures H hn S hp',hw] with f hf hu hw'
  filter_upwards [hu,hw'] with n he ht
  intro u
  have ha := admits_of_failures H hn S f hf he
  have h₁ := weighted_depths (squashed m A) hn S (20*K) (by positivity) f u ha
  have h₂ : (20:ℝ)*((n/20:ℕ):ℝ) ≤ n := by
    exact_mod_cast (show 20*(n/20) ≤ n by omega)
  suffices hh : 10*((exceptional (squashed m A) hn S (20*K) u f n).card:ℝ) ≤ n by
    exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < K by positivity)
  linarith only [h₁,(total_le_original m A hn u f n).trans (ht u),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) K)]

#print axioms regular
end
end KiwiLean.P5e.Squash