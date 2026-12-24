import KiwiLean.R411.QuarterStationary
import KiwiLean.R411.QuarterFractional

/-! # A comparison for n ≥ 100, 4 ≤ k ≤ 30, k ≤ n/4 -/
namespace KiwiLean.R411
open Set Real
open Spline (sigma D)

variable {n k : ℕ} {L τ : ℝ}

namespace Quarter

set_option maxHeartbeats 1000000 in
private theorem scale_checks :
    ∀ i : Fin 31, 4 ≤ i.val → (3 / (2*i.val+1) : ℚ)^2 < smallScale i.val ^ 2 * i.val := by
  decide +kernel

theorem test (hn : 100 ≤ n) (hl : 4 ≤ k) (hm : k ≤ 30) (hu : 4*k ≤ n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ 3 / ((2*k+1:ℕ):ℝ) < |iteratedDeriv k f 0| / D n k := by
  obtain ⟨f,hf,he⟩ := second_test_theorem (n := n) (k := k) (z := 0.1)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  rw [Spline.chebyshev_endpoint (by omega : 0 < n) (by omega : k ≤ n)] at he
  refine ⟨f,hf,lt_of_lt_of_le ?_ ((small_fractional_bound hn hu (by omega)).trans he)⟩
  have := smallScale_pos k
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have he' := scale_checks ⟨k,by omega⟩ hl
  dsimp only at he'
  have h := (Rat.cast_lt (K := ℝ)).mpr he'
  push_cast at h ⊢
  exact h

theorem endpoint (hn : 100 ≤ n) (hl : 4 ≤ k) (hm : k ≤ 30) (hu : 4*k ≤ n) (hL : 2 ≤ L) :
    EndpointDominates n k L := by
  intro F hf
  obtain ⟨G,d,hg,hd,hp,hbound⟩ := left_peak (k := k) (by omega) (by linarith) hf
  rcases hd.1.eq_or_lt with h|h
  · exact ⟨G,hg,by rwa [←h] at hbound⟩
  have hz := peak_stationary (by omega) hg ⟨h,by linarith [hd.2]⟩ hp
  have low := stationary_low hn (by omega) hu hL h hd.2 hg hz
  obtain ⟨f,hf',ht⟩ := test hn hl hm hu
  have hD : 0 < D n k := by unfold D; positivity
  have hh := (div_lt_div_iff_of_pos_right hD).mp (low.trans_lt ht)
  exact ⟨f,hf'.restrict L,fun x hx => (hbound x hx).trans hh.le⟩

end Quarter

theorem karlin_quarter (hn : 100 ≤ n) (hl : 4 ≤ k) (hm : k ≤ 30) (hu : 4*k ≤ n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  rcases le_total (sigma n) τ with h|h
  · obtain ⟨s,hs,he⟩ := stretch_exists (by omega) h
    exact karlin_of_dominates (by omega) hs he (Quarter.endpoint hn hl hm hu (by linarith))
  exact Quarter.below_cap hn (by omega) hu hτ h

#print axioms karlin_quarter
end KiwiLean.R411
