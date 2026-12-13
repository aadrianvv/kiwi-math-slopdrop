import KiwiLean.P5e.ConeEntrance
import KiwiLean.P5e.ConeIteration
import KiwiLean.P5e.RestartLag

/-! The exact survival estimate from a single independent half-window,
the escape price, and dyadic contraction. -/
namespace KiwiLean.P5e.Wedge
open MeasureTheory ProbabilityTheory KiwiLean.P5d Pieces Restart Real
open scoped NNReal ENNReal
noncomputable section

def survival (B : ProbabilityMeasure Piece) (t : ℝ≥0) :=
  (Law B).real {x | (t:ℝ≥0∞) < entrance x}

theorem survival_le (B : ProbabilityMeasure Piece) (t : ℝ≥0) : survival B t ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece}
    (H : BrownianMesh X μ B)
    (h : (B : Measure Piece).map (endpoint axes) = planar 1)
include H h

theorem half_window {t : ℝ≥0} (ht : 0 < t) (ρ : ℝ) (hr : 2 < ρ * √(t:ℝ)) :
    survival B (2*t) ≤ 8 * (2/(ρ*√(t:ℝ)))^p +
      survival B t * (planar 1).real {z | ‖z‖ ≤ ρ} := by
  let L := ρ * √(t:ℝ)
  have hl : 0 < L := lt_trans (by norm_num) hr
  have hp : 0 < 2*t := by positivity
  have he : (Law B).real {x | Escapes (windowTrack (2*t) L x)} ≤ 8 * (2/L)^p :=
    escape_upper (slope (2*t) L) (by positivity) ((div_lt_one hl).mpr hr)
      (observe_cont _) (observe_mesh H h hp)
  unfold survival
  rw [← lag_increment H h ht ρ]
  refine le_trans (ae_bound ?_) ((measureReal_union_le _ _).trans (add_le_add he le_rfl))
  filter_upwards [starts B] with x hx
  intro hτ
  change ((2*t:ℝ≥0):ℝ≥0∞) < entrance x at hτ
  by_cases hw : Escapes (windowTrack (2*t) L x)
  · exact Or.inl hw
  have hh : t ≤ 2*t := by rw [two_mul]; exact le_add_of_nonneg_right ht.le
  have h₁ := survived hp hl hx hτ hw le_rfl
  have h₂ := survived hp hl hx hτ hw hh
  refine Or.inr ⟨lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hh) hτ,?_⟩
  rw [show x (2*t) - x t = (x (2*t)-1) - (x t-1) by abel,map_sub]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold L; ring))

theorem survival_bound : ∃ C > 0, ∀ t : ℝ≥0, 0 < t →
    (Law B).real {x | (t:ℝ≥0∞) < entrance x} ≤ C / (t:ℝ)^((1:ℝ)/3) := by
  obtain ⟨ρ,hρ,hm⟩ := small_ball (by norm_num : (0:ℝ) < 1/4)
  let K := 8 * (2/ρ)^p
  have hk : 0 ≤ K := by unfold K; positivity
  have hc : ∀ t : ℝ≥0, 0 < t →
      weight t * survival B (2*t) ≤ K + weight t * survival B t / 4 := by
    intro t ht
    have hh := weight_nonneg t
    have hs : 0 ≤ survival B t := measureReal_nonneg
    by_cases hr : 2 < ρ * √(t:ℝ)
    · have he := mul_le_mul_of_nonneg_left (half_window H h ht ρ hr) hh
      rw [mul_add,weight_cancel hρ ht] at he
      refine he.trans (add_le_add le_rfl ?_)
      linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg hh hs)]
    have hl : √(t:ℝ) ≤ 2/ρ := (le_div_iff₀ hρ).mpr (by rw [mul_comm]; exact le_of_not_gt hr)
    have hw : weight t ≤ (2/ρ)^p := by
      rw [weight_sqrt]
      exact Real.rpow_le_rpow (by positivity) hl p_pos.le
    refine (mul_le_of_le_one_right hh (survival_le B _)).trans ?_
    unfold K
    linarith only [hw,hh,mul_nonneg hh hs]
  refine ⟨4*K+1,by positivity,fun t ht ↦ ?_⟩
  have hp : 0 < (t:ℝ) := ht
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact iterate_weight hk (S := survival B) (fun _ ↦ measureReal_nonneg) (survival_le B) hc t

#print axioms survival_bound
end
end KiwiLean.P5e.Wedge