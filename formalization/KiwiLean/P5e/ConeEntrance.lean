import KiwiLean.P5e.ConeIdentify
import KiwiLean.P5e.ConeSmall

/-! Compact wedge entrance with the sharp two-thirds radial exponent. -/
namespace KiwiLean.P5e.Wedge
open MeasureTheory ProbabilityTheory KiwiLean.P5d Pieces Restart Real
open scoped NNReal ENNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece}

theorem compact_entrance (H : BrownianMesh X μ B)
    (h : (B : Measure Piece).map (endpoint axes) = planar 1) :
    ∃ a > 0, ∃ c > 0, ∀ R : ℝ, 1 ≤ R →
      c / R^p ≤ (Law B).real {x | hit (near a R) x < entrance x} := by
  obtain ⟨a,ha,hm⟩ := landing_margin
  refine ⟨2*a,by positivity,(1/2:ℝ)^p/8,by positivity,?_⟩
  intro R hR
  have hr : 0 < R := by linarith
  have hd : 0 < 4*R := by positivity
  let s := 2/(4*R)
  have hs : 0 < s := by unfold s; positivity
  have hu : s < 1 := (div_lt_one hd).mpr (by linarith)
  obtain ⟨T,ht,hT⟩ := endpoint_spread H h (by positivity : 0 < s^p/8)
    (by positivity : 0 < 2*R+‖axes 1‖)
  let Z := windowTrack T (4*R)
  have hl : s^p/4 ≤ (Law B).real {x | Lands (Z x)} +
      (Law B).real {x | ‖Z x 1‖ ≤ 1/2} :=
    landing_lower (slope T (4*R)) hs hu (observe_cont T) (observe_mesh H h ht)
  have h₁ : (Law B).real {x | Lands (Z x)} ≤
      (Law B).real {x | hit (near (2*a) R) x < entrance x} := by
    refine ae_bound ?_
    filter_upwards [starts B] with x hx
    exact reached ht hr hm hx
  have h₂ : (Law B).real {x | ‖Z x 1‖ ≤ 1/2} ≤ (Law B).real {x | ‖axes (x T)‖ ≤ 2*R+‖axes 1‖} := by
    refine ae_bound ?_
    filter_upwards [starts B] with x hx
    intro hy
    change ‖windowTrack T (4*R) x ((1:↥unitInterval):ℝ)‖ ≤ 1/2 at hy
    rw [identify ht hd hx 1,time_one,mul_one] at hy
    have hg := (norm_encode hd (x T)).trans (mul_le_mul_of_nonneg_left hy hd.le)
    rw [map_sub] at hg
    change ‖axes (x T)‖ ≤ 2*R+‖axes 1‖
    exact (norm_le_norm_sub_add _ _).trans (add_le_add (by linarith only [hg]) le_rfl)
  have he : (1/2:ℝ)^p/8 / R^p = s^p/8 := by
    rw [show s = (1/2)/R by unfold s; ring,Real.div_rpow (by norm_num) hr.le]
    ring
  rw [he]
  linarith only [hl,h₁,h₂,hT]

#print axioms compact_entrance
end
end KiwiLean.P5e.Wedge