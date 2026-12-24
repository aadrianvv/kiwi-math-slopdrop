import KiwiLean.P9a.AxisTransition
import KiwiLean.P9a.AxisTangency

/-! A group of visible vertices is in a translate of a single, slightly
enlarged oval. The factor 1 + 1/D avoids an exponential volume loss. -/
namespace KiwiLean.P9a.Geometry
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} {v u n m y p : E} {s D R : ℝ}

def focus (p u m : E) (r : ℝ) : E := p + (⟪m,u-p⟫ - r) • m

private theorem to_focus (hm : ‖m‖ = 1) (p u v : E)
    {a : ℝ} (ha : 0 < a) (r : ℝ) :
    focus p u m r + stretch m a (stretch m 0 (v-p) + ((⟪m,v-u⟫+r)/a) • m) = v := by
  rw [map_add, stretch_mul hm, mul_zero, map_smul,
    show stretch m a m = a • m from by
      rw [stretch_apply, real_inner_self_eq_norm_sq, hm, one_pow, one_mul, sub_smul, one_smul]
      abel,
    smul_smul, div_mul_cancel₀ _ ha.ne', focus, stretch_apply,
    inner_sub_right, inner_sub_right, inner_sub_right]
  module

private theorem norm_to_focus (hm : ‖m‖ = 1) (hD : 0 < D) (hs : 0 < s) (hR : 0 < R)
    (ht : ‖v-p‖ ≤ s) (hh : -(2*s^2/R) ≤ ⟪m,v-u⟫ ∧ ⟪m,v-u⟫ ≤ 0) :
    ‖stretch m 0 (v-p) + ((⟪m,v-u⟫ + s^2/R) / aspect D R s) • m‖ ≤ (1+1/D)*s := by
  have ha : 0 < aspect D R s := by unfold aspect; positivity
  have hb : |⟪m,v-u⟫ + s^2/R| ≤ s^2/R := by
    rw [abs_le]
    rw [mul_div_assoc] at hh
    constructor <;> linarith [hh.1, hh.2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hm, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos ha]
  have hv : ‖stretch m 0 (v-p)‖ ≤ s :=
    (stretch_bound hm (le_refl 1) (by norm_num : |(0:ℝ)| ≤ 1) _).trans
      ((one_mul _).le.trans ht)
  refine (add_le_add hv (div_le_div_of_nonneg_right hb ha.le)).trans_eq ?_
  unfold aspect
  field_simp

theorem cap_localization (hD : 0 < D) (hs : 0 < s) (hR : 0 < R)
    (hp : p ∈ P) (hy : ∀ w ∈ P, ⟪y-p,w-p⟫ ≤ 0)
    (hv : Supports P v n) (hu : Supports P u m)
    (hb : y ∈ capBall v n R s) (hc : y ∈ capBall u m R s) :
    v ∈ oval m (aspect D R s) (focus p u m (s^2/R)) ((1+1/D)*s) :=
  mem_oval.mpr ⟨_, norm_to_focus hu.2.1 hD hs hR (tangent_bound hR hp hy hv hb)
    (normal_bound hR hv hu hb hc), to_focus hu.2.1 p u v (by unfold aspect; positivity) _⟩

#print axioms cap_localization
end
end KiwiLean.P9a.Geometry
