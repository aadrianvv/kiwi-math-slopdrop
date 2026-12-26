import KiwiLean.S0003.NewtonPairLaw
import KiwiLean.S0003.NewtonCross

/-! A probability supported on two closed equal balls, with a
strictly improved Newtonian energy for every nonzero separation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

variable {d : ℕ}

lemma mixture_bound {a b c d : ℝ≥0∞} {r : ℝ} (rn : 0 ≤ r)
    (A : a ≤ 1) (B : b ≤ ENNReal.ofReal r) (C : c ≤ ENNReal.ofReal r) (D : d ≤ 1) :
    (2:ℝ≥0∞)⁻¹ * (2⁻¹ * (a+b) + 2⁻¹ * (c+d)) ≤ ENNReal.ofReal ((1+r)/2) := by
  refine le_trans (mul_le_mul_right (add_le_add (mul_le_mul_right (add_le_add A B) _)
    (mul_le_mul_right (add_le_add C D) _)) _) (le_of_eq ?_)
  have h : ENNReal.ofReal (1/2) = 2⁻¹ := by
    rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have E : (1+r)/2 = (1/2)*(1/2*(1+r)+1/2*(r+1)) := by ring
  rw [E,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_add zero_le_one rn,ENNReal.ofReal_add rn zero_le_one,h,ENNReal.ofReal_one]

lemma inter_eq [NeZero d] (x y : Space d) :
    interaction (surfaceLaw x) (surfaceLaw y) = cross (x-y) := by
  unfold interaction
  rw [show surfaceLaw x = (uniform d).map (fun θ : Direction d => x+θ.val) from rfl,lintegral_map (surface_inner y) (shift_meas x)]
  unfold cross
  refine lintegral_congr_ae (Eventually.of_forall fun θ => ?_)
  have m : Measurable (weight (x+θ.val)) :=
    (weight_cont (d := d)).measurable.comp
      (f := fun z => (x+θ.val,z)) (measurable_const.prodMk measurable_id)
  change (∫⁻ w, weight (x+θ.val) w ∂surfaceLaw y) = _
  rw [show surfaceLaw y = (uniform d).map (fun θ : Direction d => y+θ.val) from rfl,lintegral_map m (shift_meas y)]
  refine lintegral_congr_ae (Eventually.of_forall fun φ => ?_)
  change weight (x+θ.val) (y+φ.val) = weight (x-y+θ.val) φ.val
  unfold weight
  rw [show x+θ.val-(y+φ.val) = x-y+θ.val-φ.val by abel]

theorem pair_energy_gain (hd : 3 ≤ d) :
    ∃ c ∈ Ioc (0:ℝ) (1/8), ∀ x y : Space d,
      energy (pairLaw x y) ≤ ENNReal.ofReal (1 - c * min (dist x y) 1) := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨c,⟨p,h⟩,H⟩ := cross_gain hd
  refine ⟨c/2,⟨by positivity,by linarith⟩,?_⟩
  intro x y
  have K : cross (0 : Space d) ≤ 1 := by simpa using H 0
  have B : 0 ≤ 1 - min ‖x-y‖ 1 * c := by
    linarith [mul_le_mul_of_nonneg_right (min_le_right ‖x-y‖ 1) p.le]
  have C := H (y-x)
  rw [norm_sub_rev] at C
  rw [energy_pair,inter_eq,inter_eq,inter_eq,inter_eq,sub_self,sub_self,dist_eq_norm]
  exact (mixture_bound B K (H _) C K).trans (le_of_eq (congrArg ENNReal.ofReal (by ring)))

end Newton
end KiwiLean.S0003
