import KiwiLean.S0003.ShellInversion
import KiwiLean.S0003.NewtonLimit
import KiwiLean.S0003.ClusterGain

/-! The second shell has a definite angular portion farther from
the first center. It pays a strictly smaller interaction energy.
This works for all separations, including overlapping balls. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal
open Polar

variable {d : ℕ}

lemma gain_max (v θ : Direction d) : gain v θ ≤ 1/4 := by
  have H : ⟪θ.val,v.val⟫ ≤ 1 := by simpa using real_inner_le_norm θ.val v.val
  exact max_le (by norm_num) (by linarith)

lemma gain_charge (x : Space d) (v θ : Direction d) :
    0 ≤ 1 - min ‖x‖ 1 * gain v θ := by
  have m : 0 ≤ min ‖x‖ 1 := le_min (norm_nonneg _) zero_le_one
  have h := mul_le_mul_of_nonneg_left (gain_max v θ) m
  linarith [min_le_right ‖x‖ (1:ℝ)]

lemma shell_cap (hd : 3 ≤ d) {x : Space d} {v : Direction d}
    (e : x = ‖x‖ • v.val) (θ : Direction d) {a : ℝ} (ap : 0 < a) :
    shell a (x+θ.val) ≤ 1 - min ‖x‖ 1 * gain v θ := by
  rcases le_total ⟪θ.val,v.val⟫ (3/4) with h|h
  · rw [gain,max_eq_left (sub_nonpos.mpr h),mul_zero,sub_zero]
    exact shell_bound ap hd _
  have J := real_inner_le_norm θ.val (x+θ.val)
  rw [inner_add_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_mul,one_pow] at J
  have T : ⟪θ.val,x⟫ = ‖x‖ * ⟪θ.val,v.val⟫ :=
    (congrArg (fun y => ⟪θ.val,y⟫) e).trans (real_inner_smul_right _ _ _)
  let m := min ‖x‖ 1
  have m0 : 0 ≤ m := le_min (norm_nonneg _) zero_le_one
  have m1 : m ≤ 1 := min_le_right _ _
  have L : 1 + 3*m/4 ≤ ‖x+θ.val‖ := by
    linarith [mul_le_mul_of_nonneg_left h (norm_nonneg x),show m ≤ ‖x‖ from min_le_left _ _]
  have u : 1 ≤ ‖x+θ.val‖ := by linarith
  refine (shell_reciprocal ap hd u).trans ?_
  rw [div_le_iff₀ (zero_lt_one.trans_le u)]
  refine le_trans (b := (1-m/4)*(1+3*m/4)) ?_ ?_
  · nlinarith
  exact mul_le_mul (by linarith [mul_le_mul_of_nonneg_left (gain_max v θ) m0]) L
    (by linarith) (gain_charge x v θ)

def cross (x : Space d) :=
  ∫⁻ θ : Direction d, ∫⁻ φ : Direction d, weight (x+θ.val) φ.val ∂uniform d ∂uniform d

lemma cross_direction (hd : 3 ≤ d) {x : Space d} {v : Direction d}
    (e : x = ‖x‖ • v.val) :
    cross x ≤ ENNReal.ofReal (1 - min ‖x‖ 1 * ∫ θ, gain v θ ∂uniform d) := by
  let _ : NeZero d := ⟨by omega⟩
  have V : Continuous (gain v) := gain_cont.comp (continuous_const.prodMk continuous_id)
  have I : Integrable (gain v) (uniform d) :=
    integrableOn_univ.mp (V.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  have H : (∫ θ, 1 - min ‖x‖ 1 * gain v θ ∂uniform d) =
      1 - min ‖x‖ 1 * ∫ θ, gain v θ ∂uniform d := by
    rw [integral_sub (integrable_const _) (I.const_mul _),integral_const,
      integral_const_mul,probReal_univ,one_smul]
  rw [← H,ofReal_integral_eq_lintegral_ofReal (f := fun θ => 1 - min ‖x‖ 1 * gain v θ)
    ((integrable_const _).sub (I.const_mul _)) (Eventually.of_forall (gain_charge x v))]
  apply lintegral_mono
  intro θ
  apply (shell_limit hd (x+θ.val)).le.trans
  exact iSup_le fun n => ENNReal.ofReal_le_ofReal (shell_cap hd e θ (reg_pos n))

theorem cross_gain (hd : 3 ≤ d) :
    ∃ c ∈ Ioc (0:ℝ) (1/4), ∀ x : Space d,
      cross x ≤ ENNReal.ofReal (1 - min ‖x‖ 1 * c) := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨c,p,H⟩ := gain_uniform d
  refine ⟨min c (1/4),⟨lt_min p (by norm_num),min_le_right _ _⟩,?_⟩
  intro x
  obtain ⟨v,e⟩ := normalize_displacement x
  exact (cross_direction hd e).trans (ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (H v))
      (le_min (norm_nonneg _) zero_le_one))))

end Newton
end KiwiLean.S0003
