import KiwiLean.S0003.ShellBarrier
import KiwiLean.S0003.NewtonPairLaw

/-! Newton's shell theorem in the open unit ball, obtained by
letting the regularization tend to zero in the radial barrier.
The upper bound holds up to and beyond the sphere. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

variable {d : ℕ} (hd : 3 ≤ d)

lemma surface_potential (z x : Space d) :
    (∫⁻ y, weight x y ∂surfaceLaw z) =
      ∫⁻ θ : Direction d, weight (x-z) θ.val ∂uniform d := by
  have H : Measurable (weight x) :=
    (weight_cont (d := d)).measurable.comp
      (f := fun y => (x,y)) (measurable_const.prodMk measurable_id)
  unfold surfaceLaw
  rw [lintegral_map H (shift_meas z)]
  refine lintegral_congr_ae (Eventually.of_forall fun θ => ?_)
  change weight x (z+θ.val) = weight (x-z) θ.val
  unfold weight
  rw [← sub_sub]

include hd

lemma surface_le (z x : Space d) : (∫⁻ y, weight x y ∂surfaceLaw z) ≤ 1 := by
  let _ : NeZero d := ⟨by omega⟩
  rw [surface_potential,shell_limit hd]
  exact iSup_le fun n => ENNReal.ofReal_le_one.mpr (shell_bound (reg_pos n) hd _)

theorem shell_theorem (z x : Space d) (e : dist x z < 1) :
    (∫⁻ y, weight x y ∂surfaceLaw z) = 1 := by
  let _ : NeZero d := ⟨by omega⟩
  refine le_antisymm (surface_le hd z x) ?_
  rw [surface_potential,shell_limit hd]
  rw [dist_eq_norm] at e
  let R := ‖x-z‖
  have L : Tendsto reg atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have T : Tendsto (fun n => ENNReal.ofReal
      ((1+reg n)^power d - (lapCoeff d R * reg n) * R^2)) atTop (𝓝 1) := by
    have H := ((L.const_add 1).rpow_const (p := power d) (Or.inl (by norm_num))).sub
      ((L.const_mul (lapCoeff d R)).mul_const (R^2))
    simpa using ENNReal.tendsto_ofReal H
  exact le_of_tendsto T (Eventually.of_forall fun n => le_iSup_of_le n
    (ENNReal.ofReal_le_ofReal (shell_interior hd (reg_pos n) e (x-z) rfl)))

lemma surface_energy_le (z : Space d) : energy (surfaceLaw z) ≤ 1 := by
  let _ : NeZero d := ⟨by omega⟩
  unfold energy interaction
  refine le_trans (lintegral_mono (g := fun _ => 1) fun x => surface_le hd z x) ?_
  simp

lemma surface_interaction (z : Space d) (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (e : ∀ᵐ w ∂μ, dist w z < 1) : interaction μ (surfaceLaw z) = 1 := by
  unfold interaction
  rw [lintegral_congr_ae (g := fun _ => 1) (e.mono (fun x hx => shell_theorem hd z x hx))]
  simp

end Newton
end KiwiLean.S0003
