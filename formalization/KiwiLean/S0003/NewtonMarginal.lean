import KiwiLean.S0003.NewtonSurfaceCost

/-! The correction evaluated at equilibrium is the angular mean
of the radial displacement plus the compensating constant. -/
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

def angularMean (h : Space d → ℝ) :=
  ∫ θ : Direction d, h θ.val ∂uniform d

lemma unit_correction (hd : 3 ≤ d) {h : Space d → ℝ} (C : Continuous h)
    {M : ℝ} (L : ∀ z, ‖z‖ = 1 → 0 ≤ M+h z) :
    cost (unitLaw d) (unitLaw d) (correction (displacement h) M) =
      ENNReal.ofReal (M + angularMean h) := by
  let _ : NeZero d := ⟨by omega⟩
  let g := fun x => ENNReal.ofReal ((M + h x)/2)
  have m : Measurable g := by unfold g; fun_prop
  let W := fun p : Space d × Space d => g p.1 * weight p.1 p.2
  have P : Measurable W := (m.comp measurable_fst).mul weight_cont.measurable
  have E : correction (displacement h) M =ᵐ[(unitLaw d).prod (unitLaw d)]
      fun p => W p + W p.swap := by
    filter_upwards [unit_off_diagonal hd,Measure.quasiMeasurePreserving_fst.ae (unit_norm d),
      Measure.quasiMeasurePreserving_snd.ae (unit_norm d)] with p e X Y
    have H := surface_correction e X Y h L
    change correction _ _ (p.1,p.2) = g p.1 * weight p.1 p.2 + g p.2 * weight p.2 p.1
    rw [show weight p.2 p.1 = weight p.1 p.2 from congrArg
      (fun a => ENNReal.ofReal a ^ (2-(d:ℝ))) (norm_sub_rev _ _)]
    exact H
  have U : (∫⁻ p, W p ∂(unitLaw d).prod (unitLaw d)) = ENNReal.ofReal ((M+angularMean h)/2) := by
    apply (unit_marginal hd m).trans
    unfold unitLaw surfaceLaw
    rw [lintegral_map m (shift_meas 0)]
    simp only [zero_add,g]
    have I : Integrable (fun θ : Direction d => h θ.val) (uniform d) :=
      integrableOn_univ.mp ((C.comp continuous_subtype_val).continuousOn.integrableOn_compact'
        isCompact_univ MeasurableSet.univ)
    have N (θ : Direction d) : 0 ≤ (M+h θ.val)/2 :=
      div_nonneg (L θ.val (by simp)) (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun θ : Direction d => (M+h θ.val)/2)
        (((integrable_const _).add I).div_const _) (Eventually.of_forall N),
      integral_div,integral_add (integrable_const _) I,integral_const,probReal_univ,one_smul]
    rfl
  unfold cost
  rw [lintegral_congr_ae E,lintegral_add_left P,lintegral_prod_swap W,U]
  rw [← two_mul,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
  ring_nf

end Newton
end KiwiLean.S0003
