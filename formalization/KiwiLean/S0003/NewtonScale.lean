import KiwiLean.S0003.NewtonPairLaw

/-! Scale invariance for the singular Newtonian energy. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

variable {d : ℕ} {r : ℝ}

lemma scale_weight (hd : 3 ≤ d) (rp : 0 < r) (x y : Space d) :
    ENNReal.ofReal (r^(d-2)) * weight (r • x) (r • y) = weight x y := by
  have E : 2-(d:ℝ) = -((d-2:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ d)]
    push_cast
    ring
  unfold weight
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos rp,ENNReal.ofReal_mul rp.le,
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ← mul_assoc,E,ENNReal.rpow_neg,ENNReal.rpow_natCast,← ENNReal.ofReal_pow rp.le,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (pow_pos rp _)).ne'
      ENNReal.ofReal_ne_top,one_mul]

lemma scale_energy (hd : 3 ≤ d) (rp : 0 < r) (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    ENNReal.ofReal (r^(d-2)) * energy (μ.map (fun x => r • x)) = energy μ := by
  let f := fun x : Space d => r • x
  have m : Measurable f := by unfold f; fun_prop
  let K := μ.map f
  have L (x : Space d) : Measurable (weight x) :=
    (weight_cont (d := d)).measurable.comp
      (f := fun z => (x,z)) (measurable_const.prodMk measurable_id)
  have H : Measurable (fun z => ∫⁻ y, weight z y ∂K) :=
    (weight_cont (d := d)).measurable.lintegral_prod_right
  unfold energy interaction
  rw [lintegral_map H m,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
  change ENNReal.ofReal (r^(d-2)) * (∫⁻ y, weight (f x) y ∂μ.map f) = _
  rw [lintegral_map (L _) m,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr_ae (Eventually.of_forall (scale_weight hd rp x))

lemma dist_scale (rp : 0 < r) (x y : Space d) :
    dist (r⁻¹ • x) (r⁻¹ • y) = dist x y / r := by
  rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos
    (inv_pos.mpr rp),inv_mul_eq_div]

lemma scaled_ball (rp : 0 < r) {x z : Space d}
    (h : x ∈ Metric.closedBall (r⁻¹ • z) 1) :
    r • x ∈ Metric.closedBall z r := by
  have H := (dist_scale rp (r • x) z).symm
  rw [inv_smul_smul₀ rp.ne'] at H
  exact Metric.mem_closedBall.mpr ((div_le_one rp).mp (H.le.trans (Metric.mem_closedBall.mp h)))

lemma scaled_inside (rp : 0 < r) (x y : Space d) :
    ∀ᵐ w ∂(pairLaw (r⁻¹ • x) (r⁻¹ • y)).map (fun z => r • z),
      w ∈ Metric.closedBall x r ∪ Metric.closedBall y r := by
  have m : Measurable (fun z : Space d => r • z) := by fun_prop
  apply (ae_map_iff (p := fun w => w ∈ Metric.closedBall x r ∪ Metric.closedBall y r) m.aemeasurable
    (Metric.isClosed_closedBall.measurableSet.union Metric.isClosed_closedBall.measurableSet)).mpr
  exact (pair_inside _ _).mono fun _ e => e.imp (scaled_ball rp) (scaled_ball rp)

end Newton
end KiwiLean.S0003
