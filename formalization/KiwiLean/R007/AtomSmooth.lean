import KiwiLean.R007.PaddedPhysicalIdentity
import KiwiLean.R007.TerminalArcs

/-! # Stability of an exact lattice atom under changes to the outside charge -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Filter Real Set
open KiwiLean.R404 (latticePhase norm_latticePhase)
open scoped ENNReal NNReal Classical Topology

theorem phase_lip (x y : ℕ) (θ : ℝ) :
    ‖latticePhase θ x - latticePhase θ y‖ ≤ |θ| * |(x:ℝ)-y| := by
  have he : latticePhase θ x - latticePhase θ y =
      (Complex.exp (Complex.I * (↑(θ*((x:ℝ)-y)):ℂ)) - 1) * latticePhase θ y := by
    rw [sub_mul,one_mul,latticePhase,latticePhase,←Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [he,norm_mul,norm_latticePhase,mul_one]
  simpa only [Real.norm_eq_abs,abs_mul] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x:=θ*((x:ℝ)-y))

def offsetPrice (μ : Measure ℕ) (n x : ℕ) := μ.real {k | k+x=n}

theorem offset_eq (μ : Measure ℕ) [IsProbabilityMeasure μ] (n x : ℕ) :
    offsetPrice μ n x = (sumChargeLaw μ (Measure.dirac x)).real {n} := by
  have h : sumChargeLaw μ (Measure.dirac x) = μ.map (fun k => k+x) := by
    unfold sumChargeLaw
    rw [Measure.prod_dirac,Measure.map_map (measurable_of_countable _)
      (measurable_of_countable _)]
    rfl
  rw [h,map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _)]
  rfl

theorem shifted_difference (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (x y n : ℕ) (θ : ℝ) :
    |(atomIntegrand (sumChargeLaw μ (Measure.dirac x)) n θ).re -
      (atomIntegrand (sumChargeLaw μ (Measure.dirac y)) n θ).re| ≤
      |θ| * |(x:ℝ)-y| * ‖chargeChar μ θ‖ := by
  rw [← Complex.sub_re,padded_atom,padded_atom,← mul_sub]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,atomIntegrand_norm,mul_comm]
  unfold chargeChar
  rw [integral_dirac,integral_dirac]
  exact mul_le_mul_of_nonneg_right (phase_lip x y θ) (norm_nonneg _)

def angularCost (μ : Measure ℕ) (s : ℝ) :=
  ∫ z in Ioc (-π*s) (π*s), |z| * ‖chargeChar μ (z/s)‖

theorem offset_difference (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n x y : ℕ) {s : ℝ} (hs : 0 < s) :
    (2*π)*(s^2 * |offsetPrice μ n x - offsetPrice μ n y|) ≤
      |(x:ℝ)-y| * angularCost μ s := by
  let F (k : ℕ) (z : ℝ) := (atomIntegrand (sumChargeLaw μ (Measure.dirac k)) n (z/s)).re
  let A := Ioc (-π*s) (π*s)
  have hi (k : ℕ) : IntegrableOn (F k) A :=
    (Complex.continuous_re.comp ((atomIntegrand_continuous ..).comp
      (continuous_id.div_const s))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc : Continuous (fun z : ℝ => ‖chargeChar μ (z/s)‖) := by
    simpa only [Function.comp_def,id_eq,atomIntegrand_norm,chargeChar] using
      ((atomIntegrand_continuous μ 0).comp (continuous_id.div_const s)).norm
  have hg : IntegrableOn (fun z : ℝ => |z| * ‖chargeChar μ (z/s)‖) A :=
    (continuous_abs.mul hc).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (k : ℕ) : (2*π)*(s*offsetPrice μ n k) = ∫ z in A, F k z := by
    rw [offset_eq]
    exact scaled_atom_integral _ _ hs
  rw [show (2*π)*(s^2 * |offsetPrice μ n x - offsetPrice μ n y|) =
      s * |(2*π)*(s*offsetPrice μ n x) - (2*π)*(s*offsetPrice μ n y)| by
        rw [← mul_sub,←mul_sub,abs_mul,abs_mul s,abs_of_pos hs,abs_of_pos (by positivity : 0 < 2*π)]
        ring,he x,he y,←integral_sub (hi x) (hi y),←Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hs.le).trans
  rw [←integral_const_mul,angularCost,←integral_const_mul]
  apply integral_mono (((hi x).sub (hi y)).norm.const_mul _) (hg.const_mul _)
  intro z
  have hz := shifted_difference μ x y n (z/s)
  rw [abs_div,abs_of_pos hs] at hz
  change s * ‖F x z - F y z‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hz hs.le).trans_eq (by field_simp)

#print axioms offset_difference
end KiwiLean.R007.BlockFourier
