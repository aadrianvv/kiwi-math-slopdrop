import KiwiLean.S0006.CrossoverSlices
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact inverse radial moments in a transverse Euclidean ball. All even
moments in the scaled slope law reduce to these physical section integrals. -/
namespace KiwiLean.S0006.Quartic
open Filter MeasureTheory Real Set Metric
open scoped Topology
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

def radialCut (a : ℕ) (R v : ℝ) : ℝ := if v≤R then 1/v^a else 0

lemma radialCut_scalar {a d : ℕ} (h : a<d) (R : ℝ) :
    (fun v : ℝ => v^(d-1) • radialCut a R v) =ᵐ[volume.restrict (Ioi 0)]
      (Ioc 0 R).indicator (fun v : ℝ => v^(d-1-a)) := by
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with v hv
  change 0<v at hv
  by_cases hv' : v≤R
  · rw [indicator_of_mem (show v∈Ioc 0 R from ⟨hv,hv'⟩)]
    simp only [radialCut,ite_eq_left hv',smul_eq_mul,one_div]
    exact (pow_sub₀ v hv.ne' (by omega : a≤d-1)).symm
  · rw [indicator_of_notMem (show v∉Ioc 0 R by intro hh; exact hv' hh.2)]
    simp [radialCut,hv']

theorem radialCut_integrable (a : ℕ) (R : ℝ) (h : a<Module.finrank ℝ F) :
    Integrable (fun y : F => radialCut a R ‖y‖) := by
  rw [integrable_fun_norm_addHaar]
  apply (integrable_congr (radialCut_scalar h R)).2
  apply Integrable.integrableOn
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact ((continuous_id.pow _).integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem radialCut_integral (a : ℕ) (R : ℝ) (hR : 0≤R) (h : a<Module.finrank ℝ F) :
    ∫ y : F, radialCut a R ‖y‖ =
      (Module.finrank ℝ F : ℝ) * volume.real (ball (0:F) 1) *
        (R^(Module.finrank ℝ F-a) / ((Module.finrank ℝ F:ℝ)-a)) := by
  rw [integral_fun_norm_addHaar,integral_congr_ae (radialCut_scalar h R),
    integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc]
  rw [inter_eq_left.mpr Ioc_subset_Ioi_self,
    ←intervalIntegral.integral_of_le hR,integral_pow]
  let d := Module.finrank ℝ F
  have he : d-1-a+1 = d-a := by omega
  have he' : ((d-1-a : ℕ):ℝ)+1 = (d:ℝ)-a := by
    calc
      _ = ((d-1-a+1:ℕ):ℝ) := by norm_cast
      _ = ((d-a:ℕ):ℝ) := by rw [he]
      _ = _ := Nat.cast_sub (by omega)
  change _ • _ • ((R^(d-1-a+1) - 0^(d-1-a+1)) / ((d-1-a : ℕ)+1 : ℝ)) = _
  rw [zero_pow (by omega),sub_zero,he,he', nsmul_eq_mul,smul_eq_mul]
  ring

end
end KiwiLean.S0006.Quartic
