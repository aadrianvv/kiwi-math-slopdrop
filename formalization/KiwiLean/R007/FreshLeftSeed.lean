import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-! An exact integration formula for the leftmost exponential in the compact
partition comparisons. Only the singleton i=1 must be decoupled from the
reference Gaussian. The rest law can already have been reweighted by any
event on its own coordinates; independence among those coordinates is not
needed. The consequence is dimension-free left-boundary control, not a law
for a partition conditioned on its integer size without the subsequent
lattice-density reweight. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.FreshSeed
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

theorem exp_seed_survival (x:ℝ) :
    (expMeasure 1) (Ici x) = ENNReal.ofReal (exp (-(max x 0))) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  let : NullSingletonClass (expMeasure 1) := by
    change NullSingletonClass (volume.withDensity (gammaPDF 1 1)); infer_instance
  have H := cdf_expMeasure_eq (r:=1) (by norm_num) x
  rw [cdf_eq_real,one_mul] at H
  have R := (congrArg ENNReal.toReal (measure_congr (μ:=expMeasure 1) (Iio_ae_eq_Iic (a:=x)))).trans H
  change (expMeasure 1).real (Iio x) = _ at R
  rw [←ofReal_measureReal (μ:=expMeasure 1) (s:=Ici x),←compl_Iio,probReal_compl_eq_one_sub measurableSet_Iio,R]
  by_cases hx : 0≤x
  · rw [ite_eq_left hx,max_eq_left hx];simp
  · rw [ite_eq_right hx,max_eq_right (not_le.mp hx).le];simp

theorem seed_weight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {B : Ω→ℝ} (m : Measurable B) :
    (μ.prod (expMeasure 1)) {z|B z.1≤z.2} =
      ∫⁻x,ENNReal.ofReal (exp (-(max (B x) 0))) ∂μ := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  have mb : MeasurableSet {z : Ω × ℝ | B z.1≤z.2} := measurableSet_le (m.comp measurable_fst) measurable_snd
  rw [Measure.prod_apply mb]
  exact lintegral_congr (fun x => exp_seed_survival (B x))

theorem all_cuts_one_threshold {ι:Type*} (s:Finset ι) (h:s.Nonempty)
    (a r:ι→ℝ) (x:ℝ) :
    (∀i∈s,a i≤x+r i) ↔ s.sup' h (fun i=>a i-r i)≤x := by
  rw [Finset.sup'_le_iff]
  constructor <;> intro H i hi
  · exact sub_le_iff_le_add.mpr (H i hi)
  · exact sub_le_iff_le_add.mp (H i hi)

theorem reserved_cuts_integral {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s:Finset ι) (h:s.Nonempty) (Y:ι→Ω→ℝ) (m:∀i∈s,Measurable (Y i)) :
    (μ.prod (expMeasure 1)) {z|∀i∈s,Y i z.1≤z.2} =
      ∫⁻x,ENNReal.ofReal (exp (-max ((s.sup' h Y) x) 0)) ∂μ := by
  have me := Finset.measurable_sup' h m
  have H := seed_weight μ me
  refine Eq.trans (congrArg (μ.prod (expMeasure 1)) ?_) H
  ext z
  change (∀i∈s,Y i z.1≤z.2) ↔ (s.sup' h Y) z.1≤z.2
  rw [Finset.sup'_apply,Finset.sup'_le_iff]

theorem seed_boundary_null {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {B : Ω→ℝ}
    (m : Measurable B) :
    (μ.prod (expMeasure 1)) {z | B z.1=z.2}=0 := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  let : NullSingletonClass (expMeasure 1) := by
    change NullSingletonClass (volume.withDensity (gammaPDF 1 1));infer_instance
  apply Measure.measure_prod_null_of_ae_null (measurableSet_eq_fun (m.comp measurable_fst) measurable_snd)
  apply ae_of_all
  intro x
  exact Set.Subsingleton.measure_zero (s:= Prod.mk x ⁻¹' {z | B z.1=z.2})
    (fun y hy z hz => (show B x=y from hy).symm.trans (show B x=z from hz)) _
#print axioms exp_seed_survival
#print axioms reserved_cuts_integral
#print axioms seed_boundary_null
end KiwiLean.R007.FreshSeed
