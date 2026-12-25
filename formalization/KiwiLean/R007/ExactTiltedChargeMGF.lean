import KiwiLean.R007.FixedSizeArrays
import KiwiLean.R007.GeometricArrays
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-! Exact common-temperature MGF identity for the full, actual pair of
geometric rows. The event may be any event whatsoever, but must be
the same physical set at both temperatures. No independent sign/area
law and no integrability assumption is hidden in the transfer. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Thermal
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal NNReal Classical

def norm (q q' : Tilt) (d : ℕ) (t a : ℝ) :=
  exp (t*((d:ℝ)^2-a)) * (sideFactor q d/sideFactor q' d)^2

theorem norm_pos (q q':Tilt) (d:ℕ) (t a:ℝ) : 0<norm q q' d t a :=
  mul_pos (exp_pos _) (sq_pos_of_pos (div_pos (sideFactor_pos _ _) (sideFactor_pos _ _)))

theorem mass_atom {q q' : Tilt} {t : ℝ} (h : (q':ℝ)=(q:ℝ)*exp t) {d : ℕ}
    (a : ℝ) (v : ArrayPair d) :
    exp (t*((sizeOfArrays d v:ℕ)-a))*(pairLaw q d).real {v}
       = norm q q' d t a*(pairLaw q' d).real {v} := by
  let m := arrayMass v.1+arrayMass v.2
  have E : (sizeOfArrays d v:ℝ)=(d:ℝ)^2+(m:ℝ) := by unfold sizeOfArrays m;push_cast;ring
  have T : exp (t*((sizeOfArrays d v:ℝ)-a))=exp (t*((d:ℝ)^2-a))*(exp t)^m := by
    rw [E,←exp_nat_mul,←exp_add];congr 1;ring
  rw [T,pairLaw_atom,pairLaw_atom]
  change _*(sideFactor q d ^2*(q:ℝ)^m) = _*(sideFactor q' d ^2*(q':ℝ)^m)
  rw [h,mul_pow]
  unfold norm
  field_simp [(sideFactor_pos q' d).ne']

theorem density {q q' : Tilt} {t : ℝ} (h : (q':ℝ)=(q:ℝ)*exp t) (d : ℕ) (a : ℝ) :
    (pairLaw q d).withDensity (fun v=>ENNReal.ofReal (exp (t*((sizeOfArrays d v:ℕ)-a)))) =
      ENNReal.ofReal (norm q q' d t a) • pairLaw q' d := by
  apply Measure.ext_of_singleton;intro v
  rw [withDensity_apply _ (measurableSet_singleton _),lintegral_singleton,Measure.smul_apply,smul_eq_mul]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_ofReal (norm_pos ..).le]
  simpa only [measureReal_def] using mass_atom h a v

theorem charged_event {q q' : Tilt} {t : ℝ} (h : (q':ℝ)=(q:ℝ)*exp t) (d : ℕ) (a : ℝ) (E : Set (ArrayPair d)) :
    (∫v in E,exp (t*((sizeOfArrays d v:ℕ)-a)) ∂pairLaw q d) =
      norm q q' d t a*(pairLaw q' d).real E := by
  have e:=congrArg (fun μ:Measure (ArrayPair d)=>μ E) (density h d a)
  rw [withDensity_apply _ (Set.to_countable E).measurableSet,Measure.smul_apply,smul_eq_mul] at e
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _=>(exp_pos _).le))
    (measurable_of_countable _).aestronglyMeasurable,e,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (norm_pos ..).le]
  rfl

theorem actual_conditional_mgf {q q' : Tilt} {t : ℝ} (h : (q':ℝ)=(q:ℝ)*exp t) (d : ℕ) (a : ℝ) (E : Set (ArrayPair d)) :
    (∫v in E,exp (t*((sizeOfArrays d v:ℕ)-a)) ∂pairLaw q d)/(pairLaw q d).real E =
      (∫v,exp (t*((sizeOfArrays d v:ℕ)-a)) ∂pairLaw q d) * ((pairLaw q' d).real E/(pairLaw q d).real E) := by
  have H := charged_event h d a univ
  simp only [Measure.restrict_univ,probReal_univ,mul_one] at H
  rw [charged_event h,H]
  ring

#print axioms density
#print axioms actual_conditional_mgf
end KiwiLean.R007.Switch.Thermal

