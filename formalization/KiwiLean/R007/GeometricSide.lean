import KiwiLean.R007.PartitionShapes
import KiwiLean.R007.SideWeights
import KiwiLean.R007.FiberMeasure
/-! The actual untruncated Boltzmann distribution. The side has its true
summable square/wing-product weights; every area-n configuration has
exactly q^n/Z mass, and conditioning on n is the uniform partition law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
def atSide (q:Tilt)(d:ℕ):Measure DurfeeCode := (pairLaw q d).map (DurfeeCode.mk d)
def boltzWeight (q:Tilt):Measure DurfeeCode :=
  Measure.sum (fun d=>ENNReal.ofReal (sideWeight q d) • atSide q d)
def boltzLaw (q:Tilt):Measure DurfeeCode := (ENNReal.ofReal (normalizer q))⁻¹ • boltzWeight q
theorem atSide_prob (q:Tilt)(d:ℕ):atSide q d univ=1 := by
  rw [atSide,Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
  simp
theorem boltzWeight_total (q:Tilt):boltzWeight q univ=ENNReal.ofReal (normalizer q) := by
  rw [boltzWeight,Measure.sum_apply _ MeasurableSet.univ,normalizer,
    ENNReal.ofReal_tsum_of_nonneg (fun d=>(sideWeight_pos q d).le) (sideWeight_summable q)]
  simp [Measure.smul_apply,atSide_prob]
instance (q:Tilt):IsProbabilityMeasure (boltzLaw q) where
  measure_univ := by
    rw [boltzLaw,Measure.smul_apply,smul_eq_mul,boltzWeight_total,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (normalizer_pos q)) ENNReal.ofReal_ne_top]
theorem boltzWeight_slice (q:Tilt)(d:ℕ)(s:Set DurfeeCode)
    (hs:∀u∈s,u.d=d):
    boltzWeight q s=ENNReal.ofReal (sideWeight q d)*atSide q d s := by
  rw [boltzWeight,Measure.sum_apply _ MeasurableSet.of_discrete,tsum_eq_single d,
    Measure.smul_apply,smul_eq_mul]
  intro e ne
  have E:DurfeeCode.mk e ⁻¹' s=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x h
    exact ne (hs ⟨e,x⟩ h)
  rw [Measure.smul_apply,atSide,Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    E,measure_empty,smul_zero]
theorem boltz_side (q:Tilt)(d:ℕ):
    boltzLaw q {u|u.d=d} = (ENNReal.ofReal (normalizer q))⁻¹* ENNReal.ofReal (sideWeight q d) := by
  rw [boltzLaw,Measure.smul_apply,smul_eq_mul,boltzWeight_slice q d {u : DurfeeCode | u.d=d} (fun _ h=>h),
    atSide,Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  simp
theorem boltz_singleton (q:Tilt)(u:DurfeeCode):boltzLaw q {u} =
    (ENNReal.ofReal (normalizer q))⁻¹*ENNReal.ofReal ((q:ℝ)^u.area) := by
  obtain ⟨d,v⟩:=u
  have singleton:DurfeeCode.mk d ⁻¹' {DurfeeCode.mk d v}={v}:=by
    ext x; exact (code_mk_injective d).eq_iff
  rw [boltzLaw,Measure.smul_apply,smul_eq_mul,boltzWeight_slice q d _ (by simp),
    atSide,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    singleton]
  · have e:pairLaw q d {v}=ENNReal.ofReal ((sideFactor q d)^2*(q:ℝ)^(arrayMass v.1+arrayMass v.2)):=by
      rw [←pairLaw_atom]; simp
    rw [e,←ENNReal.ofReal_mul (sideWeight_pos q d).le]
    congr 2
    have H:=sideFactor_pos q d
    change (q:ℝ)^(d^2)/(sideFactor q d)^2*((sideFactor q d)^2*(q:ℝ)^(arrayMass v.1+arrayMass v.2))=
      (q:ℝ)^(d^2+arrayMass v.1+arrayMass v.2)
    rw [Nat.add_assoc,pow_add]
    field_simp
    simp only [pow_add,mul_assoc]
theorem boltz_conditioned_size (q:Tilt)(n:ℕ):
    cond (boltzLaw q) (atArea n)=uniformOn (atArea n) := by
  let c:ℝ≥0∞:=(ENNReal.ofReal (normalizer q))⁻¹*ENNReal.ofReal ((q:ℝ)^n)
  have hz:ENNReal.ofReal (normalizer q)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (normalizer_pos q)
  have c0:c≠0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos q.property.1 _))
  have ct:c≠⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hz) ENNReal.ofReal_ne_top
  apply cond_constant_atoms _ _ (finite_atArea n) c c0 ct
  intro u hu
  rw [boltz_singleton,show u.area=n from hu]
#print axioms boltz_side
#print axioms boltz_singleton
#print axioms boltz_conditioned_size
end KiwiLean.R007