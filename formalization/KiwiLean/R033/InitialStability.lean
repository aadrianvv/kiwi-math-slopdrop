import KiwiLean.R033.InitialAverage

/-! Sensitivity of a conditional mean to errors in the acceptance event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem initialAverage_stability (W : Measure (DyadicWorld F)) [IsFiniteMeasure W]
    (f : InitialObservable F) {B D : Set (DyadicWorld F)} (mb : MeasurableSet B)
    (md : MeasurableSet D) :
    W.real B * |initialAverage W f B - initialAverage W f D| ≤ W.real (B ∆ D) := by
  let a := initialAverage W f D
  let u := fun z => f.read z - a
  have iu : Integrable u W := (f.integrable W).sub (integrable_const a)
  have read (T : Set (DyadicWorld F)) (mt : MeasurableSet T) :
      (∫ x, T.indicator u x ∂W) = W.real T * (initialAverage W f T - a) := by
    rw [integral_indicator mt,mul_sub,initialAverage_mul]
    unfold u
    rw [integral_sub (f.integrable _) (integrable_const _),setIntegral_const,smul_eq_mul]
  have eq : W.real B * |initialAverage W f B - a| =
      |∫ z, B.indicator u z - D.indicator u z ∂W| := by
    rw [integral_sub (iu.indicator mb) (iu.indicator md),read B mb,read D md,
      show initialAverage W f D = a from rfl,sub_self,mul_zero,sub_zero,abs_mul,
      abs_of_nonneg measureReal_nonneg]
  rw [eq,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_indicator_one (mb.symmDiff md)]
  apply integral_mono ((iu.indicator mb).sub (iu.indicator md)).norm
    ((integrable_const _).indicator (mb.symmDiff md))
  intro z
  have ha : a ∈ Icc 0 1 := initialAverage_mem W f D
  have b : |u z| ≤ 1 := abs_le.mpr ⟨by unfold u; linarith [(f.bounds z).1,ha.2],
    by unfold u; linarith [(f.bounds z).2,ha.1]⟩
  by_cases hb : z ∈ B <;> by_cases hd : z ∈ D <;>
    simp [hb,hd,mem_symmDiff,Real.norm_eq_abs] <;> exact b

def InitialMark.average {K : ℕ} {D : Set (DyadicWorld F)} (md : InitialMark F K D)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W] (f : InitialObservable F) (k : ℕ) :
    InitialObservable F where
  read := fun z => initialAverage W f (initialSection k D z)
  length := K
  meas := initialAverage_meas W f k md.1
  bounds := fun _ => initialAverage_mem W f _
  same := fun z y eq => by
    have e : initialSection k D z = initialSection k D y := by
      ext x
      exact md.2 _ _ fun i hi => by simp [initialReplace,eq i hi]
    rw [e]

#print axioms initialAverage_stability
end KiwiLean.R033
