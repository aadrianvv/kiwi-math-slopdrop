import KiwiLean.R033.ExteriorCompletion

/-! A symmetric time interval split into two independent truncated
windows and one residual stationary noise. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

abbrev DoubleState := (C(ℝ,ℝ) × C(ℝ,ℝ)) × C(ℝ,ℝ)

def doubleRead (a : ℝ) (z : DoubleState) (t : ℝ) :=
  edge (-t) a * z.1.1 t + edge t (exp 0) * (z.1.2 (-t) + edge (-t) (exp 0) * z.2 (-t))

def doubleTest (a J : ℝ) : Set DoubleState :=
  {z | ∀ t ∈ Icc (-J) J, doubleRead a z t ≤ 0}

def joinPathLaw {K : ℝ → ℝ → ℝ} (Q : PathLaw K) : ProbabilityMeasure C(ℝ,ℝ) :=
  ⟨Q.μ.map Q.path,(Measure.isProbabilityMeasure_map_iff Q.path_meas.aemeasurable).mpr inferInstance⟩

def doubleLaw (G : PathLaw stationary) (P : ProbabilityMeasure C(ℝ,ℝ)) :
    ProbabilityMeasure DoubleState := (P.prod P).prod (joinPathLaw G)

theorem doubleRead_cont :
    Continuous (fun x : (ℝ × DoubleState) × ℝ => doubleRead x.1.1 x.1.2 x.2) := by
  unfold doubleRead edge
  fun_prop

theorem doubleTest_closed (a J : ℝ) : IsClosed (doubleTest a J) := by
  simp only [doubleTest,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by unfold doubleRead edge; fun_prop) continuous_const

theorem doubleTest_meas (a J : ℝ) : MeasurableSet (doubleTest a J) :=
  (doubleTest_closed ..).measurableSet

theorem joinPathLaw_preserving {K : ℝ → ℝ → ℝ} (Q : PathLaw K) :
    MeasurePreserving Q.path Q.μ (joinPathLaw Q : Measure C(ℝ,ℝ)) := ⟨Q.path_meas,rfl⟩

#print axioms doubleTest_closed
end KiwiLean.R033
