import KiwiLean.R007.CapGridTimes
import KiwiLean.R007.CappedBarrierMarks
import KiwiLean.P4a.CausalMarkov
/-! Translating stationarity by precisely the left cap length identifies
our three absolute grids with the two marked sides of a hard middle. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
open scoped ENNReal

def capOnPath (L S D η e : ℝ) : Set (ℝ → State) :=
  {z | (leftRead (z (-L))∈Icc 0 e ∧ ∀q : ℚ,readout (z (grid L q-L))≤D*exp (-η*grid L q)) ∧
    (∀q : ℚ,readout (z (grid S q))≤0) ∧
    (rightRead (z (S+L))∈Icc 0 e ∧ ∀q : ℚ,readout (z (S+grid L q))≤D*exp (-η*(L-grid L q)))}

theorem measurable_cap_path (L S D η e : ℝ) : MeasurableSet (capOnPath L S D η e) := by
  have la : Measurable leftRead := by unfold leftRead;fun_prop
  have ra : Measurable rightRead := by unfold rightRead;fun_prop
  have mk (s b : ℚ → ℝ) : MeasurableSet {z : ℝ → State | ∀q : ℚ,readout (z (s q))≤b q} := by
    simp only [ofPred_forall];exact MeasurableSet.iInter fun q => measurableSet_le
      ((measurable_pi_apply (0:Fin 2)).comp (measurable_pi_apply (s q))) measurable_const
  exact (((la.comp (measurable_pi_apply (-L))) measurableSet_Icc).inter (mk _ _)).inter <|
    (mk _ _).inter (((ra.comp (measurable_pi_apply (S+L))) measurableSet_Icc).inter (mk _ _))

theorem shifted_cap_event {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {Z : ℝ→Ω→State}
    (hz : StationaryState Z Q) (L S D η e : ℝ) :
    Q.real {w | (∀i,readout (Z (capTime L S i) w)≤capThreshold L D η i) ∧
      leftRead (Z 0 w)∈Icc 0 e ∧ rightRead (Z (L+S+L) w)∈Icc 0 e} = Q.real (twoSoftCaps Z L D η e S) := by
  let E := capOnPath L S D η e
  have H := (hz L).measure_mem_eq (s:=E) (measurable_cap_path L S D η e)
  apply congrArg ENNReal.toReal
  refine Eq.trans ?_ H.symm
  apply congrArg Q
  ext w
  simp only [E,capOnPath,Set.mem_preimage,Set.mem_ofPred_eq,capTime,capThreshold,Sum.forall,
    Sum.elim_inl,Sum.elim_inr,add_neg_cancel,add_sub_cancel,add_sub_cancel_left,
    show ∀x:ℝ,L+(x-L)=x by intro x;ring,←add_assoc]
  tauto
#print axioms shifted_cap_event
end KiwiLean.R007.Gaussian
