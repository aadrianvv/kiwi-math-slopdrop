import KiwiLean.R007.ShiftedCapEvent
import KiwiLean.R007.MarkedFuture
/-! Identifying the actual pinned causal law including arbitrary endpoint
position marks. The two marks are shifted with their *own* physical ends,
not anchored to a middle observation or decorrelated by assumption. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Moving
open scoped ENNReal

def pastPositionMark {ι:Type} (l:ι→Iic (0:ℝ)) (A:Set (ι→ℝ)) : Set (Prior State):=
  (fun z i=>readout (z (l i))) ⁻¹' A

def futurePositionMark {κ:Type} (B:Set (κ→ℝ)) : Set (κ→State):=
  (fun z j=>readout (z j)) ⁻¹' B

theorem past_position_mark_meas {ι:Type} (l:ι→Iic (0:ℝ)) {A:Set (ι→ℝ)} (m:MeasurableSet A):
    MeasurableSet (pastPositionMark l A):=
  (Measurable.of_eval (fun i=>(measurable_pi_apply (0:Fin 2)).comp (measurable_pi_apply (l i)))) m

theorem future_position_mark_meas {κ:Type} {B:Set (κ→ℝ)} (m:MeasurableSet B):
    MeasurableSet (futurePositionMark B):=
  (Measurable.of_eval (fun j=>(measurable_pi_apply (0:Fin 2)).comp (measurable_pi_apply j))) m

theorem shifted_marked_cap_event {Ω ι κ:Type} [MeasurableSpace Ω] {Q:Measure Ω} {Z:ℝ→Ω→State}
    (hz:StationaryState Z Q) (L S D η e:ℝ) (l:ι→Iic (0:ℝ)) (r:κ→ℝ)
    (A:Set (ι→ℝ)) (B:Set (κ→ℝ)) (ma:MeasurableSet A) (mb:MeasurableSet B):
    Q.real {w|((∀i,readout (Z (capTime L S i) w)≤capThreshold L D η i) ∧
      (fun i=>readout (Z (L+(l i:ℝ)) w))∈A ∧ (fun j=>readout (Z (L+(S+r j)) w))∈B) ∧
        leftRead (Z 0 w)∈Icc 0 e ∧ rightRead (Z (L+S+L) w)∈Icc 0 e}=
    Q.real ((twoSoftCaps Z L D η e S∩prior Z 0 ⁻¹' pastPositionMark l A)∩afterMark Z r S (futurePositionMark B)):=by
  let LA:=(fun z:ℝ→State=>fun i=>readout (z (l i))) ⁻¹' A
  let RB:=(fun z:ℝ→State=>fun j=>readout (z (S+r j))) ⁻¹' B
  have mLA:MeasurableSet LA:=(Measurable.of_eval (fun i=>(measurable_pi_apply (0:Fin 2)).comp
    (measurable_pi_apply ((l i:ℝ))))) ma
  have mRB:MeasurableSet RB:=(Measurable.of_eval (fun j=>(measurable_pi_apply (0:Fin 2)).comp
    (measurable_pi_apply (S+r j)))) mb
  let E:=(capOnPath L S D η e∩LA)∩RB
  have h:=(hz L).measure_mem_eq (s:=E) (((measurable_cap_path L S D η e).inter mLA).inter mRB)
  apply congrArg ENNReal.toReal
  calc
    _ = Q ((fun w t=>Z (L+t) w) ⁻¹' E) := by
      apply congrArg Q;ext w
      simp only [E,LA,RB,capOnPath,mem_preimage,mem_inter_iff,mem_ofPred_eq,capTime,capThreshold,Sum.forall,
        Sum.elim_inl,Sum.elim_inr,add_neg_cancel,show ∀x:ℝ,L+(x-L)=x by intro x;ring,←add_assoc]
      tauto
    _ = Q ((fun w t=>Z t w) ⁻¹' E) := h.symm
    _ = _ := by
      apply congrArg Q;ext w
      simp only [E,LA,RB,capOnPath,mem_preimage,mem_inter_iff,mem_ofPred_eq,
        twoSoftCaps,prior,afterMark,pastPositionMark,futurePositionMark,zero_add]
#print axioms shifted_marked_cap_event
end KiwiLean.R007.Gaussian
