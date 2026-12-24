import KiwiLean.R404.Dec23FiniteDualRead
import KiwiLean.R404.Dec23ExplicitTerminalDiagram
/-! Genuine probability distribution on an ordinary unlabelled finite
connectivity diagram and the two critical area-weight vectors. All its
coordinates are measured under the original common independent labels. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal TerminalArea
open scoped ENNReal symmDiff Classical Topology
variable {ι:Type*} [Fintype ι]

def trueSignedDiagram (frame:Set Site)(p:Icc (0:ℝ) 1)(seeds W I:Finset Site)(idx:Site→ι)
    (Q boards:ι→Set Site)(guards:Finset (ι×ι))(k:ℝ)(v:ArmLabels):TerminalDiagram ι:=
  finiteTerminalDiagram (thresholdBoard frame p v) seeds W I idx Q
    (fun z=>firstRimGate (boards (idx z)) v z) k guards

theorem measurable_true_signed_diagram (frame:Set Site)(p:Icc (0:ℝ) 1)(seeds W I:Finset Site)(idx:Site→ι)
    (Q boards:ι→Set Site)(guards:Finset (ι×ι))(k:ℝ)(D:Finset Site)(fr:frame⊆D)(gr:∀i,boards i⊆D):
    Measurable (trueSignedDiagram frame p seeds W I idx Q boards guards k):=by
  apply measurable_of_two_finite_spins D p
  intro v w equ old
  have shape:=thresholdBoard_eq_on_board frame p (fun z hz=>equ z (fr hz))
  have gates:(fun z=>firstRimGate (boards (idx z)) v z)=(fun z=>firstRimGate (boards (idx z)) w z):=by
    funext z
    exact propext (fixed_gate_eq_of_spins (boards (idx z)) z (fun y mem=>old y (gr (idx z) mem)))
  unfold trueSignedDiagram
  rw [shape,gates]

theorem integrable_capped_true_diagram (frame:Set Site)(p:Icc (0:ℝ) 1)(seeds W I:Finset Site)(idx:Site→ι)
    (Q boards:ι→Set Site)(guards:Finset (ι×ι))(k:ℝ)(D:Finset Site)(fr:frame⊆D)(gr:∀i,boards i⊆D)
    {φ:ℝ→ℝ}(hc:Continuous φ)(keep:Finset ι→Bool){M:ℝ}(mp:0≤M):
    Integrable (fun v=>min M (max 0 (diagramProbe φ keep (trueSignedDiagram frame p seeds W I idx Q boards guards k v))))
      shortcutUniformProduct:=by
  let d:=trueSignedDiagram frame p seeds W I idx Q boards guards k
  have m:Measurable d:=measurable_true_signed_diagram frame p seeds W I idx Q boards guards k D fr gr
  have C:Measurable (fun v=>min M (max 0 (diagramProbe φ keep (d v)))):=
    measurable_const.min (measurable_const.max ((continuous_diagramProbe hc keep).measurable.comp m))
  apply (integrable_const M).mono' C.aestronglyMeasurable
  apply Eventually.of_forall
  intro v
  change ‖min M (max 0 (diagramProbe φ keep (d v)))‖≤M
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min mp (le_max_left _ _))]
  exact min_le_left _ _

#print axioms measurable_true_signed_diagram
#print axioms integrable_capped_true_diagram
end KiwiLean.R404.Triangular.RecordCross
end
