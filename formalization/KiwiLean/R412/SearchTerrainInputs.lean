import KiwiLean.R412.SectorWitness
import KiwiLean.R412.SearchPlotNames

/-! A calibrated forest plot supplies both *actual* LP input witnesses,
on its own geometry. Expose the statement before any ambient graph,
palette, or chosen alternative column numbering is substituted. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Terrain.Plot
open Adaptive Markers
variable {V E X Y C I : Type} [MetricSpace Y] {H : Diagram V E} {O : Host Y E}
  {S : Finset E} {G : SimpleGraph X} {F : Interpolation G Y} {d : ℕ} {R : ℝ}
  {T : H.Terrain S C O F d R} [Fintype E] (A : T.Plot I) [Fintype X]
  [Fintype I] [Nonempty I] [Nonempty E]

theorem actual_inputs {M : Type*} [Fintype M] (folding : Tracks F O d M)
    (hm : Fintype.card M ≤ A.b) (htree : TreeList G A.trees A.W) (hw : 1 ≤ A.W) :
    A.scheme.sheet.Data F A.scheme.b ∧ Nonempty (A.scheme.sheet.Transport F O) := by
  let L := A.tests
  have he : Fintype.card E ≤ A.scheme.b := by exact_mod_cast L.edge_count
  have hb : 1 ≤ A.scheme.b := Fintype.card_pos.trans_le he
  have D₀ := Scheme.data htree L.connected (A.anchors.classes L (A.tracks.short L A.pins A.exterior))
    folding hb L.delta hw L.unit hm (Scheme.Tracks.Anchors.count L) he T.inverse
  exact ⟨D₀,⟨A.scheme.plan.transport (S := A.scheme.sheet) (G := F) (axis := T.line)
    rfl A.ready.projections.centered A.rail.sites A.agreement A.jumps A.tied
    (fun e => A.tracks.projects L A.pins A.collars (A.tied e) (A.sweep e))⟩⟩

/-- Finite enumerations and equality decision procedures are representation
choices, not conditions on the geometric input. The consumer may fix both
of them before instantiating the ambient tile diagram. -/
theorem actual_bundle {M : Type*} [Fintype M] (folding : Tracks F O d M)
    (hm : Fintype.card M ≤ A.b) (htree : TreeList G A.trees A.W) (hw : 1 ≤ A.W)
    (labels : Fintype (Rays S)) (dec : DecidableEq (Rays S)) :
    let _ := labels
    let _ := dec
    ∃ (F' : Interpolation A.scheme.graph Y) (T' : Host Y E),
      A.scheme.sheet.Data F' A.scheme.b ∧ Nonempty (A.scheme.sheet.Transport F' T') := by
  let pred (labels : Fintype (Rays S)) (dec : DecidableEq (Rays S)) :=
    let _ := labels
    let _ := dec
    ∃ (F' : Interpolation A.scheme.graph Y) (T' : Host Y E),
      A.scheme.sheet.Data F' A.scheme.b ∧ Nonempty (A.scheme.sheet.Transport F' T')
  have have0 : pred (Search.PlotNames.finiteRays S) (Search.PlotNames.equalRays S) := ⟨F,O,A.actual_inputs folding hm htree hw⟩
  have swap {f f' d d'} (ok : pred f d) : pred f' d' := by
    cases Subsingleton.elim f f'; cases Subsingleton.elim d d'; exact ok
  exact swap have0

#print axioms actual_bundle
#print axioms actual_inputs
end KiwiLean.R412.Routing.Diagram.Terrain.Plot
