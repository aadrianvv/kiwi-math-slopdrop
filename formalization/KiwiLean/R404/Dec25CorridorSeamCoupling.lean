import KiwiLean.R404.Dec25CorridorOppositeReads
import KiwiLean.R404.Dec25CorridorCauchyPanel
import KiwiLean.R404.Dec25CorridorRailGeometry
import KiwiLean.R404.Dec25CorridorLocalGate

/-! All two-rail decisions are made in the *same* original coupling at
each mesh. Inactive gate labels stay present with zero bits. A sharper
one-sided outer-measure pullback needs no measurability assumption on
the family of port sets or the set of failing certificates. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set MeasureTheory Filter KiwiLean.R398.Arm
open KiwiLean.R404.GPSRoom
open scoped Classical Topology

def physicalBits (lo hi base:ℤ)(r n w:ℕ)(Y:Finset ℤ)(D P Q:Set Site)(b:Bool)(u:Config):
    Slot (Bool×Fin n)→Bool:=
  let V:=D∩openSites (sameColour b u)
  let active (i:Bool×Fin n):Prop:=center lo hi base r i∈D ∧ offLevels Y (center lo hi base r i).2 w
  oppositeReads (fun i=>i.1) (bits (fun v=>V∩room lo hi v) P Q
    (maskedPatch active (fun i=>boxAround (center lo hi base r i) r)) (fun i=>i.1))

theorem same_mesh_read (lo hi base:ℤ)(r n w:ℕ)(Y:Finset ℤ)(D P Q:Set Site)(b:Bool)(u:Config):
    read (fun v=>(D∩openSites (sameColour b u))∩room lo hi v) P Q (fun i:RailI lo hi base r n w Y D=>boxAround (pointOf i) r) sideOf
       ↔ accepts (fun i:Bool×Fin n=>i.1) (physicalBits lo hi base r n w Y D P Q b u):=by
  exact pruned_rail_panel (fun v=>(D∩openSites (sameColour b u))∩room lo hi v) P Q
    (fun i:Bool×Fin n=>center lo hi base r i∈D ∧ offLevels Y (center lo hi base r i).2 w)
    (fun i:Bool×Fin n=>boxAround (center lo hi base r i) r) (fun i=>i.1)

theorem coupled_seam_cost {Ω:Type*}[MeasurableSpace Ω]{μ:Measure Ω}[IsFiniteMeasure μ]
    {g:Ω→Config}(law:MeasurePreserving g μ (siteLaw critical)) (lo hi base:ℤ)(r n w:ℕ)
    (Y:Finset ℤ)(D P Q:Set Site)(b:Bool):
    μ.real (errors {x|across (D∩openSites (sameColour b (g x))) P Q}
       {x|accepts (fun i:Bool×Fin n=>i.1) (physicalBits lo hi base r n w Y D P Q b (g x))})
    ≤ (siteLaw critical).real {u | let V:=D∩openSites (sameColour b u)
        ¬(across V P Q ↔ read (fun v=>V∩room lo hi v) P Q
          (fun i:RailI lo hi base r n w Y D=>boxAround (pointOf i) r) sideOf)}:=by
  let E:Set Config:={u|let V:=D∩openSites (sameColour b u)
    ¬(across V P Q ↔ read (fun v=>V∩room lo hi v) P Q
        (fun i:RailI lo hi base r n w Y D=>boxAround (pointOf i) r) sideOf)}
  apply (measureReal_mono (s₂:=g ⁻¹' E) ?_).trans
  · exact ENNReal.toReal_mono (measure_ne_top _ _) (law.measure_preimage_le E)
  intro x diff
  change ¬(_ ↔ _)
  rw [same_mesh_read lo hi base r n w Y D P Q b (g x)]
  change (_ ∧ ¬ _) ∨ (_ ∧ ¬_) at diff
  tauto

theorem physical_bits_formula {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    {n:ℕ}(H:ℕ→Ω→Slot (Bool×Fin n)→Bool)
    (hc:∀j,eventCauchy μ (fun m=>{x|H m x j=true})):
    eventCauchy μ (fun m=>{x|accepts (fun i:Bool×Fin n=>i.1) (H m x)}):=by
  have q:=eventCauchy_formula μ _ hc (accepts (fun i:Bool×Fin n=>i.1))
  simpa only [mem_ofPred_eq,Bool.decide_eq_true] using q

#print axioms same_mesh_read
#print axioms coupled_seam_cost
#print axioms physical_bits_formula
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

