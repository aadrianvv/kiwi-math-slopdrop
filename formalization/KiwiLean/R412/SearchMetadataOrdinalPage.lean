import KiwiLean.R412.SearchMetadataImageKeys
import KiwiLean.R412.SearchMetadataOrdinalDesk
/-! All source, edge, and label Fin carriers in the final checker are
the emitted order itself. Projecting the names out of their physical
records has a one-time charged copy, and both lookup directions are paid. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter Bump.Exact Perturbation.Exact
variable {A B:Type}
def projectKeys (l:List (A×B)) (k:ℕ) (U:(l.map Prod.fst).Nodup) (F:∀a,a∈l.map Prod.fst):FinBook A×ℕ := by
  let v:=mapRecords Prod.fst l
  have E:v.1=l.map Prod.fst:=mapRecords_val _ _
  exact (⟨v.1,E ▸ U,E ▸ F⟩,v.2*(k+1)+3)
theorem projectKeys_spec (l:List (A×B)) (k:ℕ) (U:(l.map Prod.fst).Nodup) (F:∀a,a∈l.map Prod.fst):
    (projectKeys l k U F).1.data=l.map Prod.fst ∧ (projectKeys l k U F).2=(4*l.length+1)*(k+1)+3 := by
  exact ⟨mapRecords_val _ _,congrArg (fun z=>z*(k+1)+3) (mapRecords_cost Prod.fst l)⟩
structure OrdinalPage (X I E:Type) where
  xs:FinBook X
  ls:FinBook I
  es:FinBook E
namespace Snapshot
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {I C:Type} (s:Snapshot b I C p scr n)
def ordinals (K:s.Keys):OrdinalPage (b.Points (X:=Fin n)) I b.Cells × ℕ :=
  let a:=projectKeys s.labels.bits s.width K.labels.1 K.labels.2
  let e:=projectKeys s.axes s.width K.axes.1 K.axes.2
  (⟨⟨s.points,K.points.1,K.points.2⟩,a.1,e.1⟩,a.2+e.2+4)
theorem ordinals_spec (K:s.Keys):
    (s.ordinals K).1.xs.data=s.points ∧ (s.ordinals K).1.ls.data=s.labels.bits.map Prod.fst ∧
    (s.ordinals K).1.es.data=s.axes.map Prod.fst ∧
    (s.ordinals K).2=((4*s.labels.bits.length+1)*(s.width+1)+3)+((4*s.axes.length+1)*(s.width+1)+3)+4 := by
  have l:=projectKeys_spec s.labels.bits s.width K.labels.1 K.labels.2
  have e:=projectKeys_spec s.axes s.width K.axes.1 K.axes.2
  exact ⟨rfl,l.1,e.1,by change (projectKeys _ _ _ _).2+(projectKeys _ _ _ _).2+4=_;rw [l.2,e.2]⟩
variable (K:s.Keys) (D:OrdinalPage (b.Points (X:=Fin n)) I b.Cells)
def ordinalAnchor (i:D.ls.Id):D.xs.Id×ℕ :=
  let a:=D.ls.fetch s.width i;let q:=s.keyAnchor K a.1;let r:=D.xs.locate s.width q.1
  (r.1,a.2+q.2+r.2+4)
def ordinalPoint (i:D.ls.Id) (x:D.xs.Id):Bool×ℕ := by
  letI:=s.keyLabelEq K
  let a:=D.ls.fetch s.width i;let v:=D.xs.fetch s.width x;let u:=flagRead s.labels.point s.width (a.1,v.1)
  exact (u.1,a.2+v.2+u.2+4)
def ordinalActive (i:D.ls.Id):Bool×ℕ := by
  letI:=s.keyLabelEq K
  let a:=D.ls.fetch s.width i;let v:=flagRead s.labels.bits s.width a.1
  exact (v.1,a.2+v.2+3)
def ordinalRaw (e:D.es.Id) (x:D.xs.Id):Fraction×ℕ :=
  let i:=D.es.fetch s.width e;let y:=D.xs.fetch s.width x;let r:=savedFraction s.axes s.width i.1 y.1
  (r.1,i.2+y.2+r.2+4)
theorem ordinalAnchor_fee (i:D.ls.Id):
    (s.ordinalAnchor K D i).2≤((3*D.ls.data.length+2)*(s.width+1)+s.width+3)+(s.width+3)+
      (1+D.xs.data.length*(s.width+4)+3)+4 := by
  let _ :=s.keyLabelEq K
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (D.ls.fetch_spec s.width i).2 _)
      (D.xs.locate_spec s.width _).2) 4
theorem ordinalAnchor_val [DecidableEq I] (i:D.ls.Id):
    (s.ordinalAnchor K D i).1=D.xs.equiv.symm (s.keyAnchor K (D.ls.equiv i)).1 := by
  simp only [ordinalAnchor,(D.xs.locate_spec ..).1,(D.ls.fetch_spec ..).1]
theorem ordinal_matrix [DecidableEq I] (i:D.ls.Id) (x:D.xs.Id):
    (s.ordinalActive K D i).1=(flagRead s.labels.bits s.width (D.ls.equiv i)).1 ∧
    (s.ordinalPoint K D i x).1=(flagRead s.labels.point s.width (D.ls.equiv i,D.xs.equiv x)).1 := by
  simp only [ordinalActive,ordinalPoint,(D.ls.fetch_spec ..).1,(D.xs.fetch_spec ..).1]
  have agree {A:Type} (l:List (A×Bool)) (x:A) (i j:DecidableEq A):
      (@flagRead A i l s.width x).1=(@flagRead A j l s.width x).1:=
    congrArg (fun d=>(@flagRead A d l s.width x).1) (Subsingleton.elim i j)
  exact ⟨agree _ _ _ _,agree _ _ _ _⟩
theorem ordinal_raw (e:D.es.Id) (x:D.xs.Id):
    (s.ordinalRaw D e x).1=(savedFraction s.axes s.width (D.es.equiv e) (D.xs.equiv x)).1 := by
  simp only [ordinalRaw,(D.es.fetch_spec ..).1,(D.xs.fetch_spec ..).1]
#print axioms ordinals_spec
#print axioms ordinalAnchor_val
#print axioms ordinal_matrix
#print axioms ordinal_raw
end Snapshot
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
