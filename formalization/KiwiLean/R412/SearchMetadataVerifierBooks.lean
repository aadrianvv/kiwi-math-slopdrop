import KiwiLean.R412.SearchMetadataVerifierKeys
import KiwiLean.R412.SearchTerminalCarrierHost
/-! All host and turned-subdivision incidences are pre-encoded ordinal
arrays. Their domain sizes depend only on the finite shape and fixed host.
The only operation subsequent to a source input is an ordinal tape read. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 420000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
open scoped Classical
noncomputable section
variable {h:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
structure VerifierBooks (p:Placement H b) where
  hostV:FinBook V
  hostE:FinBook E
  verts:FinBook p.Y
  gaps:FinBook p.split.Gap
  fresh:FinBook p.Fresh
  cells:FinBook b.Cells
  hostEnds:DenseField hostE.data.length (hostV.Id×hostV.Id)
  splitEnds:DenseField gaps.data.length (verts.Id×verts.Id)
  mark:DenseField verts.data.length (b.Nodes ⊕ fresh.Id)
  piece:DenseField cells.data.length gaps.Id
  original:DenseField hostV.data.length verts.Id
  inner:DenseField hostE.data.length (List verts.Id)
def verifierBooks (p:Placement H b): VerifierBooks p :=
  let v:=fixedKeys V;let e:=fixedKeys E;let y:=fixedKeys p.Y
  let f:=fixedKeys p.split.Gap;let z:=fixedKeys p.Fresh;let c:=fixedKeys b.Cells
  let d:=p.split.diagram.turn p.flip
  ⟨v,e,y,f,z,c,freezeField e (fun j=>(v.equiv.symm (H.src j),v.equiv.symm (H.dst j))),
    freezeField f (fun j=>(y.equiv.symm (d.src j),y.equiv.symm (d.dst j))),
    freezeField y (fun t=>(p.mark t).map id z.equiv.symm),
    freezeField c (fun j=>f.equiv.symm (p.install.edge j)),
    freezeField v (fun i=>y.equiv.symm (p.split.vertex i)),
    freezeField e (fun i=>(p.split.inner i).map y.equiv.symm)⟩
variable {p:Placement H b}
def VerifierBooks.hostDiagram (a:VerifierBooks p) (k:ℕ): Diagram a.hostV.Id a.hostE.Id :=
  ⟨fun i=>(a.hostEnds.atId k i).1.1,fun i=>(a.hostEnds.atId k i).1.2⟩
def VerifierBooks.turnedDiagram (a:VerifierBooks p) (k:ℕ): Diagram a.verts.Id a.gaps.Id :=
  ⟨fun i=>(a.splitEnds.atId k i).1.1,fun i=>(a.splitEnds.atId k i).1.2⟩
theorem hostDiagram_reads (p:Placement H b) (k:ℕ) :
    let a:=verifierBooks p
    a.hostDiagram k=H.renameHost a.hostV.equiv.symm a.hostE.equiv.symm ∧
    a.turnedDiagram k=(p.split.diagram.turn p.flip).renameHost a.verts.equiv.symm a.gaps.equiv.symm := by
  let a:=verifierBooks p;let d:=p.split.diagram.turn p.flip
  have B (i:a.hostE.Id): (a.hostEnds.atId k i).1=
      (a.hostV.equiv.symm (H.src (a.hostE.equiv i)),a.hostV.equiv.symm (H.dst (a.hostE.equiv i))) :=
    freezeField_exact (fixedKeys E) (fun j=>((fixedKeys V).equiv.symm (H.src j),(fixedKeys V).equiv.symm (H.dst j))) k i
  have F (i:a.gaps.Id): (a.splitEnds.atId k i).1=
      (a.verts.equiv.symm (d.src (a.gaps.equiv i)),a.verts.equiv.symm (d.dst (a.gaps.equiv i))) :=
    freezeField_exact (fixedKeys p.split.Gap) (fun j=>((fixedKeys p.Y).equiv.symm (d.src j),(fixedKeys p.Y).equiv.symm (d.dst j))) k i
  exact ⟨congrArg₂ Diagram.mk (funext fun i=>congrArg Prod.fst (B i)) (funext fun i=>congrArg Prod.snd (B i)),
    congrArg₂ Diagram.mk (funext fun i=>congrArg Prod.fst (F i)) (funext fun i=>congrArg Prod.snd (F i))⟩
theorem verifierLists_read (p:Placement H b) (k:ℕ) (u:(verifierBooks p).verts.Id)
    (j:(verifierBooks p).cells.Id) (v:(verifierBooks p).hostV.Id) (e:(verifierBooks p).hostE.Id):
    let a:=verifierBooks p
    (a.mark.atId k u).1=(p.mark (a.verts.equiv u)).map id a.fresh.equiv.symm ∧
    (a.piece.atId k j).1=a.gaps.equiv.symm (p.install.edge (a.cells.equiv j)) ∧
    (a.original.atId k v).1=a.verts.equiv.symm (p.split.vertex (a.hostV.equiv v)) ∧
    (a.inner.atId k e).1=(p.split.inner (a.hostE.equiv e)).map a.verts.equiv.symm := by
  exact ⟨freezeField_exact (fixedKeys p.Y) (fun t=>(p.mark t).map id (fixedKeys p.Fresh).equiv.symm) k u,
    freezeField_exact (fixedKeys b.Cells) (fun r=>(fixedKeys p.split.Gap).equiv.symm (p.install.edge r)) k j,
    freezeField_exact (fixedKeys V) (fun r=>(fixedKeys p.Y).equiv.symm (p.split.vertex r)) k v,
    freezeField_exact (fixedKeys E) (fun r=>(p.split.inner r).map (fixedKeys p.Y).equiv.symm) k e⟩
theorem verifier_lengths (p:Placement H b) (hp:placementBook H b=some p):
    let a:=verifierBooks p;let c:=bookSize H h
    a.hostV.data.length≤c ∧ a.hostE.data.length≤c ∧ a.verts.data.length≤c ∧
    a.gaps.data.length≤c ∧ a.fresh.data.length≤c ∧ a.cells.data.length≤c := by
  dsimp only [verifierBooks];simp only [fixedKeys_size]
  have F:=book_bounded H b hp;have Q:=p.fresh_count
  unfold Placement.entries at F;omega
#print axioms hostDiagram_reads
#print axioms verifierLists_read
#print axioms verifier_lengths
end
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
