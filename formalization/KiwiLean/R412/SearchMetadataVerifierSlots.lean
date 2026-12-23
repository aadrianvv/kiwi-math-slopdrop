import KiwiLean.R412.SearchMetadataVerifierBooks
/-! Map fixed-host stubs into the actual printed union of source names
and fresh names. A node is either looked up in the variable source list
or copies a pre-encoded fresh ordinal. No arbitrary host equality test. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 440000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
open scoped Classical
noncomputable section
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} (a:VerifierBooks p) (xs:FinBook (b.Points (X:=Fin n))) (es:FinBook b.Cells) (k:ℕ)
def VerifierBooks.plug (z:b.Nodes⊕a.fresh.Id): (xs.Id⊕a.fresh.Id)×ℕ :=
  match z with
  | .inl w=>let v:=xs.locate k (.inr w);(.inl v.1,v.2+k+4)
  | .inr f=>(.inr f,k+3)
def VerifierBooks.nodeAt (i:a.verts.Id) :=
  let v:=a.mark.atId k i;let q:=a.plug xs k v.1;(q.1,v.2+q.2+4)
def VerifierBooks.endAt (dst:Bool) (i:a.gaps.Id) :=
  let f:=a.splitEnds.atId k i;let u:=a.nodeAt xs k (if dst then f.1.2 else f.1.1);(u.1,f.2+u.2+5)
def VerifierBooks.pieceAt (i:es.Id) :=
  let f:=es.fetch k i;let u:=a.cells.locate k f.1;let r:=a.piece.atId k u.1;(r.1,f.2+u.2+r.2+5)
def VerifierBooks.sourceAt (z:Fin n): (xs.Id⊕a.fresh.Id)×ℕ :=
  let f:=xs.locate k (.inl z);(.inl f.1,f.2+3)
theorem VerifierBooks.plug_le (z:b.Nodes⊕a.fresh.Id):
    (a.plug xs k z).2≤(1+xs.data.length*(k+4)+3)+k+4 := by
  cases z with
  | inl v=>exact Nat.add_le_add_right (Nat.add_le_add_right (xs.locate_spec k (.inr v)).2 k) 4
  | inr f=>simp only [plug];omega
theorem VerifierBooks.nodeAt_le (i:a.verts.Id):
    (a.nodeAt xs k i).2≤((3*a.verts.data.length+2)*(k+1)+k+3)+((1+xs.data.length*(k+4)+3)+k+4)+4 :=
  Nat.add_le_add_right (Nat.add_le_add (a.mark.atId_fee k i) (a.plug_le xs k _)) 4
theorem VerifierBooks.endAt_le (dst:Bool) (i:a.gaps.Id):
    (a.endAt xs k dst i).2≤((3*a.gaps.data.length+2)*(k+1)+k+3)+
      (((3*a.verts.data.length+2)*(k+1)+k+3)+((1+xs.data.length*(k+4)+3)+k+4)+4)+5 :=
  Nat.add_le_add_right (Nat.add_le_add (a.splitEnds.atId_fee k i) (a.nodeAt_le xs k _)) 5
theorem VerifierBooks.pieceAt_le (i:es.Id):
    (a.pieceAt es k i).2≤((3*es.data.length+2)*(k+1)+k+3)+(1+a.cells.data.length*(k+4)+3)+
      ((3*a.cells.data.length+2)*(k+1)+k+3)+5 :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (es.fetch_spec k i).2 (a.cells.locate_spec k _).2)
    (a.piece.atId_fee k _)) 5
theorem VerifierBooks.sourceAt_read (z:Fin n):
    (a.sourceAt xs k z).1=Sum.inl (xs.equiv.symm (.inl z)) ∧
    (a.sourceAt xs k z).2≤1+xs.data.length*(k+4)+3+3 :=
  ⟨congrArg Sum.inl (xs.locate_spec k (.inl z)).1,Nat.add_le_add_right (xs.locate_spec k (.inl z)).2 3⟩
variable (p:Placement H b)
set_option quotPrecheck false
local notation "A" => verifierBooks p
theorem pieceAt_reads (i:es.Id):
    ((A).pieceAt es k i).1=(A).gaps.equiv.symm (p.install.edge (es.equiv i)) := by
  let q:=(A).cells.locate k (es.fetch k i).1
  have E:((A).piece.atId k q.1).1=(A).gaps.equiv.symm (p.install.edge ((A).cells.equiv q.1)):=
    freezeField_exact (fixedKeys b.Cells) (fun u=>(fixedKeys p.split.Gap).equiv.symm (p.install.edge u)) k q.1
  change ((A).piece.atId k q.1).1=_
  rw [E,show q.1=(A).cells.equiv.symm (es.fetch k i).1 from ((A).cells.locate_spec ..).1,
    Equiv.apply_symm_apply,(es.fetch_spec ..).1]
theorem nodeAt_reads (i:(A).verts.Id):
    ((A).nodeAt xs k i).1=(xs.equiv.symm.sumCongr (A).fresh.equiv.symm) (p.onSource ((A).verts.equiv i)) := by
  change ((A).plug xs k ((A).mark.atId k i).1).1=(xs.equiv.symm.sumCongr (A).fresh.equiv.symm)
    (Sum.map Sum.inr id (p.mark ((A).verts.equiv i)))
  have F:((A).mark.atId k i).1=(p.mark ((A).verts.equiv i)).map id (A).fresh.equiv.symm:=
    freezeField_exact (fixedKeys p.Y) (fun t=>(p.mark t).map id (fixedKeys p.Fresh).equiv.symm) k i 
  rw [F]
  cases p.mark ((A).verts.equiv i) with
  | inl z=>exact congrArg Sum.inl (xs.locate_spec k (.inr z)).1
  | inr f=>rfl
theorem endsAt_reads (i:(A).gaps.Id):
    ((A).endAt xs k false i).1=(xs.equiv.symm.sumCongr (A).fresh.equiv.symm) (p.srcSocket ((A).gaps.equiv i)) ∧
    ((A).endAt xs k true i).1=(xs.equiv.symm.sumCongr (A).fresh.equiv.symm) (p.dstSocket ((A).gaps.equiv i)) := by
  let d:=p.split.diagram.turn p.flip
  have F:((A).splitEnds.atId k i).1=((A).verts.equiv.symm (d.src ((A).gaps.equiv i)),(A).verts.equiv.symm (d.dst ((A).gaps.equiv i))):=
    freezeField_exact (fixedKeys p.split.Gap) (fun f=>((fixedKeys p.Y).equiv.symm (d.src f),(fixedKeys p.Y).equiv.symm (d.dst f))) k i
  simp only [VerifierBooks.endAt,F,Bool.false_eq_true,ite_false,ite_true,nodeAt_reads,Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩
#print axioms VerifierBooks.nodeAt_le
#print axioms VerifierBooks.pieceAt_le
#print axioms VerifierBooks.endAt_le
#print axioms VerifierBooks.sourceAt_read
#print axioms pieceAt_reads
#print axioms nodeAt_reads
#print axioms endsAt_reads
end
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
