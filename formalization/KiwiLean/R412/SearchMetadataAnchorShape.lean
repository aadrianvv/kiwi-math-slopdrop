import KiwiLean.R412.SearchMetadataImageKeys
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 145000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
open Adaptive
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {C:Type}
private theorem cast_payload_point {A B U V X:Type} (t:A=B) (u:U=V)
    (e:(A×U×X)=(B×V×X)) (x:A×U×X) : (cast e x).2.2=x.2.2 := by cases t;cases u;rfl
set_option linter.unusedSectionVars false in
theorem anchor_for_shape (r:b.Cells→ℕ) (m:ℕ)
    (s:Snapshot b ((Σe:b.Cells,Fin (r e+1))×Fin (m^2)×b.Points (X:=Fin n)) C p scr n)
    (K:s.Keys) (R:s.rank=r) (M:s.points.length=m)
    (i:(Σe:b.Cells,Fin (r e+1))×Fin (m^2)×b.Points (X:=Fin n)):
    (s.keyAnchor K i).1=i.2.2 :=
  @cast_payload_point (Σe:b.Cells,Fin (r e+1)) (Σe:b.Cells,Fin (s.rank e+1))
    (Fin (m^2)) (Fin (s.points.length^2)) (b.Points (X:=Fin n))
    (congrArg (fun f:b.Cells→ℕ=>(Σe:b.Cells,Fin (f e+1))) R.symm)
    (congrArg (fun u:ℕ=>Fin (u^2)) M.symm) K.label i
#print axioms anchor_for_shape
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
end
