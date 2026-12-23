import KiwiLean.R412.SearchMetadataFacePort
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {I C:Type} (s:Snapshot b I C p scr n)
theorem faceColCast {N m:ℕ} {r:b.Cells→ℕ} (K:s.Keys) (o:Fin n) (depth:s.degreeMax=N)
    (wide:s.col.length=m) (ranks:s.rank=r) (j:Fin (N+1)) (e:b.Cells)
    (q:RulerIndex (b.Points (X:=Fin n)) I (r e)):
    (((s.faceAt K o depth wide ranks).face j e).col q).1.val=
      (s.keyedColumn K (cast (congrArg₂ (RawMatrix.Columns (b.Points (X:=Fin n)) I) ranks.symm depth.symm)
        (.inr (j,⟨e,q⟩):RawMatrix.Columns (b.Points (X:=Fin n)) I r N))).1.val := by
  subst N;subst m;subst r;rfl
#print axioms faceColCast
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
