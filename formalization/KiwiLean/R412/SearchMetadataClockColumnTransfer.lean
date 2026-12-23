import KiwiLean.R412.SearchMetadataImageKeys
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {I C:Type} (s:Snapshot b I C p scr n)
abbrev clockIndex (N j:ℕ):Fin (N+1):=⟨min j N,Nat.lt_succ_of_le (min_le_right ..)⟩
theorem clockColsCast {N:ℕ} {r:b.Cells→ℕ} (K:s.Keys) (depth:s.degreeMax=N)
    (ranks:s.rank=r) (j i:ℕ) (u x y:b.Points (X:=Fin n)):
    let castCol:=cast (congrArg₂ (RawMatrix.Columns (b.Points (X:=Fin n)) I) ranks.symm depth.symm)
    (s.keyedBase K j x y).1.val=
      (s.keyedColumn K (castCol (.inl (.inl (.inl (clockIndex N j,x,y)))))).1.val ∧
    (s.keyedExtra K j i u x y).1.val=
      (s.keyedColumn K (castCol (.inl (.inl (.inr (clockIndex N j,clockIndex N i,u,x,y)))))).1.val:=by
  subst N;subst r
  have E (t:ℕ):(clamp s.degreeMax t).1=clockIndex s.degreeMax t:=Fin.ext (clamp_exact ..).1
  dsimp only [keyedBase,keyedExtra,cast_eq]
  rw [E j,E i];exact ⟨rfl,rfl⟩
#print axioms clockColsCast
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
