import KiwiLean.R412.SearchMetadataAxisRows

section
/-! ## SearchMetadataRailHeads -/
/-! Read count, raw signed half-coordinate and true last site from the
already-frozen rail. Even a bad prepared guess has the exact last site
used by Tables.right (no unstated last-site-is-endpoint assumption). -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread Stretch.Cone.Run BitWork ForestMeter
variable {X E:Type} [DecidableEq E]
def wireLength : List X→ℕ×ℕ
  | []=>(0,1)
  | _::r=>let v:=wireLength r;(v.1+1,v.2+3)
theorem wireLength_eq (l:List X): (wireLength l).1=l.length ∧ (wireLength l).2=3*l.length+1 := by
  induction l with
  | nil=>simp [wireLength]
  | cons a r ih=>
    change (wireLength r).1+1=r.length+1 ∧ (wireLength r).2+3=3*(r.length+1)+1
    rw [ih.1,ih.2];exact ⟨rfl,by omega⟩
def savedCount (as:List (E×FrozenAxis X)) (k:ℕ) (e:E) :=
  let q:=axisFromRows as k e;let y:=wireLength q.1.sites
  (y.1-1,q.2+y.2+3)
def savedFraction [DecidableEq X] (as:List (E×FrozenAxis X)) (k:ℕ) (e:E) (x:X) :=
  let v:=savedRad as k e x;let s:=halfWire v.1;(s.1,v.2+s.2+3)
def savedRight (as:List (E×FrozenAxis X)) (o:X) (k:ℕ) (e:E) :=
  let n:=savedCount as k e;let y:=savedSite as o k e n.1
  (y.1,n.2+y.2+3)
variable {h n:ℕ} (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (t:TagTable z.2.key n)
    (base:z.2.key.Palette) (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (T:∀x,(readTagAt z.2.key t base x).1=w.tag x)
include T in
theorem savedCount_exact (k:ℕ) (e:z.2.key.Cells) :
    (savedCount (buildAxisRows rows o z t base k).1 k e).1=
      z.2.key.rowSteps (edgeVal (rowEdge rows)) (clues o z.2) z.1.val w.tag e := by
  change (wireLength (axisFromRows _ k e).1.sites).1-1=_
  rw [(wireLength_eq _).1,axisFromRows_eq,(freezeAxis_values ..).2,List.length_map,List.length_finRange,
    Nat.add_sub_cancel,rowAxis_count,funext T]
include T in
theorem savedFraction_exact (k:ℕ) (e:z.2.key.Cells) (x:z.2.key.Points (X:=Fin n)):
    (savedFraction (buildAxisRows rows o z t base k).1 k e x).1.read=w.feed e x := by
  let r:=(savedRad (buildAxisRows rows o z t base k).1 k e x).1
  change (halfWire r).1.read= _
  exact (halfWire_read r).trans (savedRad_exact rows o z t base w T k e x)
include T in
theorem savedRight_exact (k:ℕ) (e:z.2.key.Cells) :
    (savedRight (buildAxisRows rows o z t base k).1 (.inl o) k e).1=
      (z.2.key.rowRuler (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val w.tag e).sites (Fin.last _) := by
  change (savedSite _ _ _ _ (savedCount _ _ _).1).1=_
  rw [savedCount_exact rows o z t base w T]
  exact savedSite_exact rows o z t base w T k ⟨e,Fin.last _⟩
#print axioms savedCount_exact
#print axioms savedRight_exact
#print axioms savedFraction_exact
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
