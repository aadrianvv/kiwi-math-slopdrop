import KiwiLean.R412.SearchMetadataAddressScan
import KiwiLean.R412.SearchMetadataClamp
/-! ## SearchMetadataStoredColumns -/
/-! Read the *supplied materialized alphabet*. No printed typeclass list
is regenerated at query time; equality to the finite printed LP is an
erased semantic certificate for the stored list, not runtime work. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 550000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
def addressOn {T:Type} {m:ℕ} (f:T→ℕ→List T→ℕ×ℕ) (L:List T) (k:T) (t:ℕ)
    (H:(f k t L).1<m) : Fin m×ℕ:=
  let v:=f k t L;(⟨v.1,H⟩,v.2+3)
theorem addressOn_spec {T:Type} {m:ℕ} (f:T→ℕ→List T→ℕ×ℕ) (L:List T) (k:T) (t:ℕ)
    (n:Fin m) (H:(f k t L).1=n.val) (C:(f k t L).2≤1+L.length*(t+4)):
    let v:=addressOn f L k t (H.trans_lt n.isLt)
    v.1=n ∧ v.2≤1+L.length*(t+4)+3 :=
  ⟨Fin.ext H,(Nat.add_le_add_right C 3)⟩
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread StaticMeter
variable {X:Type} [Fintype X] [DecidableEq X] {h D:ℕ} {b:Shape h} {g:Adj X}
  {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
def storedAddress (p:b.HostPrint) (hx:∀x,x∈xs) (L:List w.Column) (E:L=w.metadataAlphabet p hx)
    (t:ℕ) (key:w.Column): Fin w.numCols×ℕ :=
  addressOn (fun a n l=>w.metadataColumnScan a n l) L key t (by
    rw [E];exact ((w.metadataAlphabet_spec p hx).2 key t).trans_lt ((w.listing p hx).column key).isLt)
theorem storedAddress_spec (p:b.HostPrint) (hx:∀x,x∈xs) (L:List w.Column) (E:L=w.metadataAlphabet p hx)
    (t:ℕ) (key:w.Column) :
    (w.storedAddress p hx L E t key).1=(w.listing p hx).column key ∧
    (w.storedAddress p hx L E t key).2≤1+L.length*(t+4)+3 := by
  have H:(w.metadataColumnScan key t L).1=((w.listing p hx).column key).val:=by
    rw [E];exact (w.metadataAlphabet_spec p hx).2 key t
  exact addressOn_spec (fun a n l=>w.metadataColumnScan a n l) L key t ((w.listing p hx).column key)
    H (w.metadataColumnScan_work key t L)
def storedStrip (p:b.HostPrint) (hx:∀x,x∈xs) (L:List w.Column) (E:L=w.metadataAlphabet p hx)
    (t:ℕ) (j:Fin (levelCount (b:=b) (X:=X)+1)) (e:b.Cells)
    (a:RulerIndex (b.Points (X:=X)) w.Label (b.rowSteps g c D w.tag e)): Fin w.numCols×ℕ :=
  w.storedAddress p hx L E t (.inr (j,⟨e,a⟩))
#print axioms storedAddress_spec
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
