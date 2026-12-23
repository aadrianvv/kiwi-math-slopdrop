import KiwiLean.R412.SearchMetadataStoredColumns
import KiwiLean.R412.SearchRawDeck
/-! ## SearchMetadataStoredEndpoints -/
/-! Read clock and rail address components from the actual physical
name alphabet. The integer level cutoff is independently supplied from
the counted source rather than recomputed from a Fintype at runtime. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 550000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread StaticMeter
variable {X V E:Type} [Fintype X] [DecidableEq X] {H:Diagram V E} {h D:ℕ} {b:Shape h} {g:Adj X}
  {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
def runBase (p:b.HostPrint) (hx:∀x,x∈xs) (L:List w.Column) (E:L=w.metadataAlphabet p hx)
    (N:ℕ) (H:N=levelCount (b:=b) (X:=X)) (k j:ℕ) (x y:b.Points (X:=X)) :=
  let v:=clamp N j
  let i:=v.1.cast (congrArg (·+1) H)
  let a:=w.storedAddress p hx L E k (.inl (.inl (.inl (i,x,y))))
  (a.1,v.2+a.2+3)
def runExtra (p:b.HostPrint) (hx:∀x,x∈xs) (L:List w.Column) (E:L=w.metadataAlphabet p hx)
    (N:ℕ) (H:N=levelCount (b:=b) (X:=X)) (k j i:ℕ) (z x y:b.Points (X:=X)) :=
  let a:=clamp N j;let b:=clamp N i;let q:=congrArg (·+1) H
  let v:=w.storedAddress p hx L E k (.inl (.inl (.inr (a.1.cast q,b.1.cast q,z,x,y))))
  (v.1,a.2+b.2+v.2+4)
variable [Nonempty b.Cells]
theorem stored_clock_reads (p:Placement H b) (scr:b.Script) (o:X) (hx:∀x,x∈xs)
    (L:List w.Column) (E:L=w.metadataAlphabet b.standardPrint hx)
    (N:ℕ) (HN:N=levelCount (b:=b) (X:=X)) (k j i:ℕ) (z x y:b.Points (X:=X)):
    (w.runBase b.standardPrint hx L E N HN k j x y).1=(w.toCode p scr o hx).scales.coor.base j x y ∧
    (w.runExtra b.standardPrint hx L E N HN k j i z x y).1=(w.toCode p scr o hx).scales.coor.extra j i z x y := by
  subst N
  let N:=levelCount (b:=b) (X:=X)
  have C (u:ℕ): (clamp N u).1=⟨min u N,Nat.lt_succ_of_le (min_le_right ..)⟩:=Fin.ext (clamp_exact N u).1
  constructor
  · unfold runBase
    simp only [Fin.cast_refl,(w.storedAddress_spec b.standardPrint hx L E k _).1,C j];rfl
  · unfold runExtra
    simp only [Fin.cast_refl,(w.storedAddress_spec b.standardPrint hx L E k _).1,C j,C i];rfl
theorem stored_strip_read (p:Placement H b) (scr:b.Script) (o:X) (hx:∀x,x∈xs) (L:List w.Column)
    (E:L=w.metadataAlphabet b.standardPrint hx) (k:ℕ) (j:Fin (levelCount (b:=b) (X:=X)+1))
    (e:b.Cells) (a:RulerIndex (b.Points (X:=X)) w.Label (b.rowSteps g c D w.tag e)) :
    (w.storedStrip b.standardPrint hx L E k j e a).1=(w.toCode p scr o hx).scales.columns j e a :=
  (w.storedAddress_spec b.standardPrint hx L E k _).1
omit [Nonempty b.Cells] in
theorem stored_clock_fees (p:b.HostPrint) (hx:∀x,x∈xs) (L:List w.Column) (E:L=w.metadataAlphabet p hx)
    (N:ℕ) (H:N=levelCount (b:=b) (X:=X)) (k j i:ℕ) (z x y:b.Points (X:=X)):
    let B:=1+L.length*(k+4)+3
    (w.runBase p hx L E N H k j x y).2≤(3*N+6)+B+3 ∧
    (w.runExtra p hx L E N H k j i z x y).2≤(3*N+6)+(3*N+6)+B+4 := by
  exact ⟨Nat.add_le_add_right (Nat.add_le_add (clamp_exact N j).2 (w.storedAddress_spec p hx L E k _).2) 3,
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (clamp_exact N j).2 (clamp_exact N i).2)
      (w.storedAddress_spec p hx L E k _).2) 4⟩
#print axioms stored_clock_reads
#print axioms stored_strip_read
#print axioms stored_clock_fees
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
