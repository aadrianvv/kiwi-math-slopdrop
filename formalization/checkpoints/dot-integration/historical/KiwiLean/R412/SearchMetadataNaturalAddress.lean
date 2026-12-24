import KiwiLean.R412.SearchMetadataClockAddresses
import KiwiLean.R412.SearchMetadataAddresses
import KiwiLean.R412.SearchMetadataClamp
/-! ## SearchMetadataNaturalAddress -/
/-! True arbitrary-Nat getters for clockPath; oversized j or i is
clipped by the same min as the logical Code, with uniform bit-work. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Markers Stretch.Cone.Run Spread StaticMeter
variable {X V E:Type} [Fintype X] [DecidableEq X] {H:Diagram V E} {h D:ℕ} {b:Shape h} {g:Adj X}
  {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
def metadataBaseNat (p:b.HostPrint) (hx:∀x,x∈xs) (k j:ℕ) (x y:b.Points (X:=X)) :=
  let n:=clamp (levelCount (b:=b) (X:=X)) j;let z:=w.metadataBase p hx k n.1 x y
  (z.1,n.2+z.2+3)
def metadataExtraNat (p:b.HostPrint) (hx:∀x,x∈xs) (k j i:ℕ) (z x y:b.Points (X:=X)) :=
  let n:=clamp (levelCount (b:=b) (X:=X)) j;let m:=clamp (levelCount (b:=b) (X:=X)) i
  let a:=w.metadataExtra p hx k n.1 m.1 z x y
  (a.1,n.2+m.2+a.2+4)
variable [Nonempty b.Cells]
theorem metadata_base_nat (p:Placement H b) (scr:b.Script) (o:X) (hx:∀x,x∈xs)
    (k j:ℕ) (x y:b.Points (X:=X)) :
    (w.metadataBaseNat b.standardPrint hx k j x y).1=(w.toCode p scr o hx).scales.coor.base j x y := by
  unfold metadataBaseNat metadataBase
  rw [(w.metadataAddress_spec b.standardPrint hx k _).1]
  change (w.listing b.standardPrint hx).column (.inl (.inl (.inl ((clamp _ j).1,x,y))))=
    (w.listing b.standardPrint hx).column (.inl (.inl (.inl (⟨min j _,_⟩,x,y))))
  congr 5
  exact Fin.ext (clamp_exact _ j).1
theorem metadata_extra_nat (p:Placement H b) (scr:b.Script) (o:X) (hx:∀x,x∈xs)
    (k j i:ℕ) (z x y:b.Points (X:=X)) :
    (w.metadataExtraNat b.standardPrint hx k j i z x y).1=(w.toCode p scr o hx).scales.coor.extra j i z x y := by
  unfold metadataExtraNat metadataExtra
  rw [(w.metadataAddress_spec b.standardPrint hx k _).1]
  have C (u:ℕ): (clamp (levelCount (b:=b) (X:=X)) u).1=⟨min u _,Nat.lt_succ_of_le (min_le_right ..)⟩:=
    Fin.ext (clamp_exact _ u).1
  rw [C j,C i];rfl
omit [Nonempty b.Cells] in
theorem metadata_clipped_fee (p:b.HostPrint) (hx:∀x,x∈xs) (k j i:ℕ) (z x y:b.Points (X:=X)) :
    let N:=levelCount (b:=b) (X:=X)
    let B:=1+w.numCols*(k+4)+3
    (w.metadataBaseNat p hx k j x y).2≤3*N+6+B+3 ∧
    (w.metadataExtraNat p hx k j i z x y).2≤(3*N+6)+(3*N+6)+B+4 := by
  let N:=levelCount (b:=b) (X:=X)
  have h:=(clamp_exact N j).2;have v:=(clamp_exact N i).2
  exact ⟨Nat.add_le_add_right (Nat.add_le_add h (w.metadataAddress_spec p hx k _).2) 3,
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h v) (w.metadataAddress_spec p hx k _).2) 4⟩
#print axioms metadata_base_nat
#print axioms metadata_extra_nat
#print axioms metadata_clipped_fee
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
