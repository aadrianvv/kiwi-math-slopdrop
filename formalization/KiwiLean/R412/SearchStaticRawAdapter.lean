import KiwiLean.R412.SearchStaticCopyLines
import KiwiLean.R412.SearchNormalizedLPInput
/-! Deliver output to the dynamic LP by real bitwise copies, preserving
the order of occurrences and the order of every one of its columns. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter
variable {m:ℕ} {I:Type}
def intoRaw (q:List (I×WireLine m)) :=
  let v:=rawOccurrences q;let t:=mapRecords (fun a:RawPair=>(⟨a.1,a.2⟩:RawLine)) v.1
  (t.1,v.2+t.2+3)
theorem intoRaw_val (q:List (I×WireLine m)) :
    (intoRaw q).1=q.map (fun p=>(⟨p.2.rhs.fraction,p.2.coefs.map (fun z=>z.2.fraction)⟩:RawLine)) := by
  simp only [intoRaw,mapRecords_val,rawOccurrences_val,List.map_map];rfl
theorem intoRaw_fits (q:List (I×WireLine m)) (k w:ℕ)
    (H:∀p∈q,p.2.coefs.length≤k ∧ p.2.rhs.fraction.width≤w ∧ ∀a∈p.2.coefs,a.2.fraction.width≤w) :
    ∀ a∈(intoRaw q).1,a.cells.length≤k ∧ a.Fits w := by
  rw [intoRaw_val];intro a ha;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp ha
  have P:=H p hp
  refine ⟨by simpa only [List.length_map] using P.1,P.2.1,?_⟩
  intro b hb;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hb;exact P.2.2 z hz
theorem intoRaw_work (q:List (I×WireLine m)) (k w:ℕ)
    (H:∀p∈q,p.2.coefs.length≤k ∧ p.2.rhs.fraction.width≤w ∧ ∀a∈p.2.coefs,a.2.fraction.width≤w) :
    (intoRaw q).2≤1+q.length*(rawLineCost k w+4)+(4*q.length+1)+3+(4*q.length+1)+3 := by
  simp only [intoRaw,mapRecords_cost,rawOccurrences_val,List.length_map]
  exact Nat.add_le_add_right (Nat.add_le_add_right (rawOccurrences_work q k w H) _) 3
#print axioms intoRaw_val
#print axioms intoRaw_fits
#print axioms intoRaw_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

