import KiwiLean.R412.SearchStaticWordBudgets
import KiwiLean.R412.SearchStaticActualProgram
import KiwiLean.R412.SearchStaticInputStock

/-! ## SearchStaticEmitFee -/
section
/-! Genuine unconditional-on-success upper bound for a single physical
candidate. Both the rejected branch and the complete accepted word table
are paid, together with a fresh reconstruction of its colour table. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork Spread
variable {V E:Type}
theorem emitted_work (h:ℕ) : ∃j,∀(H:Diagram V E) (n:ℕ) (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (scr:z.2.key.Script)
    (hr:rows.length≤n^2) (hz:z∈(storedSerial h (List.finRange n)).1) (G:SimpleGraph (Fin n))
    (g:Represents (edgeVal (rowEdge rows)) G) (_hg:G.Connected) (_hn:2≤n)
    (hits:List (SerialHit h (Fin n))) (_F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z),
    (emitRecord H rows o z scr hr hz G g hits).2≤(n+2)^j := by
  obtain ⟨K,AK⟩:=@PriceCase.all_word_work h (fixedNamePower h)
  let N:=Growing.source (id:ℕ→ℕ);let B:Growing id:=⟨candidateFee h,candidateFee_growth h⟩
  let T:Growing id:=⟨tableCap h,tableCap_growth h⟩
  let Width:Growing id:=⟨fun n=>(widthMeter n (fixedNamePower h)).2,widthMeter_work _⟩
  obtain ⟨j,J⟩:=(B+T+Width+(N+2)^K+11).bound
  refine ⟨j,?_⟩;intro H n rows o z scr hr hz G g hg hn hits F
  have P:=candidate_work H rows o z hr hz
  have U:=tagCells_cost rows o z hr hz
  have budget:=J n
  change candidateFee h n+tableCap h n+(widthMeter n (fixedNamePower h)).2+(n+2)^K+11≤(n+2)^j at budget
  by_cases y:(physicalGate H rows o z).1=true
  · obtain ⟨w,W⟩:=gate_row H rows o z scr hz G g y
    obtain ⟨r,t,he,ht,_⟩:=accepted_tags rows o z w W
    let v:=cooked rows o z t (z.2.key.pegTag r) ht (gate_row H rows o z scr hz G g y)
    let a:=recordCase rows o z hits hr hz G g hg hn F r t he ht v
    have L:a.charge.2≤(n+2)^K:=AK a
    have Hs:(emitRecord H rows o z scr hr hz G g hits).2=
      (physicalGate H rows o z).2+(tagCells rows o z).2+((widthMeter n (fixedNamePower h)).2+a.charge.2+3)+8:=by
      exact congrArg Prod.snd (record_hit H rows o z scr hr hz G g hg hn hits F y r t he ht)
    rw [Hs];omega
  · simp only [emitRecord,dite_eq_right y];omega
#print axioms emitted_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end


