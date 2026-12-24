import KiwiLean.R412.SearchStaticCaseRecord
import KiwiLean.R412.SearchStaticPairDispatch
import KiwiLean.R412.SearchStaticFieldLoops
/-! Genuine page selector for arbitrary typed metadata. The only control
branches are the paid first gate, original tag table, and measured source
name width. All selection witnesses are erased. No optimizer, successful
drawing, true guessed shape or externally selected prepared row is taken. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter
universe u
variable {h n:ℕ} {V E:Type}
abbrev FieldMode (h:ℕ) := (n:ℕ)→(z:SerialCell h (Fin n))→z.2.key.Script→Type u
abbrev HostPass (H:Diagram V E) (b:Shape h) := (∃p,placementBook H b=some p) ∧ Nonempty b.Cells
abbrev FieldPut (H:Diagram V E) (Ω:FieldMode h) :=
  (a:PriceCase h (fixedNamePower h))→(s:a.z.2.key.Script)→HostPass H a.z.2.key→(d:ℕ)→d=a.d→Ω a.n a.z s×ℕ
theorem fieldHost (H:Diagram V E) (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
    (hz:z∈(storedSerial h (List.finRange n)).1) (Y:(physicalGate H rows o z).1=true) : HostPass H z.2.key := by
  apply (firstGate_exact H (List.finRange n) o z hz).mp
  cases J:(firstGate H z).1 with
  | false=>simp only [physicalGate,J,Bool.not_false,ite_true,Bool.false_eq_true] at Y
  | true=>rfl
variable (H:Diagram V E) {Ω:FieldMode h} (put:FieldPut H Ω)
variable (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (s:z.2.key.Script) (hr:rows.length≤n^2)
  (hz:z∈(storedSerial h (List.finRange n)).1) (G:SimpleGraph (Fin n)) (g:Represents (edgeVal (rowEdge rows)) G)
  (hg:G.Connected) (hn:2≤n) (hits:List (SerialHit h (Fin n))) (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z)
def emitFields : Option (Ω n z s)×ℕ := by
  let gate:=physicalGate H rows o z
  exact if y:gate.1=true then
    let rt:=tagCells rows o z
    dispatchPair (Executable.rawNodes z.2.key).head? rt.1 (none,gate.2+rt.2+5) fun r t er et=>
      let v:=cooked rows o z t (z.2.key.pegTag r) et (gate_row H rows o z s hz G g y)
      let a:=recordCase rows o z hits hr hz G g hg hn F r t er et v
      let q:=useWidth n (fixedNamePower h) (put a s (fieldHost H rows o z hz y))
      (some q.1,gate.2+rt.2+q.2+8)
  else (none,gate.2+3)
theorem emitFields_hit (y:(physicalGate H rows o z).1=true) (r:z.2.key.Nodes) (t:TagTable z.2.key n)
    (er:(Executable.rawNodes z.2.key).head?=some r) (et:(tagCells rows o z).1=some t) :
    let v:=cooked rows o z t (z.2.key.pegTag r) et (gate_row H rows o z s hz G g y)
    let a:=recordCase rows o z hits hr hz G g hg hn F r t er et v
    let out:=put a s (fieldHost H rows o z hz y) a.d rfl
    emitFields H put rows o z s hr hz G g hg hn hits F=
      (some out.1,(physicalGate H rows o z).2+(tagCells rows o z).2+((widthMeter n (fixedNamePower h)).2+out.2+3)+8) := by
  let v:=cooked rows o z t (z.2.key.pegTag r) et (gate_row H rows o z s hz G g y)
  let a:=recordCase rows o z hits hr hz G g hg hn F r t er et v
  simp only [emitFields,dite_eq_left y,dispatchPair_hit er et]
  exact congrArg (fun q : Ω n z s×ℕ => (some q.1,(physicalGate H rows o z).2+(tagCells rows o z).2+q.2+8))
    (useWidth_exact n (fixedNamePower h) (put a s (fieldHost H rows o z hz y)))
theorem emitFields_state :
    (emitFields H put rows o z s hr hz G g hg hn hits F).1.isSome=
    (program (H₀:=H) (edgeVal (rowEdge rows)) o (List.finRange n) List.mem_finRange ⟨serialMean o z,s⟩).isSome := by
  let i:Input h (Fin n):=⟨serialMean o z,s⟩
  have P:=physical_gate_exact H rows o z hz s G g
  by_cases y:(physicalGate H rows o z).1=true
  · obtain ⟨w,W⟩:=gate_row H rows o z s hz G g y
    obtain ⟨r,t,he,ht,_⟩:=accepted_tags rows o z w W
    rw [emitFields_hit H put rows o z s hr hz G g hg hn hits F y r t he ht]
    exact (P.mp y).symm
  · simp only [emitFields,dite_eq_right y,Option.isSome_none]
    exact (Bool.eq_false_iff.mpr (fun k=>y (P.mpr k))).symm
theorem field_fee (pay:ℕ) (Q:∀(a:PriceCase h (fixedNamePower h)) (s:a.z.2.key.Script) (p:HostPass H a.z.2.key),
    (put a s p a.d rfl).2≤(a.n+2)^pay) :
    (emitFields H put rows o z s hr hz G g hg hn hits F).2≤candidateFee h n+tableCap h n+
      (widthMeter n (fixedNamePower h)).2+(n+2)^pay+11 := by
  have P:=candidate_work H rows o z hr hz
  have U:=tagCells_cost rows o z hr hz
  by_cases y:(physicalGate H rows o z).1=true
  · obtain ⟨w,W⟩:=gate_row H rows o z s hz G g y
    obtain ⟨r,t,he,ht,_⟩:=accepted_tags rows o z w W
    let v:=cooked rows o z t (z.2.key.pegTag r) ht (gate_row H rows o z s hz G g y)
    let a:=recordCase rows o z hits hr hz G g hg hn F r t he ht v
    let cost:=(put a s (fieldHost H rows o z hz y) a.d rfl).2
    have V:cost≤(n+2)^pay:=Q a s _
    rw [emitFields_hit H put rows o z s hr hz G g hg hn hits F y r t he ht]
    change (physicalGate H rows o z).2+(tagCells rows o z).2+((widthMeter n (fixedNamePower h)).2+cost+3)+8≤_
    omega
  · simp only [emitFields,dite_eq_right y];omega
#print axioms emitFields_state
#print axioms emitFields_hit
#print axioms field_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

