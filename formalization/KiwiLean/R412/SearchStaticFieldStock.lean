import KiwiLean.R412.SearchStaticInputStock
import KiwiLean.R412.SearchStaticEmitFields
import KiwiLean.R412.SearchStaticWords
/-! Bind the metered universal candidate forest to row-major source bits
once. Row receipts are dependent but erased; the only stored arrays are
the actual source adjacency cells and physically printed forest deck. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter
universe u
variable {h n:ℕ} {V E:Type}
variable {bits:List Bool} {L:SourceLaws n bits} {o:Fin n}
abbrev FieldPage (Ω:FieldMode.{u} h) (n:ℕ) := Sigma (fun v:RawPage h (Fin n)=>Option (Ω n v.1 v.2.1))
variable (H:Diagram V E) {Ω:FieldMode.{u} h} (put:FieldPut H Ω) (a:InputStock h n bits L o)
  (con:(sourceGraph n bits L).Connected) (hn:2≤n) (c:{u//u∈a.deck})
def fieldOne (r:c.val.1.2.key.Script×ℕ) : FieldPage Ω n×ℕ :=
  let v:=emitFields H put a.rows o c.val.1 r.1 a.cells (a.row c.val c.property) _ a.graph con hn c.val.2 (a.tree c.val c.property)
  (⟨⟨c.val.1,r⟩,v.1⟩,v.2+3)
def fieldScripts : List (FieldPage Ω n)×ℕ :=
  let s:=stampRecords 0 c.val.1.2.key.scripts;let t:=fieldMap (fieldOne H put a con hn c) s.1;(t.1,s.2+t.2+3)
theorem fieldScripts_order :
    (fieldScripts H put a con hn c).1.map (fun p=>(inputOf o p.1,p.2.isSome))=
    c.val.1.2.key.scripts.map (fun s=>let i:Input h (Fin n):=⟨serialMean o c.val.1,s⟩
      (i,(program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange i).isSome)) := by
  let f:=fun s:c.val.1.2.key.Script=>let i:Input h (Fin n):=⟨serialMean o c.val.1,s⟩
    (i,(program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange i).isSome)
  simp only [fieldScripts,fieldMap_val,fieldOne,stampRecords_val,List.map_map,Function.comp_def,emitFields_state,a.truth]
  change c.val.1.2.key.scripts.zipIdx.map (fun p=>f p.1)=c.val.1.2.key.scripts.map f
  calc _ = (c.val.1.2.key.scripts.zipIdx.map Prod.fst).map f := by rw [List.map_map];rfl
       _ = _ := by rw [List.zipIdx_map_fst]
def pageCaseFee (h pay n:ℕ) := candidateFee h n+tableCap h n+(widthMeter n (fixedNamePower h)).2+(n+2)^pay+11
def scriptCaseFee (h p:ℕ) := (5*scriptBound h+1)+(1+scriptBound h*(p+3+4))+3
theorem fieldScripts_fee (k:ℕ) (Q:∀(b:PriceCase h (fixedNamePower h)) (s:b.z.2.key.Script) (u:HostPass H b.z.2.key),
    (put b s u b.d rfl).2≤(b.n+2)^k) :
    (fieldScripts H put a con hn c).2≤scriptCaseFee h (pageCaseFee h k n) ∧
      (fieldScripts H put a con hn c).1.length≤scriptBound h := by
  let l:=c.val.1.2.key.scripts;let z:=stampRecords 0 l;let f:=fieldOne H put a con hn c
  have B:l.length≤scriptBound h:=Finset.le_sup (f:=fun a:Shape h=>a.scripts.length) (Finset.mem_univ _)
  have Z:z.1.length=l.length:=by simp [z,stampRecords_val]
  have F (r:c.val.1.2.key.Script×ℕ) : (f r).2≤pageCaseFee h k n+3:=
    Nat.add_le_add_right (field_fee H put a.rows o c.val.1 r.1 a.cells (a.row _ c.property) _ a.graph con hn _ (a.tree _ c.property) k Q) 3
  have T:=fieldMap_work f z.1 _ (fun r _=>F r)
  have S:z.2≤5*scriptBound h+1:=(stampRecords_cost 0 l).le.trans (by gcongr)
  rw [Z] at T
  have U:(fieldMap f z.1).2≤1+scriptBound h*(pageCaseFee h k n+3+4):=T.trans (by gcongr)
  exact ⟨Nat.add_le_add_right (Nat.add_le_add S U) 3,(show (fieldMap f z.1).1.length=l.length from by rw [fieldMap_val,List.length_map,Z]).le.trans B⟩
#print axioms fieldScripts_order
#print axioms fieldScripts_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

