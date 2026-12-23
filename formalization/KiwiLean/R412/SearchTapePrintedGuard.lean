import KiwiLean.R412.SearchTapeAdaptiveGate
import KiwiLean.R412.SearchTapePhysicalNamesBase

/-! The ordinary LP object used in the proof is not an input to the
machine. The only LP data are the physically printed ordered signed
rows, which may repeat names and may be infeasible. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive Adaptive.ExactLP PrivateGrid
variable {ι σ τ α β:Type} {m:ℕ}

def printedWordGate (m b A:ℕ) (rows:List RawLine) (inspect:TapeRow m→σ→Option (TapeRow m)×ℕ)
    (run:TapeRow m→α→Guarded σ×ℕ) (u:Fin (outer m A)→α) :=
  let names:=admitRows m rows;let c:=wordGate names.1 b A inspect run u
  (c.1,names.2+c.2+3)

theorem printedWordGate_view [Fintype ι] [DecidableEq ι] (P:System ι m) (o:List ι) (rows:List RawLine)
    (b A:ℕ) (table:linesView rows=namedView P o) (cover:∀i,i∈o) (box:P.box) (B:P.bits b)
    (inspect:TapeRow m→σ→Option (TapeRow m)×ℕ) (see:Point m→τ→Option (Point m)) (decode:σ→τ)
    (run:TapeRow m→α→Guarded σ×ℕ) (test:Point m→β→Guarded τ) (coins:α→β)
    (R:∀v:TapeRow m,v.ok→∀w,mapGuard decode (run v w).1=test v.point (coins w))
    (I:∀v:TapeRow m,v.ok→∀s,(inspect v s).1.map TapeRow.point=see v.point (decode s))
    (u:Fin (outer m A)→α) :
    mapGuard (ActiveRecord.view decode) (printedWordGate m b A rows inspect run u).1=
      unchargedGate (decision P o b) (oracle P o b) see A test (outer m A) (fun i=>coins (u i)) := by
  obtain ⟨e,H⟩:=physical_names P o rows table
  let Q:=occSystem P o e;let p:=(admitRows m rows).1
  have C:=admitRows_present rows Q H
  have z:=wordGate_view Q p b A C.1 C.2 inspect see decode run test coins R I u
  have ids:=admitRows_names (m:=m) rows
  change p.map Prod.fst=List.finRange rows.length at ids
  rw [ids] at z
  have G:=occ_region P o e cover
  have qb:Q.bits b:=fun i=>B _
  have qbox:Q.box:=fun x h=>box x ((G.point x).mpr h)
  let ord:=List.finRange rows.length
  have qp:=decision_spec (order:=ord) List.mem_finRange qbox qb
  have pp:=decision_spec (order:=o) cover box B
  have eq:decision Q ord b=decision P o b:=Bool.eq_iff_iff.mpr (qp.trans ((exists_congr G.point).symm.trans pp.symm))
  have sol (yes:decision Q ord b=true):oracle Q ord b=oracle P o b:=by
    obtain ⟨x,hx⟩:=qp.mp yes
    exact funext fun c=>(same_oracle G cover List.mem_finRange box qbox B qb c ((G.point x).mpr hx)).symm
  exact z.trans (unchargedGate_congr _ _ _ _ eq sol see A test _ _)

#print axioms physical_names
#print axioms printedWordGate_view
end KiwiLean.R412.BitWork
