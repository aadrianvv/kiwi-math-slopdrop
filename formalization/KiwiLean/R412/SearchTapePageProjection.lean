import KiwiLean.R412.SearchTapePageRunner
import KiwiLean.R412.SearchUnchargedSubmission

/-! Literal composition of the printed LP solve, retained clock, public
report, real last random padding, and the original terminal checker. All
three guard outcomes are transported, including invalid or losing rows. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Perturbation Perturbation.Exact Shifts.Exact Adaptive Adaptive.ExactLP PrivateGrid Routing
open Stretch.Cone.Run Routing.Scheme.Catalogue.Junctions
variable {X I E A F Λ L ι V Y Z U:Type} {O:Type*}
  [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype Λ]
  [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype V] [DecidableEq V]
  {M N m l k T t:ℕ} {n:E→ℕ}
  (J:Blueprint X E A F Z) (W:Menu X I E Λ) (B:Tables X I L E N m n)
  (aux:Finset X) (D:Diagram Y F) (host:Y→X⊕Z) (g:Adj V) (emb:V→X⊕Z)
set_option quotPrecheck false
local notation "endStep" => J.finalAnswer W B aux D host g emb
local notation "paintStep" => J.afterPaint W B aux D host g emb
local notation "observe" => J.outputObserved W B aux D host g emb
local notation "scriptOut" => Frame (X⊕Z) F×ℚ

theorem afterPaint_chain (hm:0<M) (r:Report X E M m) (u:Blocks X l M t) (σ:Slots X E l M→Fin k)
    (out:scriptOut→O):
    chainGuard (Menu.tryPaint B hm (some r) u) (fun v=>mapPublic out (endStep (some r) (some v) σ))=
      mapPublic out (paintStep hm (some r) u σ):=by
  cases h:Menu.tryPaint B hm (some r) u with
  | none=>simp only [chainGuard,Blueprint.afterPaint,h,Option.bind_none,mapPublic,Option.map_none]
  | some v=>cases v with
    | none=>simp only [chainGuard,Blueprint.afterPaint,h,Option.bind_some];rfl
    | some v=>simp only [chainGuard,Blueprint.afterPaint,h,Option.bind_some]

theorem post_page_reads (c:ClockCart X I m) (dev:ReportDevice X I E L N m n) (hm:0<M)
    (cmp:Fin (l+4)→Fin (l+4)→Bool×ℕ) (cmpTrue:∀a b,(cmp a b).1=true↔a=b)
    (u:Blocks X l M t) (σ:Slots X E l M→Fin k) (bits:Fin (l+4)→Fin t→Fin M→X→Word×ℕ)
    (random:∀j k i x,value (bits j k i x).1=(u j k i x).val)
    (q:ActiveRecord (TapeStage X M) m) (fields:c.Reads q.1 (B.kit M q.1.point))
    (send:ReportStore X E→List (Fin (l+4)×SplitRows X M)→Guarded U×ℕ)
    (dec:U→O) (out:scriptOut→O)
    (truth:∀st,q.2=some st→let actual:=W.report B l ⟨q.1.point,some (st.mean hm c.eq (c.tag M)),0⟩ (st.mean hm c.eq (c.tag M))
      ((dev.reportSheet M l q.1 st).1).Reads c.eq dev.edge actual)
    (EV:dev.eq=c.eq)
    (terminal:∀st,q.2=some st→let r:=dev.reportSheet M l q.1 st
      let z:=checkedPaint hm c.xs c.root c.eq (c.tag M) bits (r.1.distance dev.eq)
      let actual:=W.report B l ⟨q.1.point,some (st.mean hm c.eq (c.tag M)),0⟩ (st.mean hm c.eq (c.tag M))
      ∀rows,z.1=some (some rows)→mapPublic dec (send r.1 rows).1=mapPublic out (endStep (some actual)
        (some (fun j i x=>(paintCell rows c.root cmp (c.tag M) j i x).1)) σ)):
    mapPublic dec (dev.post hm c.xs c.root c.eq (c.tag M) bits q send).1=
      mapPublic out (paintStep hm ((q.2.map (fun s=>s.mean hm c.eq (c.tag M))).map (fun s=>W.report B l ⟨q.1.point,some s,0⟩ s)) u σ):=by
  cases entry:q.2 with
  | none=>
    simp only [ReportDevice.post,entry,Option.map_none]
    rfl
  | some st=>
    let stage:=st.mean hm c.eq (c.tag M)
    let actual:=W.report B l ⟨q.1.point,some stage,0⟩ stage
    let r:=dev.reportSheet M l q.1 st
    let meaning:=fun (rows:List (Fin (l+4)×SplitRows X M)) j i x=>(paintCell rows c.root cmp (c.tag M) j i x).1
    let paint:=checkedPaint hm c.xs c.root c.eq (c.tag M) bits (r.1.distance dev.eq)
    have H:=truth st entry
    have rd:=checkedPaint_read hm B actual c.xs c.root fields.xs fields.cover fields.once c.eq (c.tag M) cmp fields.eq
      (bothKeys_eq ordinalTest c.eq ordinalTest_true fields.eq) cmpTrue bits (r.1.distance dev.eq) u random
      (fun x z=>EV.symm ▸ (H.dist x z).1.1) (fun x z=>EV.symm ▸ (H.dist x z).2)
    have link:=chainWire_read paint (send r.1) (fun v=>mapPublic out (endStep (some actual) (some v) σ))
      meaning dec (terminal st entry)
    change mapGuard meaning paint.1=Menu.tryPaint B hm (some actual) u at rd
    rw [rd] at link
    simpa only [ReportDevice.post,entry,Option.map_some] using
      link.trans (afterPaint_chain J W B aux D host g emb hm actual u σ out)

#print axioms afterPaint_chain
#print axioms post_page_reads
end KiwiLean.R412.BitWork
