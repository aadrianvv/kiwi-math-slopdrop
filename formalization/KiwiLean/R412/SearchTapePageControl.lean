import KiwiLean.R412.SearchTapePageProjection
import KiwiLean.R412.SearchTapePageGame

/-! No optimization witness is supplied to the page projection. It uses
the original printed row occurrences and performs the exact LP, and
equates the whole guarded result, not just its successful executions. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 260000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Perturbation Perturbation.Exact Shifts.Exact Adaptive Adaptive.ExactLP PrivateGrid Routing
open Stretch.Cone.Run Routing.Scheme.Catalogue.Junctions
variable {X I E A F Λ L ι V Y Z U:Type} {O:Type*}
  [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype Λ]
  [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype V] [DecidableEq V]
  {M N m l k T t:ℕ} {n:E→ℕ}
  (J:Blueprint X E A F Z) (W:Menu X I E Λ) (B:Tables X I L E N m n)
  (aux:Finset X) (D:Diagram Y F) (host:Y→X⊕Z) (g:Adj V) (emb:V→X⊕Z)
set_option quotPrecheck false
local notation "paintStep" => J.afterPaint W B aux D host g emb
local notation "observe" => J.outputObserved W B aux D host g emb
local notation "scriptOut" => Frame (X⊕Z) F×ℚ

theorem original_page_chain (hm:0<M) (q:Guarded (Point m×Option (Stage X M)))
    (d:Blocks X l M t) (σ:Slots X E l M→Fin k) (out:scriptOut→O):
    chainGuard q (fun v=>mapPublic out (paintStep hm (v.2.map (fun s=>W.report B l ⟨v.1,some s,0⟩ s)) d σ))=
      mapPublic out (observe hm q d σ):=by
  rcases q with _|(_|⟨v,_|s⟩) <;>rfl

theorem page_program_original (c:ClockCart X I m) (dev:ReportDevice X I E L N m n) (hm:0<M)
    (Q:c.Topology B M) (P:System ι m) (order:List ι) (cover:∀i,i∈order) (b:ℕ) (box:P.box) (hb:P.bits b)
    (raw:List RawLine) (R:linesView raw=namedView P order)
    (sh:SupplySheet X E (outer m (cutBound N (Fintype.card X))) M N l T t)
    (u:Supply X E M N m l k T t)
    (clock1:∀j i a z d x,value (sh.clockWord c.eq (j,i,some a,z,d,x)).1=(((u.1 j) i).1 a z d x).val)
    (clock2:∀j i z d x,value (sh.clockWord c.eq (j,i,none,z,d,x)).1=(((u.1 j) i).2 z d x).val)
    (send:ReportStore X E→List (Fin (l+4)×SplitRows X M)→Guarded U×ℕ) (dec:U→O) (out:scriptOut→O)
    (post:∀q,(c.attempt hm b (cutBound N (Fintype.card X)) raw sh).1=some (some q)→
      mapPublic dec (dev.post hm c.xs c.root c.eq (c.tag M) (fun j k i x=>sh.paintWord c.eq (j,k,i,x)) q send).1=
      mapPublic out (paintStep hm ((q.2.map (fun s=>s.mean hm c.eq (c.tag M))).map (fun s=>W.report B l ⟨q.1.point,some s,0⟩ s)) u.2.1 u.2.2)):
    mapPublic dec (pageAttempt c dev hm b (cutBound N (Fintype.card X)) raw sh send).1=
      mapPublic out (J.submit W B P order b c.root aux D host g emb hm u):=by
  let gate:=c.attempt hm b (cutBound N (Fintype.card X)) raw sh
  let state:=ActiveRecord.view (m:=m) (fun s:TapeStage X M=>s.mean hm c.eq (c.tag M))
  let p:=fun z=>dev.post hm c.xs c.root c.eq (c.tag M) (fun j k i x=>sh.paintWord c.eq (j,k,i,x)) z send
  let f:=fun (v:Point m×Option (Stage X M))=>mapPublic out (paintStep hm
    (v.2.map (fun a=>W.report B l ⟨v.1,some a,0⟩ a)) u.2.1 u.2.2)
  have link:=chainWire_read gate p f state dec post
  have ctl:=c.attempt_reads hm B Q P order cover b box hb raw R (cutBound N (Fintype.card X)) rfl sh u.1 clock1 clock2
  change mapGuard state gate.1=_ at ctl
  rw [ctl] at link
  rw [J.submit_projection W B P order b c.root aux D host g emb hm u,
    RandomClock.readGuard P order cover b B.coor B.vertices (B.kit M) c.root hm u.1]
  exact link.trans (original_page_chain J W B aux D host g emb hm _ u.2.1 u.2.2 out)
#print axioms page_program_original
end KiwiLean.R412.BitWork
