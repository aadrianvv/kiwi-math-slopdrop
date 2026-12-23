import KiwiLean.R412.SearchTapePositiveRunner
import KiwiLean.R412.SearchTapePageAddress
import KiwiLean.R412.SearchStaticJointMachine
import KiwiLean.R412.SearchStaticClockExtraction
import KiwiLean.R412.SearchTapeFlatExpectation

/-! The dynamic dispatcher traverses the actual physical output pages,
including absent frames. Both addressing the row and obtaining its fair
packet width are paid. Exhaustive chronological laps consume one flat word
rather than a black-box sampler for the family of row-dependent fields. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Adaptive PrivateGrid
variable {h n:ℕ} {V E O:Type} [Fintype V] [Fintype E] {H:Diagram V E}
abbrev ActualPage (H:Diagram V E) (h n:ℕ):=FieldPage (JointField H h) n
abbrev SubmitAll (H:Diagram V E) (h n:ℕ) (O:Type):=
  ∀(z:SerialCell h (Fin n)) (s:z.2.key.Script) (imageV:PageMeta H z s),imageV.PaperSubmit O

def printedWidth (page:ActualPage H h n):ℕ×ℕ:=
  match page.2 with
  | none=>(0,2)
  | some (p,_)=>let r:=readSupplyRegisters p;(r.1.2.fairBits,r.2+3)
def printedRun (send:SubmitAll H h n O) (page:ActualPage H h n) (coin:Word):Guarded O×ℕ:=
  match page.2 with
  | none=>(some none,2)
  | some (imageV,raw)=>let a:=imageV.tryPositive raw coin (send page.1.1 page.1.2.1 imageV);(a.1,a.2+3)

def deckWidth (pages:List (ActualPage H h n)) (i:Fin pages.length):ℕ×ℕ:=
  let a:=readRecord pages i;let q:=printedWidth a.1;(q.1,a.2+q.2+3)
def deckRun (pages:List (ActualPage H h n)) (send:SubmitAll H h n O) (i:Fin pages.length) (coin:Word):Guarded O×ℕ:=
  let a:=readRecord pages i;let q:=printedRun send a.1 coin;(q.1,a.2+q.2+3)
omit [Fintype V] [Fintype E] in
theorem deckWidth_read (pages:List (ActualPage H h n)) (i:Fin pages.length):
    (deckWidth pages i).1=(printedWidth pages[i]).1:=congrArg (fun p=>(printedWidth p).1) (readRecord_val pages i)
omit [Fintype V] [Fintype E] in
theorem deckRun_read (pages:List (ActualPage H h n)) (send:SubmitAll H h n O) (i:Fin pages.length) (coin:Word):
    (deckRun pages send i coin).1=(printedRun send pages[i] coin).1 :=
  congrArg (fun p=>(printedRun send p coin).1) (readRecord_val pages i)
omit [Fintype V] [Fintype E] in
theorem deckWidth_toll (pages:List (ActualPage H h n)) (i:Fin pages.length):
    (deckWidth pages i).2≤refBill pages.length+(printedWidth pages[i]).2+3:=by
  change (readRecord pages i).2+(printedWidth (readRecord pages i).1).2+3≤_
  rw [readRecord_val];exact Nat.add_le_add_right (Nat.add_le_add_right (readRecord_fee pages i) _) 3
omit [Fintype V] [Fintype E] in
theorem deckRun_toll (pages:List (ActualPage H h n)) (send:SubmitAll H h n O) (i:Fin pages.length) (coin:Word):
    (deckRun pages send i coin).2≤refBill pages.length+(printedRun send pages[i] coin).2+3:=by
  change (readRecord pages i).2+(printedRun send (readRecord pages i).1 coin).2+3≤_
  rw [readRecord_val];exact Nat.add_le_add_right (Nat.add_le_add_right (readRecord_fee pages i) _) 3
#print axioms deckWidth_read
#print axioms deckRun_read
#print axioms deckRun_toll
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
