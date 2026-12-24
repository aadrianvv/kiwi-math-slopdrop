import KiwiLean.R412.SearchTapeSubmissionWidth
import KiwiLean.R412.SearchTapeGraphRounds
import KiwiLean.R412.SearchTapeFlatHistory

/-! Every *final* wire offer, including those from geometrically invalid
guesses, has a well-formed rational price of polynomial bit width. There
is no requirement that a candidate lives, is a winner or is feasible. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 180000
noncomputable section
namespace KiwiLean.R412.BitWork
open PrivateGrid Adaptive
variable {A B:Type}
theorem chainWire_sized (r:Guarded A×ℕ) (f:A→Guarded (WireOffer B)×ℕ) (K:ℕ)
    (F:∀a,Sized K (f a).1):Sized K (chainWire r f).1:=by
  rcases E:r.1 with _|(_|a)
  · simp [Sized,chainWire,E]
  · simp [Sized,chainWire,E]
  simpa only [chainWire,E] using F a
variable {X I E L:Type} {m M N l t T:ℕ} {n:E→ℕ}
theorem afterPage_sized (c:ClockCart X I m) (p:ReportDevice X I E L N m n) (hm:0<M) (b A':ℕ) (row:List RawLine)
    (sh:SupplySheet X E (outer m A') M N l T t)
    (send:ReportStore X E→List (Fin (l+4)×SplitRows X M)→Guarded (WireOffer B)×ℕ) (K:ℕ) (S:∀r rows,Sized K (send r rows).1):
    Sized K (pageAttempt c p hm b A' row sh send).1:=by
  apply chainWire_sized
  intro q
  cases v:q.2 with
  | none=>simp only [ReportDevice.post,v,Sized,Option.some.injEq,reduceCtorEq,false_implies,implies_true]
  | some st=>
    simp only [ReportDevice.post,v]
    apply chainWire_sized;apply S
end KiwiLean.R412.BitWork
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Adaptive
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    {z:SerialCell h (Fin n)} {s:z.2.key.Script}
theorem real_positive_sized (m:PageMeta H z s) (raw:List RawLine) (word bits:Word):
    Sized (PageMeta.topPriceWidth H h n) (m.tryPositive raw word (m.storedSubmit bits)).1:=by
  by_cases ok:0<m.regs.M
  · rw [m.tryPositive_run raw word (m.storedSubmit bits) ok]
    apply afterPage_sized;exact m.real_submit_sized bits _
  rw [m.tryPositive_reject raw word (m.storedSubmit bits) ok];simp [Sized]
theorem all_fields_sized (p:List (ActualPage H h n)) (bits:Word) (i:Fin p.length) (u:CoinField (deckWidth p i).1):
    Sized (PageMeta.topPriceWidth H h n) (fieldRun (deckWidth p) (deckRun p (physicalSubmit bits)) i u).1:=by
  change Sized _ (deckRun p (physicalSubmit bits) i (List.ofFn u)).1
  rw [deckRun_read]
  unfold printedRun
  split
  · simp [Sized]
  · rename_i imageV raw _
    exact real_positive_sized imageV raw (List.ofFn u) bits

theorem archive_price_growth (h:ℕ):Growth (id:ℕ→ℕ) (fun n=>PageMeta.topPriceWidth H h n):=by
  let v:=Growing.source (id:ℕ→ℕ);let b:Growing (id:ℕ→ℕ):=⟨fun _=>bookSize H h,VisitGrowth.const _⟩
  let x:=v+(⟨fun _=>4*h,VisitGrowth.const _⟩:Growing (id:ℕ→ℕ))
  apply (3*(v+(x+b)*x+3)+1).bound.mono
  intro n
  change 3*(max n ((n+4*h+bookSize H h)*(n+4*h))+3)+1≤
    3*(n+(n+4*h+bookSize H h)*(n+4*h)+3)+1
  omega
#print axioms real_positive_sized
#print axioms all_fields_sized
#print axioms archive_price_growth
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
