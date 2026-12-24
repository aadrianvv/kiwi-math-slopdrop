import KiwiLean.R412.SearchTapePacketTransport
import KiwiLean.R412.SearchTapePageLawTypes
/-! Read back the candidate *at its physical array address*. The empty
slot permanently rejects; all three generic array laws are separated
before specializing to the actual emitted deck. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 150000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run Spread
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
variable (bits:Word) (pages:List (ActualPage H h n))
local notation "f" => fieldRun (deckWidth pages) (deckRun pages (physicalSubmit bits))
theorem packet_retry_generic
    (P:∀(i:Fin pages.length) (m:PageMeta H pages[i].1.1 pages[i].1.2.1) (r:List RawLine),
      pages[i].2=some (m,r)→prob (fun v:CoinField m.regs.fairBits=>(m.tryPositive r (List.ofFn v) (m.storedSubmit bits)).1=none)≤7/8):
    ∀i,prob (fun v=>(f i v).1=none)≤7/8:=by
  classical
  intro i
  cases t:pages[i].2 with
  | none=>
    have Z (v:CoinField (deckWidth pages i).1):(f i v).1=some none:=empty_run pages bits i t (List.ofFn v)
    have E:(fun v=>(f i v).1=none)=(fun _=>False):=by
      funext v;apply propext;rw [Z v];simp
    rw [E,prob_indicator];simp;norm_num
  | some q=>
    obtain ⟨m,r⟩:=q
    exact positive_retry pages bits i m r t (P i m r t)

theorem packet_valid_generic (pred:WireOffer DiskFrame→Prop)
    (P:∀(i:Fin pages.length) (m:PageMeta H pages[i].1.1 pages[i].1.2.1) (r:List RawLine),
      pages[i].2=some (m,r)→∀(v:CoinField m.regs.fairBits)(u:WireOffer DiskFrame),
      (m.tryPositive r (List.ofFn v) (m.storedSubmit bits)).1=some (some u)→pred u):
    ∀i v p,(f i v).1=some (some p)→pred p:=by
  classical
  intro i v p hit
  cases t:pages[i].2 with
  | none=>
    have Z:(f i v).1=some none:=empty_run pages bits i t (List.ofFn v)
    rw [Z] at hit;simp at hit
  | some q=>
    obtain ⟨m,r⟩:=q
    exact positive_valid_all pages bits i m r t pred (P i m r t) v p hit

theorem packet_good_generic (pred:WireOffer DiskFrame→Prop)
    (win:∃(i:Fin pages.length)(m:PageMeta H pages[i].1.1 pages[i].1.2.1)(r:List RawLine),
       pages[i].2=some (m,r) ∧ ∀(v:CoinField m.regs.fairBits),(m.tryPositive r (List.ofFn v) (m.storedSubmit bits)).1≠none→
       ∃u,(m.tryPositive r (List.ofFn v) (m.storedSubmit bits)).1=some (some u) ∧ pred u):
    ∃i,∀v,(f i v).1≠none→∃p,(f i v).1=some (some p) ∧ pred p:=by
  obtain ⟨i,m,r,yes,good⟩:=win
  refine ⟨i,?_⟩;intro v live
  exact positive_good_all pages bits i m r yes pred good v live
#print axioms packet_retry_generic
#print axioms packet_valid_generic
#print axioms packet_good_generic
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
