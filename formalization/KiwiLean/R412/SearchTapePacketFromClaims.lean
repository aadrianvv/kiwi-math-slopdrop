import KiwiLean.R412.SearchTapePageLawTypes
import KiwiLean.R412.SearchTapePacketGeneric
import KiwiLean.R412.SearchTapePacketClaimPrice
/-! Read back the candidate *at its physical array address*. The
default empty slot is a permanent reject, not a random retry; the
selected winning address need not be known to the algorithm. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 260000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run Spread
open scoped Classical
attribute [local irreducible] sourceScan copyU Code.Wins PageMeta.tryPositive
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
variable (bits:Word)
variable [DecidableEq E] [Nonempty E]
omit [Nonempty E] in
theorem packet_laws_from_claims (pages:List (ActualPage H h n)) (G:SimpleGraph (Fin n))
    (rep:Represents (flatAdj bits) G) (con:G.Connected) (K:ℝ)
    (run:RawPage h (Fin n)→Option (Code (Fin n) H))
    (P:∀(i:Fin pages.length)(m:PageMeta H pages[i].1.1 pages[i].1.2.1)(r:List RawLine),pages[i].2=some (m,r)→
      ∃C:Code (Fin n) H,run pages[i].1=some C ∧ PageClaims bits m r C)
    (win0:∃page∈pages,∃(m:PageMeta H page.1.1 page.1.2.1)(r:List RawLine)(C:Code (Fin n) H),
      page.2=some (m,r) ∧ run page.1=some C ∧ C.Wins (flatAdj bits) K):
    let width:=deckWidth pages
    let f:=fieldRun width (deckRun pages (physicalSubmit bits))
    (∀i,prob (fun v=>(f i v).1=none)≤7/8) ∧
    (∀i v p,(f i v).1=some (some p)→(p.1.interpret n).Valid H G p.2.read) ∧
    ∃i,∀v,(f i v).1≠none→∃p,(f i v).1=some (some p) ∧ (p.2.read:ℝ)≤K:=by
  classical
  intro width f
  have retry (i:Fin pages.length) (m:PageMeta H pages[i].1.1 pages[i].1.2.1) (r:List RawLine)
      (yes:pages[i].2=some (m,r)):prob (fun v:CoinField m.regs.fairBits=>(m.tryPositive r (List.ofFn v) (m.storedSubmit bits)).1=none)≤7/8:=by
    obtain ⟨_,_,law⟩:=P i m r yes
    exact law.retry
  have sound (i:Fin pages.length) (m:PageMeta H pages[i].1.1 pages[i].1.2.1) (r:List RawLine)
      (yes:pages[i].2=some (m,r)):
      ∀(v:CoinField m.regs.fairBits)(u:WireOffer DiskFrame),(m.tryPositive r (List.ofFn v) (m.storedSubmit bits)).1=some (some u)→(u.1.interpret n).Valid H G u.2.read:=by
    obtain ⟨_,_,law⟩:=P i m r yes
    exact law.valid G rep con
  have w:∃(i:Fin pages.length)(m:PageMeta H pages[i].1.1 pages[i].1.2.1)(r:List RawLine)(C:Code (Fin n) H),
       pages[i].2=some (m,r) ∧ PageClaims bits m r C ∧ C.Wins (flatAdj bits) (K):=by
    obtain ⟨page,mem,m,raw,C,yes,old,win⟩:=win0
    obtain ⟨i,picked⟩:=List.mem_iff_get.mp mem
    subst page
    obtain ⟨a,ok,law⟩:=P i m raw yes
    have eq:a=C:=Option.some.inj (ok.symm.trans old)
    subst a
    exact ⟨i,m,raw,C,yes,law,win⟩
  have ww:∃(i:Fin pages.length)(m:PageMeta H pages[i].1.1 pages[i].1.2.1)(r:List RawLine),
       pages[i].2=some (m,r) ∧ ∀(v:CoinField m.regs.fairBits),(m.tryPositive r (List.ofFn v) (m.storedSubmit bits)).1≠none→
       ∃u,(m.tryPositive r (List.ofFn v) (m.storedSubmit bits)).1=some (some u) ∧ (u.2.read:ℝ)≤K:=by
    obtain ⟨i,m,r,C,yes,law,good⟩:=w
    refine ⟨i,m,r,yes,?_⟩
    exact @pageClaim_price h n V E ‹Fintype V› ‹Fintype E› H ‹DecidableEq E› pages[i].1.1 pages[i].1.2.1 bits m r C law K good
  refine ⟨packet_retry_generic bits pages retry,?_⟩
  refine ⟨packet_valid_generic bits pages (fun p=>(p.1.interpret n).Valid H G p.2.read) sound,?_⟩
  exact packet_good_generic bits pages (fun p=>(p.2.read:ℝ)≤K) ww
#print axioms packet_laws_from_claims
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
