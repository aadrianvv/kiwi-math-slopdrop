import KiwiLean.R412.SearchTapePageLawTypes
import KiwiLean.R412.SearchTapePacketFromClaims
/-! Read back the candidate *at its physical array address*. The
default empty slot is a permanent reject, not a random retry; the
selected winning address need not be known to the algorithm. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 220000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run Spread
open scoped Classical
attribute [local irreducible] bareCode sourceScan copyU Code.Wins PageMeta.tryPositive
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
variable (bits:Word)
variable [DecidableEq E] [Nonempty E]
theorem packet_laws_of_claims (hh:H.Whole) (L:SourceLaws n bits) (len:bits.length=n^2)
    (hn:2≤n)(con:(sourceGraph n bits L).Connected)
    (all:OriginalClaims H (100*(1+Fintype.card V+Fintype.card E)^2)):
    let G:=sourceGraph n bits L;let h:=100*(1+Fintype.card V+Fintype.card E)^2
    let pages:=(bareCode H h n bits L len hn con).1;let width:=deckWidth pages
    let f:=fieldRun width (deckRun pages (physicalSubmit bits))
    (∀i,prob (fun v=>(f i v).1=none)≤7/8) ∧
    (∀i v p,(f i v).1=some (some p)→(p.1.interpret n).Valid H G p.2.read) ∧
    ∃i,∀v,(f i v).1≠none→∃p,(f i v).1=some (some p) ∧ (p.2.read:ℝ)≤2*price h*H.optimum G*Real.log (2*(n:ℝ))^31:=by
  classical
  intro G h pages width f
  let run:=fun r:RawPage h (Fin n)=>program (H₀:=H) (flatAdj bits) (firstVertex n hn) (List.finRange n) List.mem_finRange (inputOf (firstVertex n hn) r)
  have P (i:Fin pages.length) (m:PageMeta H pages[i].1.1 pages[i].1.2.1) (raw:List RawLine)
      (yes:pages[i].2=some (m,raw)):∃C:Code (Fin n) H,run pages[i].1=some C ∧ PageClaims bits m raw C:=
    all n bits L len hn con pages[i] (List.getElem_mem ..) m raw yes
  have win:∃page∈pages,∃(m:PageMeta H page.1.1 page.1.2.1)(r:List RawLine)(C:Code (Fin n) H),
      page.2=some (m,r) ∧ run page.1=some C ∧ C.Wins (flatAdj bits) (2*price h*H.optimum G*Real.log (2*(n:ℝ))^31):=by
    obtain ⟨page,mem,m,raw,C,yes,_,old,good⟩:=bare_winning_cell H hh n bits L len hn con
    exact ⟨page,mem,m,raw,C,yes,old,good⟩
  exact packet_laws_from_claims bits pages G (source_is_read n bits L) con _ run P win
#print axioms packet_laws_of_claims
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
