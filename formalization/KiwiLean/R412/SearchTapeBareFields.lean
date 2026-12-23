import KiwiLean.R412.SearchTapeBarePageLaws
/-! Read back the candidate *at its physical array address*. The
default empty slot is a permanent reject, not a random retry; the
selected winning address need not be known to the algorithm. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 260000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
variable (ps:List (ActualPage H h n)) (bits:Word) (i:Fin ps.length)
set_option quotPrecheck false
local notation "call" => fieldRun (deckWidth ps) (deckRun ps (physicalSubmit bits)) i
theorem empty_run (no:ps[i].2=none) (word:Word):
    (deckRun ps (physicalSubmit bits) i word).1=some none:=by
  rw [deckRun_read];simp only [printedRun,no]
theorem positive_width (m:PageMeta H ps[i].1.1 ps[i].1.2.1) (r:List RawLine) (yes:ps[i].2=some (m,r)):
    (deckWidth ps i).1=m.regs.fairBits:=by
  rw [deckWidth_read];simp only [printedWidth,yes]
theorem positive_draw (m:PageMeta H ps[i].1.1 ps[i].1.2.1) (r:List RawLine) (yes:ps[i].2=some (m,r))
    (v:CoinField (deckWidth ps i).1):
    (call v).1=(m.tryPositive r (List.ofFn (alignCoins (positive_width ps i m r yes) v)) (m.storedSubmit bits)).1:=by
  rw [alignBits];change (deckRun ps (physicalSubmit bits) i _).1=_
  rw [deckRun_read];simp only [printedRun,physicalSubmit,yes]

variable [DecidableEq E] [Nonempty E]
theorem bare_packet_laws (hh:H.Whole) (L:SourceLaws n bits) (len:bits.length=n^2)
    (hn:2≤n)(con:(sourceGraph n bits L).Connected)
    (all:AllReceipts H (100*(1+Fintype.card V+Fintype.card E)^2)):
    let G:=sourceGraph n bits L;let h:=100*(1+Fintype.card V+Fintype.card E)^2
    let pages:=(bareCode H h n bits L len hn con).1;let width:=deckWidth pages
    let f:=fieldRun width (deckRun pages (physicalSubmit bits))
    (∀i,prob (fun v=>(f i v).1=none)≤7/8) ∧
    (∀i v p,(f i v).1=some (some p)→(p.1.interpret n).Valid H G p.2.read) ∧
    ∃i,∀v,(f i v).1≠none→∃p,(f i v).1=some (some p) ∧ (p.2.read:ℝ)≤2*price h*H.optimum G*Real.log (2*(n:ℝ))^31:=by
  classical
  intro G h pages width f
  have P (i:Fin pages.length) (m:PageMeta H pages[i].1.1 pages[i].1.2.1) (raw:List RawLine)
      (yes:pages[i].2=some (m,raw)):=bare_page_claims all bits L len hn con pages[i] (List.getElem_mem ..) m raw yes
  constructor
  · intro i
    cases t:pages[i].2 with
    | none=>
      have E:(fun v=>(f i v).1=none)=(fun _=>False):=by
        funext v;apply propext;rw [show (f i v).1=some none from empty_run pages bits i t (List.ofFn v)];simp
      rw [E];simp [prob]
    | some q=>
      obtain ⟨m,r⟩:=q
      obtain ⟨_,_,u⟩:=P i m r t
      let e:=alignCoins (positive_width pages i m r t)
      let pred:=fun v:CoinField m.regs.fairBits=>(m.tryPositive r (List.ofFn v) (m.storedSubmit bits)).1=none
      have E:(fun v=>(f i v).1=none)=(fun v=>pred (e v)):=funext fun v=>congrArg (·=none) (positive_draw pages bits i m r t v)
      rw [E,prob_transport e pred];exact u.retry
  constructor
  · intro i v p hit
    cases t:pages[i].2 with
    | none=>rw [show (f i v).1=some none from empty_run pages bits i t (List.ofFn v)] at hit;simp at hit
    | some q=>
      obtain ⟨m,r⟩:=q;obtain ⟨_,_,u⟩:=P i m r t
      exact u.valid G (source_is_read n bits L) con _ p ((positive_draw pages bits i m r t v).symm.trans hit)
  obtain ⟨page,mem,m,raw,C,yes,_,old,win⟩:=bare_winning_cell H hh n bits L len hn con
  obtain ⟨i,picked⟩:=List.mem_iff_get.mp mem
  subst page
  obtain ⟨a,ok,law⟩:=P i m raw yes
  have eq:a=C:=Option.some.inj (ok.symm.trans old)
  refine ⟨i,?_⟩;intro v live
  have z:=positive_draw pages bits i m raw yes v
  obtain ⟨p,hp,cost⟩:=law.good _ (eq.symm ▸ win) _ (z ▸ live)
  exact ⟨p,z.trans hp,cost⟩
#print axioms positive_draw
#print axioms bare_packet_laws
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
