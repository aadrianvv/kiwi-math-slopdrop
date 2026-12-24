import KiwiLean.R412.SearchTerminalPagePublish
import KiwiLean.R412.SearchTapePublishedPrice
import KiwiLean.R412.SearchTapeStoredSender

/-! No caller-supplied bound on the rational price of a positive page.
Regardless of LP, paint and terminal permit, each archivist can publish
only a ratio of actual finite distances on the checked weighted net. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option linter.unusedSectionVars false
set_option maxHeartbeats 230000
noncomputable section
namespace KiwiLean.R412.BitWork
open Routing Perturbation Perturbation.Exact Bump.Exact Stretch.Cone.Run PrivateGrid Adaptive
open Routing.Diagram.Search.StaticMeter Routing.Diagram.Search.ForestMeter
open scoped Classical
variable {h n : ℕ} {V E : Type} [Fintype V] [Fintype E] {H : Diagram V E}
variable {z : SerialCell h (Fin n)} {scr : z.2.key.Script}
theorem pageTerminal_sized (page : PageMeta H z scr)
    (d : OrdinalPage (z.2.key.Points (X:=Fin n)) page.I z.2.key.Cells)
    (report : ReportStore (z.2.key.Points (X:=Fin n)) z.2.key.Cells)
    (eq : z.2.key.Points (X:=Fin n)→z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (edge : z.2.key.Cells→z.2.key.Cells→Bool×ℕ)
    {M f y t : ℕ} (a : FinishArrays d.xs.data.length d.es.data.length f y t n)
    (rows : List (Fin (page.head.l+4)×SplitRows (z.2.key.Points (X:=Fin n)) M))
    (root : z.2.key.Points (X:=Fin n))
    (cmp : Fin (page.head.l+4)→Fin (page.head.l+4)→Bool×ℕ)
    (tag : Fin M×z.2.key.Points (X:=Fin n)→Fin M×z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (sb : FinBook (Slots (z.2.key.Points (X:=Fin n)) z.2.key.Cells page.head.l M))
    (draw : sb.Id→Word×ℕ) (grid : Word×ℕ) (bits : List Bool):
    Sized (3*(max n ((d.xs.data.length+t)*d.xs.data.length)+3)+1)
      (pageTerminal page d report eq edge a rows root cmp tag sb draw grid bits).1:=by
  dsimp only [pageTerminal]
  rw [publishDense_read]
  apply publishGate_sized
theorem sized_increase {A:Type} {s t:ℕ} (st:s≤t) (r:Guarded (WireOffer A)) (H:Sized s r):Sized t r:=
  fun p yes=>⟨(H p yes).1,(H p yes).2.trans st⟩
end KiwiLean.R412.BitWork
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PageMeta
open Adaptive BitWork ForestMeter PrivateGrid
variable {h n : ℕ} {V E : Type} [Fintype V] [Fintype E] {H : Diagram V E}
variable {z : SerialCell h (Fin n)} {scr : z.2.key.Script} (m:PageMeta H z scr)
def topPriceWidth (H:Diagram V E) (h n:ℕ):=3*(max n ((n+4*h+bookSize H h)*(n+4*h))+3)+1
theorem real_submit_sized (bits:Word) (sh:m.PageSupply) (r:ReportStore (z.2.key.Points (X:=Fin n)) z.2.key.Cells)
    (rs:List (Fin (m.source.paint+4)×SplitRows (z.2.key.Points (X:=Fin n)) m.regs.M)):
    Sized (topPriceWidth H h n) ((m.storedSubmit bits) sh r rs).1:=by
  classical
  let d:=(m.img.ordinals m.keys).1
  have count:d.xs.data.length≤n+4*h:=by
    rw [listing_size d.xs.data d.xs.total d.xs.unique]
    simpa only [Fintype.card_fin] using augmented_size z.2.key (Fin n)
  cases v:placementBook H z.2.key with
  | none=>
    have no:(verifierAt H z.2.key m.img.width).1=none:=by rw [(verifierAt_exact ..).1,v];rfl
    simp only [storedSubmit,no,Sized,Option.some.injEq,reduceCtorEq,false_implies,implies_true]
  | some p=>
    have present:=verifierAt_present H z.2.key m.img.width p v
    have H':=(verifier_lengths p v).2.2.2.2.1
    dsimp only [storedSubmit];rw [present]
    refine sized_increase (s:=3*(max n ((d.xs.data.length+(verifierBooks p).fresh.data.length)*d.xs.data.length)+3)+1)
      (t:=topPriceWidth H h n) ?_ _ ?_
    · unfold topPriceWidth;gcongr
    · intro offer good
      let q:=m.img.pointWire m.keys
      let ee:=d.es.sameKey m.img.width
      let a:=(measuredFinish (verifierBooks p) d.xs d.es m.img.width m.img.rulers m.img.sockets m.origin).1
      let sb:=(slotBook d.xs d.es m.head.l m.regs.M m.img.width).1
      let dr (j:sb.Id):Word×ℕ:=
        let addr:=sb.fetch m.img.width j
        let g:=sh.slotWord q ee m.source.window (m.paintRead.symm ▸ addr.1)
        (g.1,addr.2+g.2+3)
      exact @pageTerminal_sized h n V E ‹Fintype V› ‹Fintype E› H z scr m d r q ee
        m.regs.M (verifierBooks p).gaps.data.length (verifierBooks p).verts.data.length (verifierBooks p).fresh.data.length a
        (m.paintRead ▸ rs) (.inl m.origin) ordinalTest (bothKeys ordinalTest q) sb dr (cloneWord m.regs.gridAlphabet) bits offer good
#print axioms real_submit_sized
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PageMeta
