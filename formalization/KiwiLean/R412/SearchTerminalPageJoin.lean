import KiwiLean.R412.SearchTerminalPagePublish

/-! Composition at the actual terminal page boundary. Gate and ordered
lane readbacks are furnished by PageGuardRead and PageOrderRead. The
published result is compared to the exact original finalAnswer. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.BitWork
open Routing Perturbation Perturbation.Exact Bump.Exact Stretch.Cone.Run Scheme.Catalogue.Junctions PrivateGrid
open Routing.Diagram.Search.StaticMeter
open Adaptive
open Routing.Diagram.Search.ForestMeter
open scoped Classical
noncomputable section
variable {h n : ℕ} {V E : Type} [Fintype V] [Fintype E] {H : Diagram V E}
variable {z : SerialCell h (Fin n)} {scr : z.2.key.Script}

theorem pageTerminal_join (page : PageMeta H z scr)
    (d : OrdinalPage (z.2.key.Points (X:=Fin n)) page.I z.2.key.Cells)
    (report : ReportStore (z.2.key.Points (X:=Fin n)) z.2.key.Cells)
    (eq : z.2.key.Points (X:=Fin n)→z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (edge : z.2.key.Cells→z.2.key.Cells→Bool×ℕ)
    {M f y t k m : ℕ} (a : FinishArrays d.xs.data.length d.es.data.length f y t n)
    (rows : List (Fin (page.head.l+4)×SplitRows (z.2.key.Points (X:=Fin n)) M))
    (root : z.2.key.Points (X:=Fin n))
    (cmp : Fin (page.head.l+4)→Fin (page.head.l+4)→Bool×ℕ)
    (tag : Fin M×z.2.key.Points (X:=Fin n)→Fin M×z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (sb : FinBook (Slots (z.2.key.Points (X:=Fin n)) z.2.key.Cells page.head.l M))
    (draw : sb.Id→Word×ℕ) (grid : Word×ℕ) (bits : List Bool) (graph : Adj (Fin n)) (hgraph : flatAdj bits=graph)
    {F Y Z L : Type} [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {sizes : z.2.key.Cells→ℕ}
    (hf : F≃Fin f) (hy : Y≃Fin y) (iz : Z≃Fin t)
    (J : Blueprint (z.2.key.Points (X:=Fin n)) z.2.key.Cells (Fin scr.1.val) F Z)
    (W : Menu (z.2.key.Points (X:=Fin n)) page.I z.2.key.Cells (Fin scr.1.val×Fin (page.head.l+1)))
    (B : Tables (z.2.key.Points (X:=Fin n)) page.I L z.2.key.Cells page.head.N m sizes)
    (aux : Finset (z.2.key.Points (X:=Fin n))) (r : Report (z.2.key.Points (X:=Fin n)) z.2.key.Cells M m)
    (σ : Slots (z.2.key.Points (X:=Fin n)) z.2.key.Cells page.head.l M→Fin k)
    (D : Diagram Y F) (u : Y→z.2.key.Points (X:=Fin n)⊕Z) (mt : Fin n→z.2.key.Points (X:=Fin n)⊕Z)
    (hsize : J.size=n) (hedges : page.tile.edges=J.edges)
    (hpiece : ∀ i,(a.edge.atId page.img.width i).1.piece=hf (J.piece (d.es.equiv i)))
    (hclosed : ∀ i,(a.edge.atId page.img.width i).1.closed=J.closed (d.es.equiv i))
    (hsrc : ∀ i,(a.gap.atId page.img.width i).1.src=(d.xs.equiv.symm.sumCongr iz) (J.src (hf.symm i)))
    (hdst : ∀ i,(a.gap.atId page.img.width i).1.dst=(d.xs.equiv.symm.sumCongr iz) (J.dst (hf.symm i)))
    (hturn : a.diagram page.img.width=D.renameHost hy hf)
    (hmarks : ∀ i,(a.vertex.atId page.img.width i).1=(d.xs.equiv.symm.sumCongr iz) (u (hy.symm i)))
    (hemb : ∀ i,(a.input.atId page.img.width i).1=(d.xs.equiv.symm.sumCongr iz) (mt i))
    (hex : (pageExtra page).1=decide (W.extras=aux.card))
    (hd : ∀ x y,(planDist d.xs page.img.width page.img.source x y).1=Greedy.mappedDist d.xs.equiv.symm J.d x y)
    (hn : 0<d.xs.data.length)
    (gateRead :
      let desk:=(page.img.testDesk d (page.head.l+1)).1
      let g:=pageGuard page d desk report eq edge rows root cmp tag (fun i=>(slotOut d.xs d.es sb page.img.width i).1) (slotMeterDraw d.xs d.es sb page.img.width draw) grid
      g.1.1=(W.bins B aux r page.head.l).permit page.head.l M k ∧
      g.2.1=(W.bins B aux r page.head.l).crowded (fun j i x=>(paintCell rows root cmp tag j i x).1) σ)
    (laneRead :
      let s : Accepted (z.2.key.Points (X:=Fin n)) z.2.key.Cells M m page.head.l k :=
        ⟨r,fun j i x=>(paintCell rows root cmp tag j i x).1,σ⟩
      let A:=Carrier.accepted d.xs.equiv.symm d.es.equiv.symm s
      ∀ i,(pageOrder page d (page.img.ordinalForms d).1 report eq edge a rows root cmp tag
        (fun i=>(slotOut d.xs d.es sb page.img.width i).1) (slotMeterDraw d.xs d.es sb page.img.width draw) grid
        (physicalRange d.xs.data.length).1 page.tile.picks i).1 =
       Carrier.orders (Carrier.blueprint d.xs.equiv.symm d.es.equiv.symm hf iz J) A
          (B.vertices.map d.xs.equiv.symm) (10*B.b^2*r.S.amp*(ampScale W.Δ M)) i) :
    terminalMap (fun p=>(p.1.interpret n,p.2.read))
      (pageTerminal page d report eq edge a rows root cmp tag sb draw grid bits).1 =
    terminalMap (fun p=>((⟨_,_,(d.xs.equiv.symm.sumCongr iz)∘mt,
      ((p.1.rename (d.xs.equiv.symm.sumCongr iz)).reedge hf)⟩:Proposal (Fin n)),p.2))
      (J.finalAnswer W B aux D u graph mt (some r) (some (fun j i x=>(paintCell rows root cmp tag j i x).1)) σ) := by
  let w:=page.img.width
  let desk:=(page.img.testDesk d (page.head.l+1)).1
  let s : Accepted (z.2.key.Points (X:=Fin n)) z.2.key.Cells M m page.head.l k :=
    ⟨r,fun j i x=>(paintCell rows root cmp tag j i x).1,σ⟩
  let guard:=pageGuard page d desk report eq edge rows root cmp tag (fun i=>(slotOut d.xs d.es sb w i).1) (slotMeterDraw d.xs d.es sb w draw) grid
  let order:=pageOrder page d (page.img.ordinalForms d).1 report eq edge a rows root cmp tag
    (fun i=>(slotOut d.xs d.es sb w i).1) (slotMeterDraw d.xs d.es sb w draw) grid (physicalRange d.xs.data.length).1 page.tile.picks
  let Q:=W.bins B aux r page.head.l
  have Erows : (planRows d.es w page.tile.edges).1=J.edges.map d.es.equiv.symm := by
    rw [(planRows_spec ..).1,hedges]
  have HP : guard.1.1=(Carrier.tests desk.names.equiv.symm (Carrier.bins d.xs.equiv.symm d.es.equiv.symm Q)).permit page.head.l M k := by
    rw [Carrier.tests_permit,Carrier.bins_permit]
    exact gateRead.1
  have HC : guard.2.1=(Carrier.tests desk.names.equiv.symm (Carrier.bins d.xs.equiv.symm d.es.equiv.symm Q)).crowded
      (Carrier.paint d.xs.equiv.symm s.colors) (Carrier.grid d.xs.equiv.symm d.es.equiv.symm σ) := by
    rw [Carrier.tests_crowded,Carrier.bins_crowded]
    exact gateRead.2
  have H := storedPublish_original d.xs.equiv.symm d.es.equiv.symm hf iz hy desk.names.equiv.symm finSumFinEquiv
    J W B aux s D u graph mt a w (planRows d.es w page.tile.edges).1 (pageExtra page) guard.1 guard.2 order
    (planDist d.xs w page.img.source) Erows hpiece hclosed hsrc hdst hturn hmarks hemb hex HP HC laneRead hd hn
  change terminalMap (fun p=>(p.1.interpret n,p.2.read))
    (publishDense a w (planRows d.es w page.tile.edges).1 order
      (planDist d.xs w page.img.source) n bits (pageExtra page) guard.1 guard.2).1=_
  rw [publishDense_read,hgraph]
  exact (congrArg (fun size : ℕ=>terminalMap (fun p=>(p.1.interpret n,p.2.read))
    (storedPublish finSumFinEquiv a w (planRows d.es w page.tile.edges).1 order
      (planDist d.xs w page.img.source) size graph (pageExtra page) guard.1 guard.2).1) hsize.symm).trans H

#print axioms pageTerminal_join
end
end KiwiLean.R412.BitWork
