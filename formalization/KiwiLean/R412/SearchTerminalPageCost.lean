import KiwiLean.R412.SearchTerminalPagePublish

/-! Composition of the actual setup and the complete metered dense
publisher. The caller supplies raw accessor caps discharged by the
uniform guard/order theorems, not a bound on a winning output. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.BitWork
open Routing Perturbation Perturbation.Exact Bump.Exact Stretch.Cone.Run PrivateGrid
open Routing.Diagram.Search.StaticMeter
open Adaptive
open Routing.Diagram.Search.ForestMeter
open scoped Classical
noncomputable section
variable {h n : ℕ} {V E : Type} [Fintype V] [Fintype E] {H : Diagram V E}
variable {z : SerialCell h (Fin n)} {scr : z.2.key.Script}

theorem pageTerminal_fee (page : PageMeta H z scr)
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
    (draw : sb.Id→Word×ℕ) (grid : Word×ℕ) (bits : List Bool) (bound : bits.length≤n^2)
    (P K B C G F U W : ℕ)
    (deskFee : (page.img.testDesk d (page.head.l+1)).2≤F)
    (blueFee : (page.img.ordinalForms d).2≤U)
    (fixedFee : (physicalRange d.xs.data.length).2+(planRows d.es page.img.width page.tile.edges).2≤W)
    (guardFee :
      let check:=pageGuard page d (page.img.testDesk d (page.head.l+1)).1 report eq edge rows root cmp tag
        (fun i=>(slotOut d.xs d.es sb page.img.width i).1) (slotMeterDraw d.xs d.es sb page.img.width draw) grid
      (pageExtra page).2+check.1.2+check.2.2≤G)
    (pathCap :
      ∀ i,(pageOrder page d (page.img.ordinalForms d).1 report eq edge a rows root cmp tag
        (fun i=>(slotOut d.xs d.es sb page.img.width i).1) (slotMeterDraw d.xs d.es sb page.img.width draw) grid
        (physicalRange d.xs.data.length).1 page.tile.picks i).1.length≤P)
    (orderCap :
      ∀ i,(pageOrder page d (page.img.ordinalForms d).1 report eq edge a rows root cmp tag
        (fun i=>(slotOut d.xs d.es sb page.img.width i).1) (slotMeterDraw d.xs d.es sb page.img.width draw) grid
        (physicalRange d.xs.data.length).1 page.tile.picks i).2≤K)
    (distVal : ∀ i j,(planDist d.xs page.img.width page.img.source i j).1≤B)
    (distFee : ∀ i j,(planDist d.xs page.img.width page.img.source i j).2≤C) :
    (pageTerminal page d report eq edge a rows root cmp tag sb draw grid bits).2≤
      F+U+W+(publishDenseBill d.xs.data.length t d.es.data.length f y n page.img.width
        (planRows d.es page.img.width page.tile.edges).1.length P K n B C
        G)+9 := by
  let w:=page.img.width
  let desk:=page.img.testDesk d (page.head.l+1)
  let blue:=page.img.ordinalForms d
  let verts:=physicalRange d.xs.data.length
  let edges:=planRows d.es w page.tile.edges
  let index:=fun i=>(slotOut d.xs d.es sb w i).1
  let paidDraw:=slotMeterDraw d.xs d.es sb w draw
  let guard:=pageGuard page d desk.1 report eq edge rows root cmp tag index paidDraw grid
  let order:=pageOrder page d blue.1 report eq edge a rows root cmp tag index paidDraw grid verts.1 page.tile.picks
  let result:=publishDense a w edges.1 order (planDist d.xs w page.img.source) n bits (pageExtra page) guard.1 guard.2
  have H:=publishDense_fee a w edges.1 order (planDist d.xs w page.img.source) n bits bound (pageExtra page) guard.1 guard.2
    P K B C pathCap orderCap distVal distFee
  have HG : (pageExtra page).2+guard.1.2+guard.2.2≤G:=guardFee
  have Bnd : publishDenseBill d.xs.data.length t d.es.data.length f y n w edges.1.length P K n B C
      ((pageExtra page).2+guard.1.2+guard.2.2)≤publishDenseBill d.xs.data.length t d.es.data.length f y n w
        edges.1.length P K n B C G := by
    unfold publishDenseBill
    dsimp only
    gcongr
  have HB : result.2≤_:=H.trans Bnd
  change desk.2≤F at deskFee
  change blue.2≤U at blueFee
  change verts.2+edges.2≤W at fixedFee
  change desk.2+blue.2+verts.2+edges.2+result.2+9≤_
  exact Nat.add_le_add_right (Nat.add_le_add (by omega : desk.2+blue.2+verts.2+edges.2≤F+U+W) HB) 9

#print axioms pageTerminal_fee
end
end KiwiLean.R412.BitWork
