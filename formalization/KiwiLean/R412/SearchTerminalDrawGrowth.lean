import KiwiLean.R412.SearchTerminalRawGrowth
import KiwiLean.R412.SearchMetadataMeterDraw
import KiwiLean.R412.SearchStaticCopyLines

/-! The shared parsed field pays the address book scan and the rank
calculation on every use. The common growth bound is on the physical
slot count, not the exponentially large value of the grid alphabet. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter
open Perturbation
variable {X E : Type} [DecidableEq X] [DecidableEq E] {l M N R T t : ℕ}

theorem terminal_draw_bounds (xs:FinBook X) (es:FinBook E) (sb:FinBook (Slots X E l M))
    (eq:X→X→Bool×ℕ) (edge:E→E→Bool×ℕ) (k w:ℕ)
    (sh:SupplySheet X E R M N l T t) (fee:ℕ)
    (raw:∀z,(sh.slotWord eq edge w z).1.length≤w ∧ (sh.slotWord eq edge w z).2≤fee)
    (j:sb.Id):
    let draw:=readSlotDraw sb eq edge k w sh
    (draw j).1.length≤w ∧
    (slotMeterDraw xs es sb k draw j).2≤ordinalFetchFee sb.data.length k+fee+3+
      (xs.data.length+2)*slotMapTime sb.data.length es.data.length xs.data.length k+3 := by
  dsimp only
  refine ⟨(raw _).1,?_⟩
  apply slotMeterDraw_fee
  exact Nat.add_le_add_right (Nat.add_le_add (sb.fetch_spec k j).2 (raw _).2) 3

variable {α:Type} {s:α→ℕ}
theorem slotMap_growth {b e x w : α→ℕ}
    (hb:VisitGrowth s b) (he:VisitGrowth s e) (hx:VisitGrowth s x) (hw:VisitGrowth s w):
    VisitGrowth s (fun i=>slotMapTime (b i) (e i) (x i) (w i)) := by
  have B:=ordinalFetch_growth hb hw
  have E:=ordinalLocate_growth he hw
  have Xg:=ordinalLocate_growth hx hw
  exact (((B.add E).add Xg).add ((VisitGrowth.const 3).mul hw)).add (VisitGrowth.const 6)

theorem terminal_draw_growth {b e x w fee:α→ℕ}
    (hb:VisitGrowth s b) (he:VisitGrowth s e) (hx:VisitGrowth s x) (hw:VisitGrowth s w)
    (hf:VisitGrowth s fee):
    VisitGrowth s (fun i=>ordinalFetchFee (b i) (w i)+fee i+3+
      (x i+2)*slotMapTime (b i) (e i) (x i) (w i)+3) := by
  exact ((((ordinalFetch_growth hb hw).add hf).add (VisitGrowth.const 3)).add
    ((hx.add (VisitGrowth.const 2)).mul (slotMap_growth hb he hx hw))).add (VisitGrowth.const 3)

#print axioms terminal_draw_bounds
#print axioms terminal_draw_growth
end KiwiLean.R412.BitWork
