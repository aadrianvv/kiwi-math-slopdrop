import KiwiLean.R412.SearchTerminalConstantCost
import KiwiLean.R412.SearchStaticTollAlgebra

/-! The exact fixed expression-tree bound is polynomial in the actual
input widths and fees. No expansion of the large density/limit
expressions or per-input choice of an exponent is required. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork.ConstantCost
open Routing.Diagram.Search.StaticMeter
variable {A α : Type} {s w k : α→ℕ}

theorem growthMax {f g : α→ℕ} (hf : VisitGrowth s f) (hg : VisitGrowth s g) :
    VisitGrowth s (fun i=>max (f i) (g i)) :=
  (hf.add hg).mono (fun i=>by omega)

theorem wireW_growth (hw : VisitGrowth s w) : VisitGrowth s (fun i=>wireW (w i)) := by
  dsimp only [wireW]
  meter_poly

theorem wireK_growth (hw : VisitGrowth s w) (hk : VisitGrowth s k) :
    VisitGrowth s (fun i=>wireK (w i) (k i)) := by
  dsimp only [wireK,terminalCompareBill,quotCap,invBill,qUnit]
  meter_poly

theorem limits_growth (p : Expr A) (hw : VisitGrowth s w) (hk : VisitGrowth s k) :
    VisitGrowth s (fun i=>(limits (w i) (k i) p).1) ∧
    VisitGrowth s (fun i=>(limits (w i) (k i) p).2) := by
  induction p with
  | input a => exact ⟨hw,hk⟩
  | lit a => exact ⟨hw,hk⟩
  | add p q hp hq | mul p q hp hq | div p q hp hq | max p q hp hq =>
    exact ⟨wireW_growth (growthMax hp.1 hq.1),wireK_growth (growthMax hp.1 hq.1) (growthMax hp.2 hq.2)⟩

#print axioms limits_growth
end KiwiLean.R412.BitWork.ConstantCost
