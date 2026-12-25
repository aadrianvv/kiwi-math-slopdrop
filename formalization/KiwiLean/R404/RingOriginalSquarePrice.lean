import KiwiLean.R404.RingSubcoreBankPrices
import KiwiLean.R404.RingTouchedPaint
/-! # Exact original axial-square switch, with no changed or punctured tests -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Metric MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.PivotalAngle KiwiLean.R404.Triangular.RimRead KiwiLean.R404.RingTransfer
theorem original_square_four_prices (rings:RingGap) {g tol:ℝ} (gp:0<g) (tn:0<tol) :
    ∃ M:ℝ,∀{V:Set Site},∀(dom:Domain V),M≤radius V → ∀(D:Pointed V) (z:Triple),
    g≤z 0 → g≤z 1-z 0 → g≤z 2-z 1 → g≤2*π-z 2 → ∀{δ N:ℝ},0<δ → 20*δ≤legRatio →
    10*δ≤1/4 → 0<N → 1≤δ*N → N≤radius V → radius V≤2*N → ∀G:Set Config,
    let C:=boxAround 0 ⌊δ*N⌋₊
    |(siteLaw critical).real (G∩switchEvent (D.quad dom z) C) -
      (siteLaw critical).real (G∩{w|D.fourBankContacts z C w})|<tol := by
  obtain ⟨M,ok⟩:=uniform_subcore_bank_price rings gp tn
  refine ⟨M,?_⟩
  intro V dom vm D z f m t l δ N dp sm thin np unit lo hi G
  exact ok dom vm D z f m t l thin _ (roundTiles_fit D.toDiskMap dp sm np unit lo hi).1
    (fun _ hx _ hy=>walk_boxAround hx hy) G
#print axioms original_square_four_prices
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
