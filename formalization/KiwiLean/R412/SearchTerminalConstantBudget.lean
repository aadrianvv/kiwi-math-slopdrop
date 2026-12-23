import KiwiLean.R412.SearchTerminalConstantExpressions
import KiwiLean.R412.SearchTerminalSizeCost

/-! Actual finite literal expression outputs are bounded by their
explicit expression-tree budgets. All variable inputs are materialized
header words or stored rational scalars, never arbitrary reals. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork.ConstantCost
open Adaptive
theorem constants_work (M N e l tests points extra : ℕ) (b Δ K : Fraction×ℕ) (W T : ℕ)
    (hW : 64≤W) (hT : 1≤T)
    (h : ∀ a,PaidBound W T (inWords M N e l tests points extra b Δ K a)) :
    PaidBound (limits W T C).1 (limits W T C).2 (terminalSeparation b Δ (qNat M)) ∧
    PaidBound (limits W T B).1 (limits W T B).2 (qTimes (terminalDensity (qNat M) (qNat N) (qNat e) b Δ) K) ∧
    PaidBound (limits W T L).1 (limits W T L).2 (terminalLimit M N e l tests points extra b Δ K) := by
  have E:=eval_exact M N e l tests points extra b Δ K
  exact ⟨E.1 ▸ eval_bounds _ W T h C (literals_mono C W T hW hT C_literals),
    E.2.1 ▸ eval_bounds _ W T h B (literals_mono B W T hW hT B_literals),
    E.2.2 ▸ eval_bounds _ W T h L (literals_mono L W T hW hT L_literals)⟩

theorem headers_work (M N e l tests points extra : ℕ) (b Δ K : Fraction×ℕ) (W T : ℕ)
    (hb : PaidBound W T b) (hΔ : PaidBound W T Δ) (hK : PaidBound W T K)
    (hM : M+2≤W) (hN : N+2≤W) (he : e+2≤W) (hl : l+2≤W)
    (hdepth : 2*tests*points+1+extra+2≤W)
    (cM : intTapeBill M 1≤T) (cN : intTapeBill N 1≤T) (ce : intTapeBill e 1≤T) (cl : intTapeBill l 1≤T)
    (cdepth : intTapeBill (2*tests*points+1+extra) (logPlusBill (2*tests*points)+extra+2)≤T) :
    ∀ a,PaidBound W T (inWords M N e l tests points extra b Δ K a) := by
  intro a
  have F (m : ℕ) (hm : m+2≤W) (hc : intTapeBill m 1≤T) : PaidBound W T (qNat m):=
    ⟨(intTape_work (m,1) m 1 le_rfl le_rfl).1.trans hm,(intTape_work (m,1) m 1 le_rfl le_rfl).2.trans hc⟩
  have D:=depthWord_work tests points extra
  fin_cases a
  · exact F M hM cM
  · exact F N hN cN
  · exact F e he ce
  · exact F l hl cl
  · exact hb
  · exact hΔ
  · exact hK
  · exact ⟨D.1.trans hdepth,D.2.trans cdepth⟩

#print axioms constants_work
#print axioms headers_work
end KiwiLean.R412.BitWork.ConstantCost
