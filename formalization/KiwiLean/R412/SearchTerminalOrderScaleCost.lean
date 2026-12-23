import KiwiLean.R412.SearchTerminalConstantBudget
import KiwiLean.R412.SearchTerminalScriptOrders

/-! Literal fixed-depth order-bin scale expression. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork.ConstantCost
open Adaptive
def U : Tree:=widthScale M b Δ depth

theorem U_literals : literalsBound 64 1 U := by
  simp only [U,widthScale,M,b,Δ,depth,pwr,literalsBound]
  repeat' first | exact True.intro | apply And.intro | exact bitsOf_width (by norm_num [Within]) | decide

def orderWords (M : ℕ) (b amp Δ : Fraction×ℕ) : Fin 8→Fraction×ℕ :=
  ![qNat M,qConst 1,qConst 1,qConst 1,b,Δ,qConst 1,amp]

theorem U_exact (M : ℕ) (b amp Δ : Fraction×ℕ) :
    eval (orderWords M b amp Δ) U=terminalOrderScale b amp Δ M := by
  unfold U widthScale
  simp only [eval,pwr_eval]
  rfl

theorem orderScale_work (M : ℕ) (b amp Δ : Fraction×ℕ) (W K : ℕ)
    (hw : 64≤W) (hk : 1≤K) (hb : PaidBound W K b) (ha : PaidBound W K amp) (hΔ : PaidBound W K Δ)
    (hM : M+2≤W) (cM : intTapeBill M 1≤K) :
    PaidBound (limits W K U).1 (limits W K U).2 (terminalOrderScale b amp Δ M) := by
  have E : PaidBound W K (qConst 1):=literalBound 1 W K hw hk (by norm_num [Within])
  have F : PaidBound W K (qNat M):=⟨(intTape_work (M,1) M 1 le_rfl le_rfl).1.trans hM,
      (intTape_work (M,1) M 1 le_rfl le_rfl).2.trans cM⟩
  have H (i : Fin 8) : PaidBound W K (orderWords M b amp Δ i):=by
    fin_cases i <;> first | exact F | exact E | exact hb | exact ha | exact hΔ
  exact U_exact M b amp Δ ▸ eval_bounds _ W K H U (literals_mono U W K hw hk U_literals)

#print axioms orderScale_work
end KiwiLean.R412.BitWork.ConstantCost
