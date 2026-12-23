import KiwiLean.R412.SearchTapeFormula
import KiwiLean.R412.GuessResources

/-! Growth of a fixed chart formula, independent of all guessed or
returned values. The maximum in each instruction is bounded additively
before taking powers, so the resulting exponent depends only on syntax. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
namespace CellExpr
variable {α β : Type}

theorem growth (p:CellExpr α) {size w k:β→ℕ} (W:Growth size w) (K:Growth size k) :
    Growth size (fun i=>(limits (w i) (k i) p).1) ∧ Growth size (fun i=>(limits (w i) (k i) p).2) := by
  induction p with
  | arg j=>exact ⟨W,K⟩
  | lit q=>exact ⟨Growth.const _,Growth.const _⟩
  | op o a b A B=>
    let v (i:β):=max (limits (w i) (k i) a).1 (limits (w i) (k i) b).1
    have V:Growth size v := (A.1.add B.1).mono (fun i=>by dsimp only [v];omega)
    have J:Growth size (fun i=>cellFee (v i)) := by
      unfold cellFee quotCap cmpCap invBill qUnit
      repeat' first | assumption | apply Growth.const | apply Growth.add | apply Growth.mul | apply Growth.pow
    exact ⟨((Growth.const 3).mul V.succ).add (Growth.const 2),((A.2.add B.2).add J).add (Growth.const 4)⟩

theorem pointwise (p:CellExpr α) {n:β→ℕ} (read:β→α→Fraction×ℕ) (val:β→α→ℚ)
    (w k:β→ℕ) (W:Growth n w) (K:Growth n k) (trueRead:∀i j,(read i j).1.valid ∧ (read i j).1.read=val i j ∧
      (read i j).1.width≤w i ∧ (read i j).2≤k i) :
    (∀i,(run (read i) p).1.valid ∧ (run (read i) p).1.read=mean (val i) p) ∧
    Growth n (fun i=>(run (read i) p).1.width) ∧ Growth n (fun i=>(run (read i) p).2) := by
  have P (i) := run_spec p (read i) (val i) (w i) (k i) (trueRead i)
  have G:=growth p W K
  exact ⟨fun i=>⟨(P i).1,(P i).2.1⟩,G.1.mono (fun i=>(P i).2.2.1),G.2.mono (fun i=>(P i).2.2.2)⟩
end CellExpr
#print axioms CellExpr.pointwise
end KiwiLean.R412.BitWork
