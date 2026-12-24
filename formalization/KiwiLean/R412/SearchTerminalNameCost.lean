import KiwiLean.R412.SearchTerminalName
import KiwiLean.R412.SearchTerminalCutCosts
import KiwiLean.R412.SearchTerminalLocate

/-! Fixed arithmetic depth bounds for the actual panel's scale,
orientation, margin, initial/global coordinates. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork

theorem conditionalPaid_bound (flag : Bool×ℕ) (p : Fraction×ℕ) (w k : ℕ)
    (hp : PaidBound w k p) (hf : flag.2≤k) (hw : 1≤w) :
    PaidBound (growW w) (growK w k) (conditionalPaid flag p) := by
  constructor
  · change (if flag.1 then p.1 else zeroTape).width≤_
    split
    · exact hp.1.trans (by unfold growW;omega)
    · rw [zeroTape_ok.2.2];unfold growW;omega
  · change flag.2+p.2+2≤_
    have h:=hp.2
    unfold growK terminalCompareBill;omega

theorem stage_conditional (flag : Bool×ℕ) (p : Fraction×ℕ) (w k i : ℕ)
    (hp : StageBound w k i p) (hf : flag.2≤stageK w k i) (hw : 1≤stageW w i) :
    StageBound w k (i+1) (conditionalPaid flag p) := by
  unfold StageBound;rw [stageW_succ];exact conditionalPaid_bound flag p _ _ hp hf hw

theorem stageW_pos (w : ℕ) (hw : 1≤w) (i : ℕ) : 1≤stageW w i := by
  induction i with
  | zero=>exact hw
  | succ i ih=>rw [stageW_succ];unfold growW;omega

theorem stageK_mono (w k : ℕ) (i : ℕ) : k≤stageK w k i := by
  induction i with
  | zero=>exact le_rfl
  | succ i ih=>
    change k≤growK (stageW w i) (stageK w k i)
    unfold growK terminalCompareBill;omega

theorem terminalEnd_bound (flag : Bool×ℕ) (a l r : Fraction×ℕ) (w k : ℕ)
    (hW : 1≤w) (hf : flag.2≤k)
    (ha : StageBound w k 0 a) (hl : StageBound w k 0 l) (hr : StageBound w k 0 r) :
    StageBound w k 3 (terminalEnd flag a l r) := by
  have E:=stage_times ha hl
  have M:=stage_sub (bound_promote hr) E
  exact stage_conditional flag (terminalMargin a l r) w k 2 M (hf.trans (stageK_mono w k 2)) (stageW_pos w hW 2)

theorem terminalCutCost_bound (back front : Bool×ℕ) (a l r : Fraction×ℕ) (w k : ℕ)
    (hW : 1≤w) (hb : back.2≤k) (hf : front.2≤k)
    (ha : StageBound w k 0 a) (hl : StageBound w k 0 l) (hr : StageBound w k 0 r) :
    StageBound w k 5 (terminalCutCost back front a l r) := by
  have A:=terminalEnd_bound back a l r w k hW hb ha hl hr
  have B:=terminalEnd_bound front a l r w k hW hf ha hl hr
  have L:=stage_times ha hl
  exact stage_add (stage_add A (bound_promote (bound_promote L))) (bound_promote B)

theorem terminalShift_bound (back reverse : Bool×ℕ) (a l r : Fraction×ℕ) (w k : ℕ)
    (hW : 1≤w) (hb : back.2≤k) (hv : reverse.2≤k)
    (ha : StageBound w k 0 a) (hl : StageBound w k 0 l) (hr : StageBound w k 0 r) :
    StageBound w k 4 (terminalShift back reverse a l r) := by
  have A:=terminalEnd_bound back a l r w k hW hb ha hl hr
  have L:=stage_times ha hl
  have R:=stage_conditional reverse (terminalScaled a l) w k 1 L (hv.trans (stageK_mono w k 1)) (stageW_pos w hW 1)
  exact stage_add A (bound_promote R)

#print axioms terminalCutCost_bound
#print axioms terminalShift_bound
end KiwiLean.R412.BitWork
