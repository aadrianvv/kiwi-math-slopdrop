import KiwiLean.S0047.SmallCharLift
import KiwiLean.S0047.HookRepresentation
namespace KiwiLean.S0047

def withHookTerminal (F : RowEvaluator) (u c : List ℕ) : ℤ :=
  if c = List.replicate c.sum 1 then hookRowDimension u else F u c

theorem withHookTerminal_correct {N : ℕ} {F : RowEvaluator} (hF : RowEvaluatorCorrect N F) :
    RowEvaluatorCorrect N (withHookTerminal F) := by
  intro c u hn hc hu
  by_cases e : c = List.replicate c.sum 1
  · rw [withHookTerminal,ite_eq_left e]
    have h := (mem_partitionRows _ _ _).mp hu
    have su := h.1
    have hh := hookRowDimension_genuine u (su.symm ▸ h)
    have ee : c=List.replicate u.sum 1 := by rw [su]; exact e
    simpa only [←ee] using hh
  · simpa only [withHookTerminal,ite_eq_right e] using hF _ _ hn hc hu

def fastSmallChar : ℕ → RowEvaluator
  | 0 => tenChar
  | j+1 => withHookTerminal (liftChar (10+j) (fastSmallChar j))

theorem fastSmallChar_correct (j : ℕ) : RowEvaluatorCorrect (10+j) (fastSmallChar j) := by
  induction j with
  | zero => exact smallChar_correct 0
  | succ j ih => exact withHookTerminal_correct (liftChar_correct ih)
#print axioms fastSmallChar_correct
end KiwiLean.S0047
