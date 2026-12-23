import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.FunProp

/-! Ulam addresses, re-rooting and actual legal rays without plane-tree assumptions. -/
namespace KiwiLean.S0012

abbrev Address := List ℕ
abbrev Tree := Address → ℕ
abbrev TreeRay := ℕ → ℕ

def below (T : Tree) (v : Address) : Tree := fun u => T (v ++ u)

@[simp] theorem below_nil (T : Tree) : below T [] = T := by funext; simp [below]

@[simp] theorem below_below (T : Tree) (u v : Address) :
    below (below T u) v = below T (u ++ v) := by funext; simp [below]

@[fun_prop] theorem measurable_below (v : Address) : Measurable (fun T => below T v) := by
  unfold below
  fun_prop

def Legal (T : Tree) : Address → Prop
  | [] => True
  | i :: v => i < T [] ∧ Legal (below T [i]) v

@[simp] theorem legal_nil (T : Tree) : Legal T [] := trivial

@[simp] theorem legal_cons (T : Tree) (i : ℕ) (v : Address) :
    Legal T (i :: v) ↔ i < T [] ∧ Legal (below T [i]) v := Iff.rfl

theorem legal_append (T : Tree) (u v : Address) :
    Legal T (u ++ v) ↔ Legal T u ∧ Legal (below T u) v := by
  induction u generalizing T with
  | nil => simp
  | cons i u ih =>
    simp only [List.cons_append, legal_cons, ih, below_below, List.nil_append, and_assoc]

theorem measurableSet_legal (w : Address) : MeasurableSet {T : Tree | Legal T w} := by
  induction w with
  | nil => simp
  | cons i u ih =>
    exact (measurableSet_lt measurable_const (measurable_pi_apply [])).inter
      ((measurable_below [i]) ih)

def rayPrefix (x : TreeRay) (n : ℕ) : Address := List.ofFn (fun i : Fin n => x i.val)

@[simp] theorem prefix_length (x : TreeRay) (n : ℕ) : (rayPrefix x n).length = n := by
  simp [rayPrefix]

@[simp] theorem prefix_zero (x : TreeRay) : rayPrefix x 0 = [] := rfl

theorem prefix_succ (x : TreeRay) (n : ℕ) : rayPrefix x (n+1) = rayPrefix x n ++ [x n] := by
  unfold rayPrefix
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

def LegalRay (T : Tree) (x : TreeRay) : Prop := ∀ n, Legal T (rayPrefix x n)

theorem legalRay_iff (T : Tree) (x : TreeRay) :
    LegalRay T x ↔ ∀ n, x n < T (rayPrefix x n) := by
  constructor
  · intro h n
    have := h (n+1)
    rw [prefix_succ, legal_append] at this
    simpa [below] using this.2.1
  · intro h n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prefix_succ, legal_append]; exact ⟨ih, by simpa [below] using h n⟩

#print axioms KiwiLean.S0012.legalRay_iff
end KiwiLean.S0012
