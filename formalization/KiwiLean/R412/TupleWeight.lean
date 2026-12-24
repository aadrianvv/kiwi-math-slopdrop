import KiwiLean.R412.StarGrid
import Mathlib.Algebra.BigOperators.Fin

/-!
# R412 §7: weighted tuples with repetition

Repeated vertices can be left in the moment expansion: their distance
to predecessors is zero, so their factor is one. This avoids separate
falling-factorial estimates and the deletion of already chosen vertices.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Tuples

variable {X : Type*} {n : ℕ}

def history (S : Finset X) (v : Fin n → X) (i : Fin n) :=
  S ∪ ((Iio i).image v)

theorem history_zero (S : Finset X) (v : Fin (n+1) → X) :
    history S v 0 = S := by
  ext x
  simp [history]

theorem history_succ (S : Finset X) (x : X) (v : Fin n → X) (i : Fin n) :
    history S (Fin.cons x v : Fin (n+1) → X) i.succ = history (insert x S) v i := by
  ext y
  simp [history,Fin.exists_fin_succ,or_left_comm,eq_comm]

variable (w : X → ℝ) (F : Finset X → X → ℝ)

/-- The unnormalized weight times product of successive factors. -/
def term (S : Finset X) (v : Fin n → X) :=
  ∏ i, w (v i) * F (history S v i) (v i)

theorem term_cons (S : Finset X) (x : X) (v : Fin n → X) :
    term w F S (Fin.cons x v : Fin (n+1) → X) = w x * F S x * term w F (insert x S) v := by
  unfold term
  rw [Fin.prod_univ_succ]
  simp only [history_zero,Fin.cons_zero,Fin.cons_succ,history_succ]

variable [Fintype X]

theorem tail_step (S : Finset X) (n : ℕ) :
    ∑ v : Fin (n+1) → X, term w F S v =
      ∑ x, w x * F S x * ∑ v : Fin n → X, term w F (insert x S) v := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp (term w F S),Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro x _
  rw [mul_sum]
  exact sum_congr rfl fun v _ => term_cons w F S x v

/-- Uniform local charge K for prefixes with at most N elements.
For the manuscript one can take K = N·C₃. -/
def Growth (N : ℕ) (K : ℝ) : Prop :=
  ∀ S : Finset X, S.Nonempty → S.card ≤ N → ∑ x, w x * F S x ≤ K

theorem tail_bound {N : ℕ} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ x, 0 ≤ w x)
    (hF : ∀ S x, 0 ≤ F S x) (hg : Growth w F N K)
    (S : Finset X) (hne : S.Nonempty) (hN : S.card + n ≤ N + 1) :
    ∑ v : Fin n → X, term w F S v ≤ K^n := by
  induction n generalizing S with
  | zero => simp [term]
  | succ n ih =>
    rw [tail_step,pow_succ']
    calc
      _ ≤ ∑ x, w x * F S x * K^n := by
        refine sum_le_sum ?_
        intro x _
        exact mul_le_mul_of_nonneg_left (ih _ (insert_nonempty x S)
          (by have := card_insert_le x S; omega)) (mul_nonneg (hw x) (hF S x))
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hg S hne (by omega)) (pow_nonneg hK n)

end KiwiLean.R412.Tuples
