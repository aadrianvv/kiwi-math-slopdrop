import KiwiLean.R412.GuessExpectation

/-! The exact mean number of primitive bit steps executed on a fresh coin
block after a given history. A stopped history pays nothing. This is
not the mean number of coins drawn, and the per-round expense may depend
on the entire history and on the new block. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.PrivateGrid.Arena

def spent {S U : Type} [Fintype S] [Fintype U] (waiting : S → Prop) (work : S → U → ℕ) : ℝ :=
  (∑s,if waiting s then ((∑u,(work s u:ℝ)) / Fintype.card U) else 0) / Fintype.card S

theorem spent_nonneg {S U : Type} [Fintype S] [Fintype U] (P : S→Prop) (work : S→U→ℕ) :
    0≤spent P work := by
  unfold spent; apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg; intro i _; split
  · exact div_nonneg (sum_nonneg fun _ _=>Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact le_rfl

theorem spent_le {S U : Type} [Fintype S] [Fintype U] [Nonempty U] (P : S→Prop)
    (work : S→U→ℕ) (cap : ℕ) (h : ∀s,P s → ∀u,work s u≤cap) :
    spent P work ≤ cap*prob P := by
  rw [prob_indicator,spent,←mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum (fun s _ => ?_)
  by_cases hs : P s
  · rw [ite_eq_left hs,ite_eq_left hs,mul_one]
    apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ)<Fintype.card U)).mpr
    calc
      _ ≤ ∑_u : U,(cap:ℝ) := sum_le_sum fun u _ => by exact_mod_cast h s hs u
      _ = _ := by simp [mul_comm]
  simp [hs]

/-- Comparison for first-exit costs, uniform over the number of failed
earlier rounds. The proof does not double-charge the successful final run. -/
theorem first_exit_cost {U : Type} [Fintype U] [Nonempty U]
    (P : ∀n,(Fin n → U) → Prop) (work : ∀n,(Fin n → U) → U → ℕ)
    (cap : ℕ) (hw : ∀n w,P n w → ∀u,work n w u≤cap)
    {t : ℝ} (tail : HasSum (fun n => prob (P n)) t) :
    ∃ c : ℝ, HasSum (fun n => spent (P n) (work n)) c ∧ c≤cap*t := by
  have E := tail.mul_left (cap:ℝ)
  have lim (n) := spent_le (P n) (work n) cap (hw n)
  have S := Summable.of_nonneg_of_le (fun n => spent_nonneg (P n) (work n)) lim E.summable
  exact ⟨_,S.hasSum,hasSum_le lim S.hasSum E⟩

#print axioms first_exit_cost
end KiwiLean.R412.PrivateGrid.Arena
