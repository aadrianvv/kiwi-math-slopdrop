import ExactFormalReduction
import SeriesEvaluation

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical

/-- The state equation can be evaluated without assuming that the auxiliary
series converges: cross-multiplication involves only a Boolean series. -/
theorem boolean_mahler_state_eval {β : ℕ} (hβ : β ≠ 0)
    (F G : ℤ⟦X⟧) (P K : ℤ[X])
    (hF : F=(P:ℤ⟦X⟧)*G) (hG : G=(K:ℤ⟦X⟧)*PowerSeries.expand β hβ G)
    (hbool : ∀ n, coeff n F = 0 ∨ coeff n F = 1)
    (z : ℂ) (hz : ‖z‖ < 1) :
    (P.map (algebraMap ℤ ℂ)).eval (z^β) * evalAbsSeries F z =
      ((P*K).map (algebraMap ℤ ℂ)).eval z * evalAbsSeries F (z^β) := by
  have H : ((Polynomial.expand ℤ β P : ℤ[X]):ℤ⟦X⟧) * F =
      ((P*K : ℤ[X]):ℤ⟦X⟧) * PowerSeries.expand β hβ F := by
    change ((P.comp (Polynomial.X^β) : ℤ[X]):ℤ⟦X⟧) * F = _
    rw [←poly_coe_expand P hβ,Polynomial.coe_mul,hF,map_mul]
    conv_lhs => arg 2; arg 2; rw [hG]
    ring
  have hs : Summable (fun n => ‖evalTerm F z n‖) := by
    apply (summable_geometric_of_lt_one (norm_nonneg z) hz).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    unfold evalTerm
    rcases hbool n with h|h <;> simp [h,norm_pow]
  have hs' : Summable (fun n => ‖evalTerm (PowerSeries.expand β hβ F) z n‖) := by
    apply (summable_geometric_of_lt_one (norm_nonneg z) hz).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    unfold evalTerm
    rw [PowerSeries.coeff_expand]
    by_cases hn : β ∣ n
    · rcases hbool (n/β) with h|h <;> simp [hn,h,norm_pow]
    · simp [hn]
  have hL := (evalAbsSeries_mul ((Polynomial.expand ℤ β P : ℤ[X]):ℤ⟦X⟧) F z
    (evalAbsSeries_poly _ z).1 hs).2
  have hR := (evalAbsSeries_mul ((P*K : ℤ[X]):ℤ⟦X⟧) (PowerSeries.expand β hβ F) z
    (evalAbsSeries_poly _ z).1 hs').2
  rw [H,hR,(evalAbsSeries_poly _ z).2,(evalAbsSeries_poly _ z).2,evalAbsSeries_expand] at hL
  rw [Polynomial.expand_eq_comp_X_pow,Polynomial.eval₂_comp,Polynomial.eval₂_pow,
    Polynomial.eval₂_X] at hL
  rw [show Int.castRingHom ℂ = algebraMap ℤ ℂ by exact Subsingleton.elim _ _] at hL
  simpa only [Polynomial.eval_map] using hL.symm

#print axioms boolean_mahler_state_eval
end KiwiLean.P3a
