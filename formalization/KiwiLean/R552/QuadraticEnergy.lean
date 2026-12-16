import KiwiLean.R552.FreeProbability

/-! A square-completion reduction for the low-activity edge-toggle argument. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem gibbsMean_square_completion {x : ℝ} (hx : 0 ≤ x)
    (Y Z : Finset (Sym2 V) → ℝ) (A : ℝ)
    (hcov : A / 2 ≤ gibbsMean G x (fun M => Y M * Z M))
    (hvar : gibbsMean G x (fun M => Z M ^ 2) ≤ 2 * A) :
    A / 8 ≤ gibbsMean G x (fun M => Y M ^ 2) := by
  have hn := gibbsMean_nonneg G hx
    (f := fun M => (Y M - Z M / 4)^2) (fun _ => sq_nonneg _)
  have he := gibbsMean_congr G x
    (f := fun M => (Y M - Z M / 4)^2)
    (g := fun M => Y M^2 + (-(1/2:ℝ))*(Y M*Z M) + (1/16:ℝ)*Z M^2)
    (fun _ => by ring)
  rw [he, gibbsMean_add, gibbsMean_add, gibbsMean_const_mul, gibbsMean_const_mul] at hn
  linarith

#print axioms gibbsMean_square_completion

end KiwiLean.R552
