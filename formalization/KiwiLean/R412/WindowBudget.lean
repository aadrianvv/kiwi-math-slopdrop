import KiwiLean.R412.SchemeWindows

/-!
# R412: the cost of the anchored three-window tour

Use the full exceptional mass allowance once. The threshold is tripled
to allow for the change from local to global edge orientations. The
variation bound includes the return to boundary roots.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Scheme

variable {X J I E : Type*} {B Z : Type} [Fintype X] [Fintype E] (R : Scheme X J I B Z E)

def binBudget (a : ℕ) : ℝ :=
  4 * (R.densityFactor * R.budget + (a:ℝ) * ((3*(2*R.windows+1) : ℕ):ℝ) * (3*R.threshold a))

def routeBudget (a : ℕ) : ℝ :=
  R.b * (4*R.binBudget a + 3*((R.Δ:ℝ)*R.D))

theorem densityFactor_nonneg : 0 ≤ R.densityFactor := by
  unfold densityFactor Bump.Clock.scaleCost Bump.Clock.bumpCost Bump.Clock.scaleCost
    Bump.Parameters.radix Bump.Parameters.theta Bump.Parameters.lam Bump.Parameters.alpha
  positivity

theorem threshold_nonneg (a : ℕ) : 0 ≤ R.threshold a := by
  have hh := R.densityFactor_nonneg
  unfold threshold Tuples.budget Perturbation.separationFactor T₀
  positivity

theorem binBudget_nonneg (a : ℕ) : 0 ≤ R.binBudget a := by
  have hh := R.densityFactor_nonneg
  have ht := R.threshold_nonneg a
  unfold binBudget
  positivity

theorem routeBudget_nonneg (a : ℕ) : 0 ≤ R.routeBudget a := by
  have hb := R.binBudget_nonneg a
  unfold routeBudget
  positivity

#print axioms routeBudget_nonneg
end KiwiLean.R412.Routing.Scheme
