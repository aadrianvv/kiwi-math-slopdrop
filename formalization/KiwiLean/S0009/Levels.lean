import KiwiLean.S0009.TrialKernel
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Raising bounded levels preserves divergence of the integral test.
We can also cap levels by log time. Monotonicity is retained throughout. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real
open scoped Topology

def mass (x : ℝ) := exp (-(x^2)/2)/x
def capped (L : ℝ) (a : ℕ → ℝ) (n : ℕ) := max L (min (log n) (a n))

lemma mass_pos {x : ℝ} (p : 0 < x) : 0 < mass x := by unfold mass;positivity

lemma mass_anti {x y : ℝ} (p : 0 < x) (q : x ≤ y) : mass y ≤ mass x := by
  unfold mass
  gcongr

lemma term_mass (a : ℕ → ℝ) (n : ℕ) : term a n = mass (a n) / n := by
  simp only [term,mass,div_eq_mul_inv,mul_inv_rev]
  ring

lemma log_levels : Monotone (fun i : ℕ => log i) := by
  intro i j h
  rcases Nat.eq_zero_or_pos i with q|q
  · subst i
    rcases Nat.eq_zero_or_pos j with e|e
    · subst j; exact le_rfl
    simp only [Nat.cast_zero,log_zero]
    exact log_nonneg (by exact_mod_cast e)
  exact log_le_log (by positivity) (by exact_mod_cast h)

lemma capped_mono {a : ℕ → ℝ} (h : Monotone a) (L : ℝ) : Monotone (capped L a) :=
  monotone_const.sup (log_levels.inf h)

lemma capped_ge (a : ℕ → ℝ) (L : ℝ) (n : ℕ) : L ≤ capped L a n := le_max_left _ _

lemma capped_eventually (a : ℕ → ℝ) (L : ℝ) :
    ∀ᶠ n in atTop, capped L a n ≤ log n := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop L)] with n hn
  exact max_le hn (min_le_left _ _)

lemma cap_diverges {a : ℕ → ℝ} (h : Monotone a) (p : ∀ i, 0 < a i)
    (div : ¬ Summable (term a)) {L : ℝ} (lp : 0 < L) :
    ¬ Summable (term (capped L a)) := by
  intro e
  have B := mass_pos lp
  let K := max 1 (mass (a 0)/mass L)
  apply div
  apply Summable.of_nonneg_of_le (fun i => term_nonneg _ (p i).le) _ (e.mul_left K)
  intro n
  rw [term_mass,term_mass,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases q : min (log n) (a n) ≤ L
  · rw [capped,max_eq_left q]
    exact (mass_anti (p 0) (h (Nat.zero_le n))).trans
      ((div_le_iff₀ B).mp (le_max_right _ _))
  have C : capped L a n ≤ a n := by rw [capped,max_eq_right (not_le.mp q).le];exact min_le_right _ _
  exact (mass_anti (lp.trans_le (capped_ge a L n)) C).trans
    (le_mul_of_one_le_left (mass_pos (lp.trans_le (capped_ge a L n))).le (le_max_left _ _))

lemma level_big {a : ℕ → ℝ} (h : Monotone a) (p : ∀ i, 0 < a i)
    (s : Summable (term a)) : Tendsto a atTop atTop := by
  apply tendsto_atTop.2
  intro B
  by_cases q : ∃ n, B ≤ a n
  · obtain ⟨n,e⟩ := q
    exact (eventually_ge_atTop n).mono fun _ i => e.trans (h i)
  push Not at q
  have bp := (p 0).trans (q 0)
  apply False.elim
  apply Real.not_summable_one_div_natCast
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (s.div_const (mass B))
  intro n
  rw [term_mass,div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (one_le_div (mass_pos bp)).mpr (mass_anti (p _) (q n).le)

end KiwiLean.S0009
