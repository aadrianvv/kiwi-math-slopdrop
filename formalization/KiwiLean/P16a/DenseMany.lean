module

public import KiwiLean.P16a.DenseManyBasic
public import KiwiLean.P16a.DenseRectangle

/-! The many-large-prime case in the dense range. A fixed number of
choices in one coordinate suffices because the other side of the
rectangle can grow with the required number of primes. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real Asymptotics

theorem dense_many {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hj : (fun n : ℕ => log (log n)) =o[atTop] (fun n => log ((n:ℝ)/t n)))
    {s : ℕ} (hs : 2 ≤ s) :
    ∀ᶠ n : ℕ in atTop, let U := log ((n:ℝ)/t n)
      ∀ R : ℕ, (R:ℝ) ≤ 10*U → ∀ A : Finset ℕ, A ⊆ Icc 1 n → (t n:ℝ)/4 ≤ A.card →
      (∀ x ∈ A, 2 ≤ (x.primeFactors.filter (fun p : ℕ => exp (10*(s:ℝ)*U) < (p:ℝ))).card) →
      (∀ x ∈ A, x.primeFactors.card + s + R/s + 1 ≤ R) → Witness A R := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht,hl.eventually_ge_atTop 1,(tendsto_log_atTop.comp hl).eventually_ge_atTop 64,
    hj.bound (by norm_num : (0:ℝ) < 1/4)] with n ht hL hJ hu
  intro U R hR A hA ha hp hc
  change 1 ≤ log n at hL
  change 64 ≤ log (log n) at hJ
  have ht' : 0 < (t n:ℝ) := Nat.cast_pos.mpr ht.1
  have hu₀ : 0 ≤ U := log_nonneg ((one_le_div ht').mpr (Nat.cast_le.mpr ht.2))
  change ‖log (log n)‖ ≤ 1/4 * ‖U‖ at hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ log (log n)),
    abs_of_nonneg hu₀] at hu
  have hag := (DenseMany.density_cost (U := U) ht.1 ht.2 hL hJ rfl (by linarith only [hu])).trans ha
  choose! u p htup using fun x hx => QuantileMany.record (mem_Icc.mp (hA hx)).1 (hp x hx)
  obtain ⟨B,v,S,hB,hv,hS,hl',hsub,he⟩ :=
    QuantileMany.density hL hA (exp_pos _) hag htup
  have hrect := DenseMany.rectangle_cost hs (by linarith only [hu,hJ] : 1 ≤ U) hR hl'
  obtain ⟨T,h₀,h₁,hE⟩ := dense_rectangle hS hsub (exp_pos _) he hrect
  exact DenseMany.witness hA hB hv hc hs h₀ h₁ hE

end KiwiLean.P16a
