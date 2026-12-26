import KiwiLean.R406.FactorCanonical

/-! A summable reciprocal sequence gives a canonical product of minimal exponential type. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


open Fold

theorem single_bound {r ε : ℝ} (p : 0 < r) (ep : 0 < ε) (z : ℂ) :
    ‖1-z/(r:ℂ)‖ ≤ exp (r⁻¹/ε + ε*‖z‖) := by
  apply (norm_sub_le _ _).trans
  rw [norm_one,norm_div,Complex.norm_real,norm_eq_abs,abs_of_pos p,exp_add]
  have B := Real.add_one_le_exp (r⁻¹/ε)
  have D := Real.add_one_le_exp (ε*‖z‖)
  have q : r⁻¹/ε * (ε*‖z‖) = ‖z‖/r := by field_simp
  apply le_trans _ (mul_le_mul B D (by positivity) (exp_pos _).le)
  nlinarith [show 0 ≤ r⁻¹/ε by positivity,show 0 ≤ ε*‖z‖ by positivity]

theorem prefix_bound {E : ℕ → ℝ} (p : ∀ i, 0 < E i) (n : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ,
      ‖∏ i ∈ Finset.range n, (1-z/(E i:ℂ))‖ ≤ exp (A+ε*‖z‖) := by
  induction n with
  | zero =>
    intro ε ep
    refine ⟨1,zero_lt_one,fun z => ?_⟩
    rw [Finset.range_zero,Finset.prod_empty,norm_one]
    exact one_le_exp (by positivity)
  | succ n ih =>
    intro ε ep
    have r := half_pos ep
    obtain ⟨A,ap,H⟩ := ih _ r
    have q := p n
    refine ⟨A + (E n)⁻¹/(ε/2),by positivity,fun z => ?_⟩
    rw [Finset.prod_range_succ,norm_mul]
    apply (mul_le_mul (H z) (single_bound q r z) (norm_nonneg _) (exp_pos _).le).trans
    rw [←exp_add]
    exact exp_le_exp.mpr (by linarith)

theorem canonical_bound {E : ℕ → ℝ} (p : ∀ i, 0 < E i)
    (s : Summable (fun i => (E i)⁻¹)) (z : ℂ) :
    ‖canonical E z‖ ≤ exp ((∑' i, (E i)⁻¹)*‖z‖) := by
  apply le_of_tendsto (canonical_prod p s z).norm
  refine Eventually.of_forall fun t => ?_
  calc
    _ ≤ ∏ i ∈ t, exp ((E i)⁻¹*‖z‖) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      apply (norm_sub_le _ _).trans
      rw [norm_one,norm_div,Complex.norm_real,norm_eq_abs,abs_of_pos (p _),div_eq_inv_mul,add_comm]
      exact add_one_le_exp _
    _ ≤ _ := by
      rw [←Real.exp_sum,←Finset.sum_mul]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (s.sum_le_tsum _ (fun i _ => (inv_pos.mpr (p i)).le)) (norm_nonneg _))

end Voros
end KiwiLean.R406
