import KiwiLean.R406.ProductNorm

/-! Strict comparison on circles and radial lower bounds for the
positive-root genus-zero product. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace PositiveProduct
variable {f : ℂ → ℂ} {E : ℕ → ℝ} (P : PositiveProduct f E)
include P

lemma origin_ne : f 0 ≠ 0 := by
  have H := P.prod 0
  have K : f 0 / f 0 = 1 := H.unique (by simp)
  intro e
  simp [e] at K

lemma strict_circle {z w : ℂ} (n : ‖z‖ = ‖w‖) (re : w.re < z.re)
    (nw : f w ≠ 0) : ‖f z‖ < ‖f w‖ := by
  let A (i : ℕ) := ‖1-z/(E i:ℂ)‖
  let B (i : ℕ) := ‖1-w/(E i:ℂ)‖
  have K (i : ℕ) : A i < B i := by
    have ep := P.pos i
    have en := Complex.ofReal_ne_zero.mpr ep.ne'
    have H (v : ℂ) : 1 - v / (E i:ℂ) = ((E i:ℂ)-v)/(E i:ℂ) := by
      rw [sub_div,div_self en]
    unfold A B
    rw [H,H,norm_div,norm_div]
    apply div_lt_div_of_pos_right _ (norm_pos_iff.mpr en)
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    have D := congrArg (·^2) n
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im] at D ⊢
    linarith [mul_lt_mul_of_pos_left re ep]
  have H : B 0 * ‖f z / f 0‖ ≤ A 0 * ‖f w / f 0‖ := by
    apply le_of_tendsto_of_tendsto ((P.prod z).norm.const_mul (B 0))
      ((P.prod w).norm.const_mul (A 0))
    filter_upwards [eventually_ge_atTop ({0}:Finset ℕ)] with s hs
    have hz : 0 ∈ s := hs (Finset.mem_singleton_self _)
    rw [norm_prod,norm_prod]
    change B 0 * (∏ i ∈ s, A i) ≤ A 0 * (∏ i ∈ s, B i)
    rw [←Finset.mul_prod_erase s A hz,←Finset.mul_prod_erase s B hz,
      ←mul_assoc,←mul_assoc,mul_comm (B 0)]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => (K i).le)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have a : 0 < B 0 := (norm_nonneg _).trans_lt (K 0)
  have p := norm_pos_iff.mpr P.origin_ne
  have b := norm_pos_iff.mpr (div_ne_zero nw P.origin_ne)
  have Q := (mul_lt_mul_iff_right₀ a).mp (H.trans_lt (mul_lt_mul_of_pos_right (K 0) b))
  rwa [norm_div,norm_div,div_lt_div_iff_of_pos_right p] at Q

lemma left_power {c : ℝ} (cp : 0 < c) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, ∀ r : ℝ, 0 ≤ r → z.re ≤ -(c*r) →
      B*r^n ≤ ‖f z‖ := by
  let s := Finset.range n
  let A (i : ℕ) := c / E i
  have p := norm_pos_iff.mpr P.origin_ne
  have u : 0 < ∏ i ∈ s, A i := Finset.prod_pos (fun i _ => div_pos cp (P.pos i))
  refine ⟨(∏ i ∈ s, A i)*‖f 0‖,mul_pos u p,fun z r rp hz => ?_⟩
  rw [mul_right_comm,←le_div_iff₀ p,←norm_div]
  apply ge_of_tendsto (P.prod z).norm
  filter_upwards [eventually_ge_atTop s] with t ht
  let W (i : ℕ) := ‖1-z/(E i:ℂ)‖
  have M (i : ℕ) : 1 + A i*r ≤ W i := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re,Complex.one_re,Complex.div_ofReal_re,sub_eq_add_neg,←neg_div]
    unfold A
    rw [div_mul_eq_mul_div]
    exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) (P.pos i).le) _
  rw [norm_prod]
  calc
    _ = ∏ i ∈ s, (A i * r) := by simp [Finset.prod_mul_distrib,s]
    _ ≤ ∏ i ∈ s, W i := Finset.prod_le_prod₀
      (fun i _ => mul_nonneg (div_nonneg cp.le (P.pos i).le) rp)
      (fun i _ => (le_add_of_nonneg_left zero_le_one).trans (M i))
    _ ≤ ∏ i ∈ t, W i := Finset.prod_le_prod_of_subset_of_one_le₀ ht
      (fun _ _ => norm_nonneg _) (fun i _ _ => (le_add_of_nonneg_right
        (mul_nonneg (div_nonneg cp.le (P.pos i).le) rp)).trans (M i))

end PositiveProduct
end KiwiLean.R406
