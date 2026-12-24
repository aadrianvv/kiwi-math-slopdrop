module

public import KiwiLean.P6a.DegreeEntropyBasic

/-! A one-sided sampling estimate for regularized degree entropy. -/

@[expose] public section
namespace KiwiLean.P6a
open Finset Real Function
noncomputable section

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {τ : ℝ} {m : ℕ}

private def pairError (τ : ℝ) (i j : Fin m) (f : Fin m → V) : ℝ :=
  (TightLaw.absent G (f i) (f j) - nonadjFrac G (f i)) / (nonadjFrac G (f i) + τ)

private lemma sample_log_tangent (hτ : 0 < τ) (hm : 0 < m)
    (f : Fin m → V) (i : Fin m) :
    log (nonadjFrac (G.comap f) i + τ) ≤ log (nonadjFrac G (f i) + τ) +
      (∑ j, pairError G τ i j f) / m := by
  have hp := add_pos_of_nonneg_of_pos (nonadjFrac_nonneg G (f i)) hτ
  have hq := add_pos_of_nonneg_of_pos (nonadjFrac_nonneg (G.comap f) i) hτ
  have ht := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at ht
  apply sub_le_iff_le_add'.mp
  refine ht.trans_eq ?_
  have he : nonadjFrac (G.comap f) i = (∑ j, TightLaw.absent G (f i) (f j)) / m := by
    rw [nonadjFrac,Fintype.card_fin]
    rfl
  rw [he]
  simp only [pairError, div_eq_mul_inv, ← sum_mul, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

variable [Nonempty V]

private lemma off_diagonal (τ : ℝ) {i j : Fin m} (h : j ≠ i) :
    (∑ f, pairError G τ i j f) = 0 := by
  apply mul_left_cancel₀ (by positivity : (Fintype.card V:ℝ) ≠ 0)
  rw [mul_zero,resample j]
  refine sum_eq_zero fun f _ => ?_
  simp only [pairError,update_self,update_of_ne h.symm,div_eq_mul_inv,← sum_mul,
    sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
  rw [nonadjFrac,mul_div_cancel₀ _ (by positivity),sub_self,zero_mul]

private lemma pair_error_sum (hτ : 0 < τ) (i : Fin m) :
    (∑ f : Fin m → V, ∑ j, pairError G τ i j f) ≤
      (Fintype.card (Fin m → V):ℝ) / τ := by
  rw [sum_comm, sum_eq_single i (fun j _ hj => off_diagonal G τ hj) (by simp)]
  have he : (Fintype.card (Fin m → V):ℝ) / τ = ∑ _ : Fin m → V, 1 / τ := by simp [div_eq_mul_inv]
  rw [he]
  apply sum_le_sum
  intro f _
  have hn := nonadjFrac_nonneg G (f i)
  apply div_le_div₀ zero_le_one _ hτ (le_add_of_nonneg_left hn)
  have he' : TightLaw.absent G (f i) (f i) = 1 := by simp [TightLaw.absent]
  exact (sub_le_self _ hn).trans_eq he'

private lemma sample_sum_log (hτ : 0 < τ) (hm : 0 < m) :
    (∑ f : Fin m → V, ∑ i, log (nonadjFrac (G.comap f) i + τ)) ≤
      (∑ f : Fin m → V, ∑ i, log (nonadjFrac G (f i) + τ)) +
        (Fintype.card (Fin m → V):ℝ) / τ := by
  have he : (Fintype.card (Fin m → V):ℝ) / τ =
      ∑ _ : Fin m, (Fintype.card (Fin m → V):ℝ) / τ / m := by
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_div_cancel₀ _ (by positivity)]
  rw [he,sum_comm,sum_comm (f := fun f : Fin m → V => fun i =>
    log (nonadjFrac G (f i) + τ)),← sum_add_distrib]
  apply sum_le_sum
  intro i _
  refine (sum_le_sum (s := univ) (fun f _ => sample_log_tangent G hτ hm f i)).trans ?_
  rw [sum_add_distrib]
  apply add_le_add_right
  simp only [div_eq_mul_inv,← sum_mul]
  exact mul_le_mul_of_nonneg_right (pair_error_sum G hτ i) (by positivity)

/-- Sampling only loses the diagonal term of the tangent estimate.
The off-diagonal terms vanish by resampling the second coordinate. -/
theorem degreeEntropy_sample (hτ : 0 < τ) (hm : 0 < m) :
    degreeEntropy τ G - 1/(τ*m) ≤
      (∑ f : Fin m → V, degreeEntropy τ (G.comap f)) / (Fintype.card (Fin m → V):ℝ) := by
  let M := (Fintype.card (Fin m → V):ℝ)
  have hM : 0 < M := by unfold M; positivity
  have hm' : (0:ℝ) < m := by positivity
  have hs := div_le_div_of_nonneg_right (sample_sum_log G hτ hm) hM.le
  unfold M at hs
  rw [add_div, sample_mean m (fun i => log (nonadjFrac G i + τ))] at hs
  have he : (Fintype.card (Fin m → V):ℝ) / τ / (Fintype.card (Fin m → V):ℝ) = 1 / τ := by
    field_simp
  rw [he] at hs
  apply (mul_le_mul_iff_right₀ hm').mp
  simp only [degreeEntropy,Fintype.card_fin,div_eq_mul_inv,← sum_mul,sum_neg_distrib]
  simp only [div_eq_mul_inv] at hs
  rw [mul_sub, mul_inv, show (m:ℝ) * (1 * (τ⁻¹ * (m:ℝ)⁻¹)) = τ⁻¹ by field_simp,
    ← mul_assoc (m:ℝ) _ (Fintype.card (Fin m → V):ℝ)⁻¹, mul_left_comm (m:ℝ) _ (m:ℝ)⁻¹,
    mul_inv_cancel₀ hm'.ne']
  linarith only [hs]

end
end KiwiLean.P6a
