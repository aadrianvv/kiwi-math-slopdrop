import KiwiLean.P5d.SmoothCompose

/-! A choice of the smoothing, tail and central scales. All powers
are fixed; implicit moment constants affect only the onset. -/
namespace KiwiLean.P5d.Smooth
open MeasureTheory Real Filter Matrix Finset
noncomputable section

variable {k d : ℕ} {A M c C L : ℝ}

private theorem cheap (hk : (1:ℝ) ≤ k) (hc : 8*C ≤ k) :
    C*(k:ℝ)^3 / (k:ℝ)^10 ≤ small k := by
  have hp := zero_lt_one.trans_le hk
  have hh : C/(k:ℝ)^2 ≤ 1/8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc,hk]
  calc
    _ = C/(k:ℝ)^2 * ((k:ℝ)⁻¹)^5 := by field_simp
    _ ≤ 1/8 * ((k:ℝ)⁻¹)^5 := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by unfold small; ring

private theorem accurate (hk : 0 < k) (hc : 20 ≤ c*L) :
    7*((2:ℝ)^k)^4 * exp (-(c*(L*k))) ≤ tiny k := by
  let N := (2:ℝ)^k
  have hN : 2 ≤ N := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ k from hk))
  have hn : 0 < N := by unfold N; positivity
  have ht : N^20 ≤ exp (c*(L*k)) := by
    have hl : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have he : N^20 = exp (((k*20:ℕ):ℝ)*log 2) := by
      unfold N
      rw [exp_nat_mul,exp_log (by norm_num),pow_mul]
    rw [he,exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)]
  have he : tiny k = (N^6)⁻¹/8 := by
    unfold tiny N
    rw [Nat.mul_comm 6 k,pow_mul,inv_pow,inv_pow]
  rw [exp_neg,he]
  refine le_trans (mul_le_mul_of_nonneg_left (inv_anti₀
    (by positivity : 0 < N^20) ht) (by positivity : 0 ≤ 7*N^4)) ?_
  have hx : 56 ≤ N^10 := le_trans (by norm_num : (56:ℝ) ≤ 2^10)
    (pow_le_pow_left₀ (by norm_num) hN 10)
  field_simp
  change 7*N^4*8 ≤ N^14
  linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ N^4)]

set_option maxHeartbeats 600000 in
theorem eventual_prepared (ha : 1 ≤ A) (hc : 0 < c) (hm : 1 ≤ M) :
    ∀ᶠ k : ℕ in atTop, ∃ R : ℝ, Prepared k A c M R := by
  let L := 1+20/c
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hl : 20 ≤ c*L := by
    unfold L
    rw [mul_add,mul_one,mul_div_cancel₀ _ hc.ne']
    linarith only [hc]
  have hu : Tendsto (fun k : ℕ ↦ (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hu.eventually (eventually_ge_atTop M),
    hu.eventually (eventually_ge_atTop (8*cost (A*L) M)),
    hu.eventually (eventually_ge_atTop (A*L/c)),
    hu.eventually (eventually_ge_atTop (2*(A*L)^2*M)),
    hu.eventually (eventually_ge_atTop (8*(24*A*L^2)))] with k h₀ h₁ h₂ h₃ h₄ h₅
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h₀
  have hk₀ := zero_lt_one.trans_le hk
  have hA := zero_lt_one.trans_le ha
  have hM := zero_lt_one.trans_le hm
  have hL₀ := zero_lt_one.trans_le hL
  have hK : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (show k < 2^k from Nat.lt_two_pow_self).le
  have hn := hk.trans hK
  have hx := accurate h₀ hl
  have hz : (A*(L*k))/(k:ℝ)^10 = A*L/(k:ℝ)^9 := by field_simp
  refine ⟨L*k,one_le_pow₀ hk,one_le_mul_of_one_le_of_one_le hL hk,?_,?_,?_,?_,?_,?_⟩
  · rw [show cost (A*(L*k)) M = cost (A*L) M * (k:ℝ)^3 by unfold cost; ring]
    exact cheap hk h₂
  · rw [hz,div_le_iff₀ (by positivity)]
    have hh := (div_le_iff₀ hc).mp h₃
    have hb : (k:ℝ) ≤ (k:ℝ)^9 := le_self_pow₀ hk (by decide)
    exact hh.trans ((mul_le_mul_of_nonneg_right hb hc.le).trans_eq (mul_comm _ _))
  · rw [hz,div_pow,← pow_mul,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h₄,le_self_pow₀ hk (show (9*2:ℕ) ≠ 0 by decide)]
  · refine le_trans (b := 2*(3*(k:ℝ))*(4*A*(L*k)*((L*k)/(k:ℝ)^10))) ?_ ?_
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hk]) (by norm_num : (0:ℝ) ≤ 2))
          (by positivity)
    · exact le_trans (le_of_eq (by ring)) (cheap hk h₅)
  · have hh : 2*((k:ℝ)+2)+1 ≤ 7*(2:ℝ)^k := by linarith only [hk,hK]
    calc
      _ ≤ 7*(2:ℝ)^k * ((2:ℝ)^k * exp (-(c*(L*k))) * (2:ℝ)^k) := by
        exact mul_le_mul hh (mul_le_mul_of_nonneg_left (h₁.trans hK) (by positivity))
          (by positivity) (by positivity)
      _ = 7*((2:ℝ)^k)^3 * exp (-(c*(L*k))) := by ring
      _ ≤ 7*((2:ℝ)^k)^4 * exp (-(c*(L*k))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hn (by decide : 3 ≤ 4)) (by norm_num)) (exp_pos _).le
      _ ≤ _ := hx
  · calc
      _ ≤ 7*((2:ℝ)^k*((2:ℝ)^k * exp (-(c*(L*k))) * ((2:ℝ)^k)^2)) := by
        exact mul_le_mul (by norm_num : (2:ℝ) ≤ 7)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hM.le (h₁.trans hK) 2) (by positivity)) (by positivity))
          (by positivity) (by norm_num)
      _ = 7*((2:ℝ)^k)^4 * exp (-(c*(L*k))) := by ring
      _ ≤ _ := hx

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {X : Ω → ℕ → VectorD d} {μ : ProbabilityMeasure (VectorD d)}
  {S : Matrix (Fin d) (Fin d) ℝ}

theorem eventual_local_price (h : WalkIID X (P : Measure Ω)) (hd : 0 < d) (hs : S.PosDef)
    (hμ : (P : Measure Ω).map (fun ω ↦ X ω 0) = (μ : Measure (VectorD d)))
    (he : stepCovariance X (P : Measure Ω) = S)
    (hlocal : ∃ r : ℝ, 0 < r ∧ ∀ L : VectorD d →L[ℝ] ℝ, ‖L‖ < r →
      Integrable (fun ω ↦ exp (L (X ω 0))) (P : Measure Ω)) :
    ∀ᶠ k : ℕ in atTop, LocalPrice μ (stepLaw S) k := by
  obtain ⟨c,hc,hi⟩ := norm_exp_of_local h hd hμ hlocal
  obtain ⟨M,hM,h₁,h₂⟩ := matched_budget hd S hc hi
  filter_upwards [eventual_prepared (size_one S⁻¹) hc hM,eventually_gt_atTop 0] with k hp hk
  obtain ⟨R,hR⟩ := hp
  exact hR.local_price hk hs h₁ h₂ (moments_of_iid h hμ he)

#print axioms eventual_prepared
#print axioms eventual_local_price
end
end KiwiLean.P5d.Smooth