module
public import KiwiLean.P5a.Mean

/-! Finite sample comparison to the mean. The lower bound uses disjoint
blocks together with subadditivity of the mean, without a growth assumption. -/
@[expose] public section
namespace KiwiLean.P5a
open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ}

theorem IID.mean_mono (h : IID X μ) {m n : ℕ} (hm : m ≤ n) : meanLis X μ m ≤ meanLis X μ n :=
  integral_mono (h.integrable_lis _) (h.integrable_lis _) fun _ => Nat.cast_le.mpr (lis_mono _ hm)

theorem IID.mean_add (h : IID X μ) (m n : ℕ) :
    meanLis X μ (m+n) ≤ meanLis X μ m + meanLis X μ n := by
  let F (x : ℕ → ℝ) := (lis n x : ℝ)
  have he := (h.shift_law m).comp (show Measurable F from
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_lis n))
  have hi : Integrable (F ∘ shift m ∘ sample X) μ := he.symm.integrable_snd (h.integrable_lis n)
  unfold meanLis
  change _ ≤ _ + ∫ ω, (F ∘ sample X) ω ∂μ
  rw [← he.integral_eq,← integral_add (h.integrable_lis m) hi]
  refine integral_mono (h.integrable_lis _) ((h.integrable_lis m).add hi) ?_
  intro ω
  simpa only [Nat.cast_add,F,Function.comp_apply,Pi.add_apply] using
    (Nat.cast_le (α := ℝ)).mpr (lis_add_le m n (sample X ω))

theorem IID.mean_double (h : IID X μ) (n : ℕ) :
    meanLis X μ (n+n) ≤ 2 * meanLis X μ n := by
  rw [two_mul]; exact h.mean_add n n

theorem IID.mean_mul (h : IID X μ) (j m : ℕ) :
    meanLis X μ (j*m) ≤ (j:ℝ) * meanLis X μ m := by
  induction j with
  | zero => simp [meanLis]
  | succ j ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (h.mean_add _ _).trans (add_le_add_left ih _)

theorem IID.mean_upper_tail (h : IID X μ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    μ.real {ω | (lis n (sample X ω):ℝ) > 3*j*meanLis X μ n} ≤ (1/2:ℝ)^j := by
  let M := meanLis X μ n
  have hm : 1 ≤ M := h.one_le_mean hn
  have hm' : 0 < M := by linarith
  let u := ⌈2*M⌉₊
  have hu : 0 < u := Nat.ceil_pos.mpr (by positivity)
  have h₁ : (u:ℝ) ≤ 3*M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2*M by positivity)
    unfold u
    linarith
  have h₂ : μ.real (sample X ⁻¹' reach n u) ≤ 1/2 := by
    have hb := (mul_le_mul_of_nonneg_right (Nat.le_ceil (2*M)) measureReal_nonneg).trans
      (h.markov n u)
    change 2*M * μ.real (sample X ⁻¹' reach n u) ≤ M at hb
    apply le_of_mul_le_mul_left _ hm'
    linarith
  refine (measureReal_mono ?_).trans ((h.upper_tail hu n j).trans
    (pow_le_pow_left₀ measureReal_nonneg h₂ _))
  intro ω hw
  change j*u ≤ lis n (sample X ω)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg j)).trans ?_
  rw [← mul_assoc,mul_comm (j:ℝ)]
  exact le_of_lt hw

theorem IID.mean_lower_tail (h : IID X μ) {n j : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) :
    μ.real {ω | meanLis X μ n > 8*(j:ℝ)*(lis n (sample X ω):ℝ)} ≤ (1/2:ℝ)^j := by
  let m := n/j
  have hm : 0 < m := Nat.div_pos hn hj
  have hnm : n ≤ (2*j)*m := by
    have hi := Nat.mod_lt n (show 0 < j from hj)
    have he : n%j + j*m = n := Nat.mod_add_div _ _
    have hle := Nat.le_mul_of_pos_right j hm
    rw [mul_assoc,two_mul]
    omega
  have hM : meanLis X μ n ≤ 2*j*meanLis X μ m := by
    refine (h.mean_mono hnm).trans ?_
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using h.mean_mul (2*j) m
  let u := ⌈meanLis X μ m / 4⌉₊
  have he : sample X ⁻¹' (reach m u)ᶜ =
      {ω | (lis m (sample X ω):ℝ) < meanLis X μ m / 4} := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_compl_iff,reach,not_le,u,Nat.lt_ceil]
  have hs := (h.tight hm (by norm_num : (0:ℝ)<4)).2
  rw [← he,Set.preimage_compl,measureReal_compl ((reach_meas m u).preimage h.sample_meas),
    probReal_univ] at hs
  have hp : 0 ≤ 1-μ.real (sample X ⁻¹' reach m u) := sub_nonneg.mpr measureReal_le_one
  refine (measureReal_mono ?_).trans ((h.lower_tail m u j).trans
    (pow_le_pow_left₀ hp (by linarith only [hs]) _))
  intro ω hw
  change ¬ u ≤ lis (j*m) (sample X ω)
  rw [not_le]
  unfold u
  apply Nat.lt_ceil.mpr
  refine lt_of_le_of_lt (Nat.cast_le.mpr (lis_mono _ (show j*m ≤ n from Nat.mul_div_le n j))) ?_
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (8:ℝ)*j by positivity)
  convert lt_of_lt_of_le hw hM using 1
  ring

end KiwiLean.P5a
