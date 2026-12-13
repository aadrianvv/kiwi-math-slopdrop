import KiwiLean.P5d.TailMoment

/-! A capped rare-event estimate directly from the restart tail.
It is enough to sum finitely many slices. No independence of the
exceptional event and the score is needed. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Finset Real
noncomputable section

variable {p u N : ℕ}

theorem absorb_power (hp : 0 < p) (j : ℕ) :
    ((j:ℝ)+1)^p ≤ (8*(p:ℝ))^p*(8/7:ℝ)^j := by
  have ha : (1:ℝ) ≤ p := by exact_mod_cast hp
  have he : exp (1/8) ≤ 8/7 := by
    have hh := Real.add_one_le_exp (-(1/8))
    rw [exp_neg] at hh
    have ht := mul_le_mul_of_nonneg_right hh (exp_pos (1/8)).le
    rw [inv_mul_cancel₀ (exp_pos _).ne'] at ht
    linarith only [ht]
  have hb : (j:ℝ)+1 ≤ 8*(p:ℝ)*exp ((j:ℝ)/(8*p)) := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((j:ℝ)/(8*p)))
      (show 0 ≤ 8*(p:ℝ) by positivity)
    rw [mul_add,mul_div_cancel₀ _ (by positivity),mul_one] at hh
    linarith only [hh,ha]
  refine (pow_le_pow_left₀ (by positivity) hb p).trans ?_
  rw [mul_pow,← Real.exp_nat_mul,show (p:ℝ)*((j:ℝ)/(8*p)) = j*(1/8:ℝ) by field_simp,
    Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (by positivity)

theorem slice_bound {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (j : ℕ)
    (h₁ : x ≤ a^2) (h₂ : x ≤ (1/2:ℝ)^j) :
    x ≤ a * (3/4:ℝ)^j := by
  have hh : x^2 ≤ (a*(3/4:ℝ)^j)^2 := by
    rw [mul_pow,← pow_mul,Nat.mul_comm j, pow_mul,sq x]
    exact mul_le_mul h₁ (h₂.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _))
      hx (sq_nonneg _)
  exact le_of_sq_le_sq hh (by positivity)

theorem six_sevenths (N : ℕ) : (∑ j ∈ range N, (6/7:ℝ)^j) ≤ 7 := by
  have he (n : ℕ) : (∑ j ∈ range n, (6/7:ℝ)^j) + 7*(6/7:ℝ)^n = 7 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      linarith only [ih]
  linarith only [he N,show 0 ≤ (6/7:ℝ)^N by positivity]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {S : Set Ω} {a : ℝ}

theorem rare_moment (hg : Geometric μ X u) (hu : 0 < u)
    (hb : ∀ ω, X ω ≤ N) (hm : ∀ j, MeasurableSet {ω | j ≤ X ω})
    (hp : 0 < p) (hs : MeasurableSet S) (ha : 0 ≤ a) (he : μ.real S ≤ a^2) :
    (∫ ω, S.indicator (fun w ↦ (X w:ℝ)^p) ω ∂μ) ≤ 7*a*(8*(p:ℝ)*u)^p := by
  let A (j : ℕ) := S ∩ {ω | j*u ≤ X ω}
  let c (j : ℕ) := (((j:ℝ)+1)*u)^p
  have hA (j : ℕ) : MeasurableSet (A j) := hs.inter (hm _)
  have hc (j : ℕ) : 0 ≤ c j := by unfold c; positivity
  have h₁ (j : ℕ) : μ.real (A j) ≤ a*(3/4:ℝ)^j :=
    slice_bound measureReal_nonneg ha j
      ((measureReal_mono Set.inter_subset_left (measure_ne_top μ _)).trans he)
      ((measureReal_mono Set.inter_subset_right (measure_ne_top μ _)).trans (hg j))
  have h₂ (j : ℕ) : μ.real (A j)*c j ≤ a*(8*(p:ℝ)*u)^p*(6/7:ℝ)^j := by
    refine le_trans (mul_le_mul_of_nonneg_right (h₁ j) (hc j)) ?_
    unfold c
    rw [mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (absorb_power hp j) (show 0 ≤ (u:ℝ)^p by positivity)) (by positivity)) ?_
    rw [show (6/7:ℝ) = 3/4*(8/7) by norm_num,
      mul_pow (3/4:ℝ) (8/7:ℝ) j,mul_pow (8*(p:ℝ)) (u:ℝ) p]
    exact le_of_eq (by ring)
  have hi := integrable_layers (φ := fun k ↦ (k:ℝ)^p) μ hb hm (by simp [hp.ne'])
  have hi' (j : ℕ) (_ : j ∈ range (N+1)) :
      Integrable ((A j).indicator (fun _ ↦ c j)) μ := (integrable_const _).indicator (hA j)
  calc
    _ ≤ ∫ ω, ∑ j ∈ range (N+1), (A j).indicator (fun _ ↦ c j) ω ∂μ := by
      apply integral_mono (hi.indicator hs) (integrable_finsetSum _ hi')
      intro ω
      have hn (j : ℕ) (_ : j ∈ range (N+1)) : 0 ≤ (A j).indicator (fun _ ↦ c j) ω :=
        Set.indicator_nonneg (fun _ _ ↦ hc j) ω
      by_cases hw : ω ∈ S
      · let j := X ω / u
        have hj : j ∈ range (N+1) :=
          mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans (hb ω)))
        have hmem : ω ∈ A j := ⟨hw,Nat.div_mul_le_self _ _⟩
        refine le_trans ?_ (single_le_sum hn hj)
        rw [Set.indicator_of_mem hw,Set.indicator_of_mem hmem]
        have hl : X ω < (j+1)*u := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self _)
        exact pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast hl.le : (X ω:ℝ) ≤ ((j:ℝ)+1)*u) p
      · rw [Set.indicator_of_notMem hw]
        exact sum_nonneg hn
    _ = ∑ j ∈ range (N+1), μ.real (A j)*c j := by
      rw [integral_finsetSum _ hi']
      exact sum_congr rfl (fun j _ ↦ by
        rw [integral_indicator_const _ (hA j),smul_eq_mul])
    _ ≤ ∑ j ∈ range (N+1), a*(8*(p:ℝ)*u)^p*(6/7:ℝ)^j :=
      sum_le_sum (fun j _ ↦ h₂ j)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (six_sevenths _) (by positivity)).trans_eq (by ring)

#print axioms rare_moment
end
end KiwiLean.P5d.High
