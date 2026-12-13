module
public import KiwiLean.P5a.Blocks
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Uniform control relative to the expectation. Summing the first-passage
inequality gives the lower tail without breaking the time interval into blocks. -/
@[expose] public section
namespace KiwiLean.P5a
open Finset MeasureTheory

noncomputable def meanLis {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (μ : Measure Ω) (n : ℕ) : ℝ := ∫ ω, (lis n (sample X ω) : ℝ) ∂μ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {n m u : ℕ}

lemma IID.integrable_lis (h : IID X μ) (n : ℕ) :
    Integrable (fun ω => (lis n (sample X ω) : ℝ)) μ := by
  refine (integrable_const (n:ℝ)).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · exact ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      ((measurable_lis n).comp h.sample_meas)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (lis_le_n n _)

lemma IID.mean_eq_sum (h : IID X μ) (hm : n ≤ m) :
    meanLis X μ n = ∑ i ∈ range m, μ.real (sample X ⁻¹' reach n (i+1)) := by
  classical
  let A (i : ℕ) := sample X ⁻¹' reach n (i+1)
  have ha (i) : MeasurableSet (A i) := (reach_meas n (i+1)).preimage h.sample_meas
  have he (ω : Ω) : (lis n (sample X ω) : ℝ) = ∑ i ∈ range m, (A i).indicator 1 ω := by
    let r := lis n (sample X ω)
    have hr : r ≤ m := (lis_le_n n _).trans hm
    have hf : (range m).filter (fun i => i+1 ≤ r) = range r := by
      ext i; simp only [mem_filter,mem_range]; omega
    calc
      _ = ∑ i ∈ range m, if i+1 ≤ r then (1:ℝ) else 0 := by rw [sum_boole,hf,card_range]
      _ = _ := by
        apply sum_congr rfl
        intro i _
        by_cases hi : ω ∈ A i
        · rw [Set.indicator_of_mem hi,ite_eq_left (show i+1 ≤ r from hi)]; rfl
        · rw [Set.indicator_of_notMem hi,ite_eq_right (show ¬ i+1 ≤ r from hi)]
  unfold meanLis
  simp_rw [he]
  refine (integral_finsetSum (μ := μ) (f := fun i => (A i).indicator (1 : Ω → ℝ))
    (range m) (fun i _ => (integrable_const (1:ℝ)).indicator (ha i))).trans ?_
  exact sum_congr rfl fun i _ => integral_indicator_one (ha i)

theorem IID.markov (h : IID X μ) (n u : ℕ) :
    u * μ.real (sample X ⁻¹' reach n u) ≤ meanLis X μ n := by
  rw [h.mean_eq_sum (Nat.le_add_left n u),sum_range_add]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => measureReal_nonneg)
  calc
    _ = ∑ _i ∈ range u, μ.real (sample X ⁻¹' reach n u) := by simp
    _ ≤ _ := sum_le_sum fun i hi => measureReal_mono fun _ hw =>
      le_trans (show i+1 ≤ u from mem_range.mp hi) hw

theorem IID.reverse_markov (h : IID X μ) (n : ℕ) (hu : 0 < u) :
    μ.real (sample X ⁻¹' (reach n u)ᶜ) * meanLis X μ n ≤ u := by
  have he := h.mean_eq_sum (Nat.le_add_left n u)
  rw [sum_range_add] at he
  have h₀ : (∑ i ∈ range u, μ.real (sample X ⁻¹' reach n (i+1))) ≤ u := by
    simpa using sum_le_card_nsmul (range u) (fun i => μ.real (sample X ⁻¹' reach n (i+1)))
      1 (fun _ _ => measureReal_le_one)
  have h₁ : (∑ i ∈ range n, μ.real (sample X ⁻¹' reach n (u+i+1))) ≤
      μ.real (sample X ⁻¹' reach n u) * meanLis X μ n := by
    rw [h.mean_eq_sum (le_refl n), mul_sum]
    apply sum_le_sum
    intro i _
    rw [add_assoc]
    exact h.reach_add hu n _
  rw [Set.preimage_compl,measureReal_compl ((reach_meas n u).preimage h.sample_meas),probReal_univ]
  linarith only [he,h₀,h₁]

lemma one_le_lis (hn : 0 < n) (x : ℕ → ℝ) : 1 ≤ lis n x := by
  rw [← card_singleton (a := 0)]
  apply card_le_lis (singleton_subset_iff.mpr (mem_range.mpr hn))
  intro i hi j hj _
  simp only [mem_coe,mem_singleton] at hi hj
  rw [hi,hj]

lemma IID.one_le_mean (h : IID X μ) (hn : 0 < n) : 1 ≤ meanLis X μ n := by
  have he : reach n 1 = Set.univ := Set.eq_univ_of_forall (one_le_lis hn)
  simpa [he] using h.markov n 1

/-- Uniform tightness of both ratios for every iid real walk. -/
theorem IID.tight (h : IID X μ) (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t * meanLis X μ n ≤ (lis n (sample X ω):ℝ)} ≤ 1/t ∧
    μ.real {ω | (lis n (sample X ω):ℝ) < meanLis X μ n / t} ≤ 2/t := by
  have hp := zero_lt_one.trans_le (h.one_le_mean hn)
  constructor
  · have he : {ω | t * meanLis X μ n ≤ (lis n (sample X ω):ℝ)} =
        sample X ⁻¹' reach n ⌈t * meanLis X μ n⌉₊ := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_preimage,reach,Nat.ceil_le]
    rw [he,le_div_iff₀ ht]
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc,mul_comm _ (t * _),one_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.le_ceil _) measureReal_nonneg).trans (h.markov _ _)
  · by_cases hx : meanLis X μ n / t ≤ 1
    · have he : {ω | (lis n (sample X ω):ℝ) < meanLis X μ n / t} = ∅ := by
        exact Set.eq_empty_of_forall_notMem fun ω => not_lt_of_ge
          (hx.trans (Nat.one_le_cast.mpr (one_le_lis hn _)))
      rw [he,measureReal_empty]
      positivity
    · have hy : 0 < meanLis X μ n / t := div_pos hp ht
      have he : {ω | (lis n (sample X ω):ℝ) < meanLis X μ n / t} =
          sample X ⁻¹' (reach n ⌈meanLis X μ n / t⌉₊)ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_compl_iff,reach,not_le,Nat.lt_ceil]
      rw [he]
      apply le_of_mul_le_mul_right _ hp
      refine (h.reverse_markov _ (Nat.ceil_pos.mpr hy)).trans ?_
      rw [div_mul_eq_mul_div, mul_div_assoc]
      linarith only [hx, Nat.ceil_lt_add_one hy.le]

end KiwiLean.P5a
