import KiwiLean.P5a.Scale

/-! Sharp lower bounds survive random time changes. The sampled walk
can be dependent on its clock; only its own iid law and the first moment
of the clock are used. -/
namespace KiwiLean.P5a
open MeasureTheory Filter Finset
noncomputable section

/-- Order-preserving observations, including a common translation, suffice. -/
theorem lis_le_of_observations {x y : ℕ → ℝ} {T : ℕ → ℕ} {m n : ℕ}
    (ht : StrictMono T) (hn : ∀ i < m, T i < n)
    (ho : ∀ i j, walk y i ≤ walk y j → walk x (T i) ≤ walk x (T j)) :
    lis m y ≤ lis n x := by
  apply lis_le
  intro s hs hm
  let e : ℕ ↪ ℕ := ⟨T,ht.injective⟩
  rw [← card_map (f := e)]
  apply card_le_lis
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact mem_range.mpr (hn i (mem_range.mp (hs hi)))
  intro i hi j hj hij
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hj
  exact ho a b (hm ha hb (ht.le_iff_le.mp hij))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : ℕ → Ω → ℝ}

/-- If at least half the paths contain a copy, the means are comparable.
There is no independence hypothesis relating the two paths. -/
theorem IID.mean_of_embedding (hX : IID X μ) (hY : IID Y μ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {B : Set Ω} (hB : μ.real B ≤ 1/2)
    (he : ∀ᵐ ω ∂μ, ω ∉ B → lis m (sample Y ω) ≤ lis n (sample X ω)) :
    meanLis Y μ m ≤ 64 * meanLis X μ n := by
  let A := {ω | 8 * meanLis X μ n ≤ (lis n (sample X ω):ℝ)}
  let C := {ω | (lis m (sample Y ω):ℝ) < meanLis Y μ m / 8}
  have ha : μ.real A ≤ 1/8 := (hX.tight hn (by norm_num : (0:ℝ) < 8)).1
  have hc : μ.real C ≤ 2/8 := (hY.tight hm (by norm_num : (0:ℝ) < 8)).2
  by_contra! h
  have hall : μ Set.univ ≤ μ (B ∪ (A ∪ C)) := by
    apply measure_mono_ae
    filter_upwards [he] with ω hw
    intro _
    by_cases h₁ : ω ∈ B
    · exact Or.inl h₁
    by_cases h₂ : ω ∈ A
    · exact Or.inr (Or.inl h₂)
    refine Or.inr (Or.inr ?_)
    change (lis m (sample Y ω):ℝ) < meanLis Y μ m / 8
    change ¬ 8 * meanLis X μ n ≤ (lis n (sample X ω):ℝ) at h₂
    exact (Nat.cast_le.mpr (hw h₁)).trans_lt (by linarith only [h,h₂])
  have H : μ.real Set.univ ≤ μ.real (B ∪ (A ∪ C)) :=
    ENNReal.toReal_mono (measure_ne_top _ _) hall
  rw [probReal_univ] at H
  linarith only [H,hB,ha,hc,measureReal_union_le (μ := μ) B (A ∪ C),
    measureReal_union_le (μ := μ) A C]

/-- At the same sample size, a clock with mean at most kn/2 costs a
constant factor, not a rescaling of the target function. -/
theorem IID.mean_of_random_clock (hX : IID X μ) (hY : IID Y μ)
    (T : Ω → ℕ → ℕ) {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (ht : ∀ᵐ ω ∂μ, StrictMono (T ω) ∧ ∀ i j,
      walk (sample Y ω) i ≤ walk (sample Y ω) j →
      walk (sample X ω) (T ω i) ≤ walk (sample X ω) (T ω j))
    (hi : Integrable (fun ω ↦ (T ω n : ℝ)) μ)
    (hmean : (∫ ω, (T ω n : ℝ) ∂μ) ≤ k * (n:ℝ) / 2) :
    meanLis Y μ n ≤ (64 * k : ℝ) * meanLis X μ n := by
  let B := {ω | (k:ℝ)*n ≤ (T ω n : ℝ)}
  have hb : μ.real B ≤ 1/2 := by
    have H := (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun ω ↦ Nat.cast_nonneg (T ω n)) hi ((k:ℝ)*n)).trans hmean
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)*n)
    change (k:ℝ)*n * μ.real B ≤ _ at H
    linarith only [H]
  have he : ∀ᵐ ω ∂μ, ω ∉ B → lis n (sample Y ω) ≤ lis (k*n) (sample X ω) := by
    filter_upwards [ht] with ω hw
    intro hω
    have hlt : T ω n < k*n := by
      have hh : (T ω n : ℝ) < (k:ℝ)*n := lt_of_not_ge hω
      exact_mod_cast hh
    exact lis_le_of_observations hw.1 (fun _ h ↦ (hw.1 h).trans hlt) hw.2
  refine (hX.mean_of_embedding hY hn (Nat.mul_pos hk hn) hb he).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hX.mean_mul k n) (by norm_num)

/-- A positive lower bound at any scale transfers unchanged in order. -/
theorem IID.lower_of_random_clock (hX : IID X μ) (hY : IID Y μ)
    (T : Ω → ℕ → ℕ) {k : ℕ} (hk : 0 < k)
    (ht : ∀ᵐ ω ∂μ, StrictMono (T ω) ∧ ∀ i j,
      walk (sample Y ω) i ≤ walk (sample Y ω) j →
      walk (sample X ω) (T ω i) ≤ walk (sample X ω) (T ω j))
    (hclock : ∀ᶠ n in atTop, Integrable (fun ω ↦ (T ω n : ℝ)) μ ∧
      (∫ ω, (T ω n : ℝ) ∂μ) ≤ k * (n:ℝ) / 2)
    {F : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hl : ∀ᶠ n in atTop, c * F n ≤ meanLis Y μ n) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b * F n ≤ meanLis X μ n := by
  refine ⟨c/(64*k),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,hclock,hl] with n hn hm h
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (meanLis X μ n)]
  exact h.trans (hX.mean_of_random_clock hY T hn hk ht hm.1 hm.2)

#print axioms IID.mean_of_random_clock
#print axioms IID.lower_of_random_clock
end
end KiwiLean.P5a
