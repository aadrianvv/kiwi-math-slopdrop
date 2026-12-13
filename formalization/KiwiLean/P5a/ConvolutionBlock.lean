import KiwiLean.P5a.RandomClock
import KiwiLean.P5a.UpperReduction
import Mathlib.Probability.Moments.Variance

/-! Blocking by a fixed convolution power preserves the two-sided order
of the mean LIS, without changing the observation horizon in the estimates. -/
namespace KiwiLean.P5a
open Finset Filter MeasureTheory ProbabilityTheory
noncomputable section

def blockStep (k : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ := walk (shift (k*i) x) k

theorem walk_blockStep (k : ℕ) (x : ℕ → ℝ) (i : ℕ) :
    walk (blockStep k x) i = walk x (k*i) := by
  induction i with
  | zero => simp [walk]
  | succ i ih =>
    rw [show walk (blockStep k x) (i+1) = walk (blockStep k x) i + blockStep k x i
      from sum_range_succ _ _,ih,Nat.mul_succ,walk_add]
    rfl

theorem measurable_blockStep (k : ℕ) : Measurable (blockStep k) := by
  refine Measurable.of_eval (fun i ↦ ?_)
  exact (measurable_walk k).comp
    (show Measurable (shift (k*i)) from Measurable.of_eval fun _ ↦ measurable_pi_apply _)

variable {k n : ℕ}
theorem lis_blockStep_le (hk : 0 < k) (n : ℕ) (x : ℕ → ℝ) :
    lis n (blockStep k x) ≤ lis (k*n) x := by
  refine lis_le_of_observations (T := fun i ↦ k*i)
    (fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left h hk)
    (fun _ h ↦ Nat.mul_lt_mul_of_pos_left h hk) ?_
  intro i j
  rw [walk_blockStep,walk_blockStep]
  exact id

theorem lis_le_residue_sum (hk : 0 < k) (n : ℕ) (x : ℕ → ℝ) :
    lis n x ≤ ∑ r ∈ range k, lis n (blockStep k (shift r x)) := by
  apply lis_le
  intro s hs hm
  have hf : (↑s : Set ℕ).MapsTo (fun i ↦ i % k) (range k) :=
    fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ hk)
  rw [card_eq_sum_card_fiberwise hf]
  refine sum_le_sum (fun r _ ↦ ?_)
  let t := s.filter (fun i ↦ i%k = r)
  have he (i : ℕ) (hi : i ∈ t) : r + k*(i/k) = i := by
    rw [← (mem_filter.mp hi).2]
    exact Nat.mod_add_div _ _
  have hinj : Set.InjOn (fun i ↦ i/k) (t : Set ℕ) := by
    intro i hi j hj hij
    change i/k = j/k at hij
    exact (he i hi).symm.trans ((congrArg (fun z ↦ r+k*z) hij).trans (he j hj))
  rw [← card_image_of_injOn hinj]
  apply card_le_lis
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr ((Nat.div_le_self i k).trans_lt
      (mem_range.mp (hs (mem_filter.mp hi).1)))
  intro a ha b hb hab
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  have hij := Nat.add_le_add_left (Nat.mul_le_mul_left k hab) r
  change r + k*(i/k) ≤ r + k*(j/k) at hij
  rw [he i hi,he j hj] at hij
  have H := hm (mem_filter.mp hi).1 (mem_filter.mp hj).1 hij
  rw [walk_blockStep,walk_blockStep]
  apply le_of_add_le_add_left (a := walk x r)
  rw [← walk_add,← walk_add,he i hi,he j hj]
  exact H

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ}

def blockSample (k : ℕ) (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  blockStep k (sample X ω) i

/-- Each increment is a sum of k fresh consecutive increments. -/
theorem IID.blockSample_iid (h : IID X μ) (k : ℕ) : IID (blockSample k X) μ := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hi (i : ℕ) : IdentDistrib (blockSample k X i) (fun ω ↦ walk (sample X ω) k) μ μ :=
    (h.shift_law (k*i)).comp (measurable_walk k)
  refine ⟨fun i ↦ (measurable_pi_apply i).comp ((measurable_blockStep k).comp h.sample_meas),
    ?_,fun i j ↦ (hi i).trans (hi j).symm⟩
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s sets
  induction s using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s hlt ih =>
    intro hsets
    have hs : ∀ i ∈ s, MeasurableSet (sets i) :=
      fun i hi' ↦ hsets i (mem_insert_of_mem hi')
    let A := ⋂ i ∈ s, (fun x ↦ blockStep k x i) ⁻¹' sets i
    let B := (fun x ↦ walk x k) ⁻¹' sets a
    have hA : MeasurableSet A := MeasurableSet.biInter (countable_toSet s)
      (fun i hi' ↦ (hs i hi').preimage
        ((measurable_pi_apply i).comp (measurable_blockStep k)))
    have hB : MeasurableSet B := (hsets a (mem_insert_self _ _)).preimage (measurable_walk k)
    have hpre : ∀ x y : ℕ → ℝ, (∀ i < k*a, x i = y i) → (x ∈ A ↔ y ∈ A) := by
      intro x y he
      have eq (i : ℕ) (hi' : i ∈ s) : blockStep k x i = blockStep k y i := by
        unfold blockStep walk
        apply sum_congr rfl
        intro j hj
        have hka := Nat.mul_le_mul_left k (show i+1 ≤ a from hlt i hi')
        rw [Nat.mul_succ] at hka
        exact he _ ((Nat.add_lt_add_left (mem_range.mp hj) (k*i)).trans_le hka)
      simp only [A,Set.mem_iInter,Set.mem_preimage]
      exact ⟨fun h₀ i hi' ↦ (eq i hi') ▸ h₀ i hi',
        fun h₀ i hi' ↦ (eq i hi').symm ▸ h₀ i hi'⟩
    have he := h.factor hA hB hpre
    have he' := congrArg ENNReal.ofReal he
    rw [ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal,
      ofReal_measureReal,ofReal_measureReal,← (h.shift_law (k*a)).measure_mem_eq hB] at he'
    have hset : sample X ⁻¹' A = ⋂ i ∈ s, blockSample k X i ⁻¹' sets i := by
      ext ω
      simp only [A, Set.mem_iInter,Set.mem_preimage,blockSample]
    rw [hset] at he'
    rw [set_biInter_insert,Set.inter_comm,prod_insert (fun h₀ ↦ (hlt a h₀).false),
      mul_comm,← ih hs]
    exact he'

/-- Variance scales by k and centering is preserved. -/
theorem CenteredWalk.blockSample_centered (h : CenteredWalk X μ) (hk : 0 < k) :
    CenteredWalk (blockSample k X) μ := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have he : blockSample k X 0 = ∑ i ∈ range k, X i := by
    funext ω
    rw [Finset.sum_apply]
    simp [blockSample,blockStep,shift,walk,sample]
  have hi (i : ℕ) (_ : i ∈ range k) : MemLp (X i) 2 μ := (h.law 0 i).memLp_snd h.square
  have hsq : MemLp (blockSample k X 0) 2 μ := by
    rw [he]
    exact memLp_finsetSum' _ hi
  have hz : (∫ ω, blockSample k X 0 ω ∂μ) = 0 := by
    rw [he]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i hi' ↦ (hi i hi').integrable (by norm_num))]
    exact sum_eq_zero (fun i _ ↦ ((h.law i 0).integral_eq.trans h.centered))
  refine ⟨h.toIID.blockSample_iid k,hsq,hz,?_⟩
  have hv : ProbabilityTheory.variance (blockSample k X 0) μ = k * ProbabilityTheory.variance (X 0) μ := by
    rw [he,IndepFun.variance_sum hi (fun _ _ _ _ hij ↦ h.indep.indepFun hij)]
    calc
      _ = ∑ _i ∈ range k, ProbabilityTheory.variance (X 0) μ := sum_congr rfl
        (fun i _ ↦ (h.law i 0).variance_eq)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have hv₀ : 0 < ProbabilityTheory.variance (X 0) μ := by
    rw [variance_eq_integral (h.meas 0).aemeasurable,h.centered]
    simpa only [sub_zero] using h.variance
  have hv' : 0 < ProbabilityTheory.variance (blockSample k X 0) μ := by rw [hv]; positivity
  rw [variance_eq_integral hsq.aemeasurable,hz] at hv'
  simpa only [sub_zero] using hv'

/-- Both directions use the same n; neither needs a regularity assumption
on the conjectured growth scale. -/
theorem IID.blockSample_mean (h : IID X μ) (hk : 0 < k) (n : ℕ) :
    meanLis (blockSample k X) μ n ≤ k * meanLis X μ n ∧
    meanLis X μ n ≤ k * meanLis (blockSample k X) μ n := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hy := h.blockSample_iid k
  constructor
  · exact (integral_mono (hy.integrable_lis n) (h.integrable_lis (k*n))
      (fun ω ↦ Nat.cast_le.mpr (lis_blockStep_le hk n (sample X ω)))).trans (h.mean_mul k n)
  let F (x : ℕ → ℝ) : ℝ := lis n (blockStep k x)
  have hf : Measurable F := (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    ((measurable_lis n).comp (measurable_blockStep k))
  have hl (r : ℕ) : IdentDistrib (F ∘ shift r ∘ sample X) (F ∘ sample X) μ μ :=
    (h.shift_law r).comp hf
  have hi (r : ℕ) (_ : r ∈ range k) : Integrable (F ∘ shift r ∘ sample X) μ :=
    (hl r).symm.integrable_snd (hy.integrable_lis n)
  refine (integral_mono (h.integrable_lis n) (integrable_finsetSum _ hi) ?_).trans_eq ?_
  · intro ω
    change (lis n (sample X ω) : ℝ) ≤
      ∑ r ∈ range k, (lis n (blockStep k (shift r (sample X ω))) : ℝ)
    exact_mod_cast lis_le_residue_sum hk n (sample X ω)
  · rw [integral_finsetSum _ hi]
    calc
      _ = ∑ _r ∈ range k, meanLis (blockSample k X) μ n :=
        sum_congr rfl (fun r _ ↦ (hl r).integral_eq)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

#print axioms IID.blockSample_iid
#print axioms CenteredWalk.blockSample_centered
#print axioms IID.blockSample_mean
end
end KiwiLean.P5a
