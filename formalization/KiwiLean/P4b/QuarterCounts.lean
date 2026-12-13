import KiwiLean.P4b.QuarterCover
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Averaging the two pathwise counts. Only the integer success tests
need measurability: use upper measurable envelopes for outer events. -/
namespace KiwiLean.P4b.Quarter
open Real Set MeasureTheory
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B I : Ω → ℝ → ℝ} {M p e : ℝ} {N : ℕ}

open scoped Classical in
private theorem count_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ℕ) (E : ℕ → Set Ω) (h : ∀ i ∈ s, MeasurableSet (E i)) :
    Integrable (fun ω ↦ ((s.filter (fun i ↦ ω ∈ E i)).card:ℝ)) μ ∧
    (∫ ω, ((s.filter (fun i ↦ ω ∈ E i)).card:ℝ) ∂μ) = ∑ i ∈ s, μ.real (E i) := by
  let f (i : ℕ) := (E i).indicator (1 : Ω → ℝ)
  have he : (fun ω ↦ ((s.filter (fun i ↦ ω ∈ E i)).card:ℝ)) =
      (fun ω ↦ ∑ i ∈ s, f i ω) := by
    funext ω
    simp [f,Set.indicator]
  rw [he]
  have hi : ∀ i ∈ s, Integrable (f i) μ := fun i hu ↦
    (integrable_const (1:ℝ)).indicator (h i hu)
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i hu ↦ integral_indicator_one (h i hu)

theorem measurable_success (hB : ∀ t, Measurable (fun ω ↦ B ω t))
    (hI : ∀ t, 0 ≤ t → Measurable (fun ω ↦ I ω t))
    {i : ℕ} (hi : i ∈ sites N) :
    MeasurableSet {ω | success (B ω) (I ω) N i} := by
  obtain ⟨hl,_⟩ := mem_sites hi
  simp only [success,integerTest,Set.ofPred_and,Set.ofPred_forall]
  refine MeasurableSet.inter ?_ ?_ <;> refine MeasurableSet.iInter (fun j ↦ ?_) <;>
    refine MeasurableSet.iInter (fun _ ↦ ?_) <;> refine MeasurableSet.iInter (fun hj ↦ ?_)
  · have hh : (j:ℝ) ≤ 2*N := by exact_mod_cast hj
    exact measurableSet_le
      (((hI _ (show (0:ℝ) ≤ i-j by linarith)).sub (hI _ (by positivity))).add
        (measurable_const.mul (hB _))) measurable_const
  exact measurableSet_le
    (((hI _ (show (0:ℝ) ≤ i+j by positivity)).sub (hI _ (by positivity))).sub
      (measurable_const.mul (hB _))) measurable_const

theorem integer_expect (hB : ∀ t, Measurable (fun ω ↦ B ω t))
    (hI : ∀ t, 0 ≤ t → Measurable (fun ω ↦ I ω t)) (hM : 0 ≤ M)
    (hs : ∀ i ∈ sites N, p ≤ μ.real {ω | success (B ω) (I ω) N i})
    (ht : ∀ i ∈ sites N, μ.real {ω | M < |B ω i|} ≤ e) :
    (2*(N:ℝ)+1)*(p-e) ≤ M+1 := by
  classical
  let S (i : ℕ) := {ω | success (B ω) (I ω) N i}
  let T (i : ℕ) := {ω | M < |B ω i|}
  let E (i : ℕ) := S i \ T i
  have hm : ∀ i ∈ sites N, MeasurableSet (E i) := fun i hi ↦
    (measurable_success hB hI hi).diff (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hB i)))
  obtain ⟨hi,hj⟩ := count_integral μ (sites N) E hm
  have hh (ω : Ω) : (((sites N).filter (fun i ↦ ω ∈ E i)).card:ℝ) ≤ M+1 := by
    refine integer_bound (B := B ω) (I := I ω) hM _ (Finset.filter_subset _ (sites N)) ?_
    intro i hi
    have hu := (Finset.mem_filter.mp hi).2
    exact ⟨hu.1,le_of_not_gt hu.2⟩
  calc
    _ = ∑ _i ∈ sites N, (p-e) := by simp [mul_sub]
    _ ≤ ∑ i ∈ sites N, μ.real (E i) := Finset.sum_le_sum fun i hu ↦
      (sub_le_sub (hs _ hu) (ht _ hu)).trans (le_measureReal_sdiff)
    _ ≤ M+1 := by
      rw [← hj]
      have hlim := integral_mono hi (integrable_const (M+1)) (by
        intro ω
        dsimp only
        convert! hh ω using 1
        congr 4)
      simpa using hlim

theorem continuous_expect (hI : ∀ ω, Continuous (I ω)) (hN : 2 ≤ N) (hM : 0 ≤ M)
    (hh : ℝ) (hc : hh ≤ μ.real {ω | central (B ω) (I ω) N})
    (hs : ∀ i ∈ sites N, μ.real {ω | outer (B ω) (I ω) N M i} ≤ p)
    (ht : ∀ i ∈ sites N, μ.real {ω | ¬localOK (B ω) (I ω) (i-1) M} ≤ e) :
    √N*(hh-(2*(N:ℝ)+1)*e) ≤ M*((2*(N:ℝ)+1)*p) := by
  classical
  let H := {ω | central (B ω) (I ω) N}
  let T (i : ℕ) := {ω | ¬localOK (B ω) (I ω) (i-1) M}
  let F (i : ℕ) := {ω | outer (B ω) (I ω) N M i}
  let E (i : ℕ) := toMeasurable μ (F i)
  let cnt (ω : Ω) := (((sites N).filter (fun i ↦ ω ∈ E i)).card:ℝ)
  obtain ⟨hi,hj⟩ := count_integral μ (sites N) E (fun _ _ ↦ measurableSet_toMeasurable _ _)
  have he : H \ (⋃ i ∈ sites N, T i) ⊆ {ω | √N ≤ M*cnt ω} := by
    intro ω hw
    refine continuous_bound hN hM (hI ω).continuousOn hw.1 ?_ _ ?_
    · intro i hu
      by_contra ht'
      exact hw.2 (Set.mem_iUnion₂.mpr ⟨i,hu,ht'⟩)
    exact fun i hu hx ↦ Finset.mem_filter.mpr ⟨hu,subset_toMeasurable μ (F i) hx⟩
  have hu : μ.real (⋃ i ∈ sites N, T i) ≤ (2*(N:ℝ)+1)*e := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    simpa using (Finset.sum_le_sum ht)
  have hx : ∑ i ∈ sites N, μ.real (E i) ≤ (2*(N:ℝ)+1)*p := by
    simpa [E,F,Measure.real] using (Finset.sum_le_sum hs)
  refine (mul_le_mul_of_nonneg_left
    (((sub_le_sub hc hu).trans (le_measureReal_sdiff (measure_ne_top _ _))).trans (measureReal_mono he))
    (sqrt_nonneg _)).trans ?_
  have hi' : Integrable cnt μ := hi
  refine (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun ω ↦ mul_nonneg hM (show 0 ≤ cnt ω by unfold cnt; positivity)))
    (hi'.const_mul M) _).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hj.trans_le hx) hM

#print axioms integer_expect
#print axioms continuous_expect
end
end KiwiLean.P4b.Quarter
