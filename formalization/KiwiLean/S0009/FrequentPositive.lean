import KiwiLean.S0009.WeightedEvents
import KiwiLean.S0009.PairSquare

/-! A weighted limsup criterion for trials with a summable two-time
error, measured by a decreasing potential. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology
open scoped ENNReal

lemma large_sum {p : ℕ → ℝ} (pos : ∀ i, 0 ≤ p i) (div : ¬ Summable p) (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧ 1 ≤ ∑ i ∈ Finset.Ico M N, p i := by
  by_contra! h
  apply div
  apply summable_of_sum_range_le pos (c := (∑ i ∈ Finset.range M, p i)+1)
  intro n
  rcases le_total M n with e|e
  · rw [← Finset.sum_range_add_sum_Ico p e]
    linarith [h n e]
  have Q : 0 ≤ ∑ i ∈ Finset.Ico n M, p i := Finset.sum_nonneg fun i _ => pos i
  rw [← Finset.sum_range_add_sum_Ico p e]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

lemma interval_hits {A : ℕ → Set Ω} (me : ∀ i, MeasurableSet (A i))
    {w : ℕ → ℝ} (wp : ∀ i, 0 ≤ w i) {K : ℝ} (kp : 0 < K)
    {G : ℕ → ℕ → ℝ} (low : ∀ i j, 0 ≤ G i j) (high : ∀ i j, G i j ≤ K)
    (anti : ∀ i j, G i (j+1) ≤ G i j)
    (pair : ∀ i j, i ≤ j → w i*w j*μ.real (A i ∩ A j) ≤
      w i*μ.real (A i) * (K * (w j*μ.real (A j)) + (G i j - G i (j+1))))
    (div : ¬ Summable (fun i => w i*μ.real (A i))) (M : ℕ) :
    1/(4*K) ≤ μ.real (⋃ i ≥ M, A i) := by
  let p i := w i * μ.real (A i)
  have pp i : 0 ≤ p i := mul_nonneg (wp _) measureReal_nonneg
  obtain ⟨N,le,L⟩ := large_sum pp div M
  let H := ∑ i ∈ Finset.Ico M N, p i
  have hp : 0 < H := zero_lt_one.trans_le L
  let F i j := w i*w j*μ.real (A i ∩ A j)
  have sym i j : F i j = F j i := by unfold F;rw [inter_comm,mul_comm (w i)]
  have Q := pair_square sym kp pp low high anti pair le
  have U : MeasurableSet (⋃ i ≥ M, A i) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => me i
  have B := weighted_events (μ := μ) (Finset.Ico M N) me U
    (fun i hi => subset_iUnion₂_of_subset i (Finset.mem_Ico.mp hi).1 Subset.rfl) w (4*K*H)
  have T := B.trans (add_le_add Q le_rfl)
  let r := μ.real (⋃ i ≥ M, A i)
  change 2*(4*K*H)*H ≤ 2*K*H*(H+1)+(4*K*H)^2 * r at T
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (show 0 < 4*K*H^2 by positivity)).mp
  change 1 * _ ≤ r * (4*K) * _
  have J : 0 ≤ 2*K*H*(H-1) := mul_nonneg (by positivity) (sub_nonneg.mpr L)
  linarith

theorem frequent_positive {A : ℕ → Set Ω} (me : ∀ i, MeasurableSet (A i))
    {δ : ℝ} (p : 0 < δ) (hit : ∀ M : ℕ, δ ≤ μ.real (⋃ i ≥ M, A i)) :
    0 < μ {ω | ∃ᶠ i in atTop, ω ∈ A i} := by
  let T (M : ℕ) := ⋃ i ≥ M, A i
  have E : {ω | ∃ᶠ i in atTop, ω ∈ A i} = ⋂ M, T M := by
    ext x
    simp [T,frequently_atTop]
  have H (M : ℕ) : MeasurableSet (T M) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => me i
  have B : Antitone T := by
    intro i j le x hx
    obtain ⟨k,l,m⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨k,le.trans l,m⟩
  rw [E,B.measure_iInter (fun i => (H i).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
  apply (ENNReal.ofReal_pos.mpr p).trans_le
  apply le_iInf
  intro i
  exact (ENNReal.ofReal_le_of_le_toReal (hit i))

end KiwiLean.S0009
