import KiwiLean.P5a.DualReward

/-! The one-dimensional law induced by the two-sided proposals, and
its multiplicative cylinder tests. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

def payOne (z : Proposal × ℝ) := jump z.1.1 z.1.2 z.2
def singleLaw (π : Measure Proposal) := (π.prod unitLaw).map payOne

theorem payOne_meas : Measurable payOne :=
  jump_measurable (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
    measurable_snd

variable {π : Measure Proposal} [IsProbabilityMeasure π]

instance : IsProbabilityMeasure (singleLaw π) := by unfold singleLaw; infer_instance

theorem fresh_price (hp : ∀ᵐ p ∂π, live p) {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ p, quote (S.indicator (fun _ ↦ 1)) p p ∂π) = (singleLaw π).real S := by
  let f := S.indicator (fun _ ↦ (1:ℝ))
  have hm : Measurable f := measurable_const.indicator hS
  have hh : Integrable f (singleLaw π) := (integrable_const _).indicator hS
  have hi : Integrable (fun z ↦ f (payOne z)) (π.prod unitLaw) :=
    hh.comp_measurable payOne_meas
  rw [← integral_indicator_one hS]
  change _ = ∫ y, f y ∂(π.prod unitLaw).map payOne
  rw [integral_map payOne_meas.aemeasurable hm.aestronglyMeasurable,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hp] with p hw
  let A : Gap := ⟨p.1,p.2,hw.1,hw.2⟩
  have h := A.step_average A hm
  simp only [Gap.step,min_self] at h
  change quote f p p = ∫ t, f (jump A.l A.u t) ∂unitLaw
  rw [h]
  simp [quote,Gap.average,Gap.meet,A]

def testSet (s : Finset ℕ) (T : ℕ → Set ℝ) (i : ℕ) : Set ℝ :=
  if i ∈ s then T i else Set.univ

theorem testSet_meas {T : ℕ → Set ℝ} (ht : ∀ i, MeasurableSet (T i)) (s : Finset ℕ)
    (i : ℕ) : MeasurableSet (testSet s T i) := by
  unfold testSet; split
  · exact ht i
  · exact MeasurableSet.univ

def cylinder (hp : ∀ᵐ p ∂π, live p) {T : ℕ → Set ℝ} (ht : ∀ i, MeasurableSet (T i))
    {s : Finset ℕ} {K : ℕ} (hK : s ⊆ range K) : Coupon π where
  f j := (testSet s T j).indicator (fun _ ↦ 1)
  meas j := measurable_const.indicator (testSet_meas ht s j)
  bounds j z := by by_cases h : z ∈ testSet s T j <;> simp [h]
  tail j := ∏ k ∈ Ico j K, (singleLaw π).real (testSet s T k)
  tailBounds j := ⟨prod_nonneg fun _ _ ↦ measureReal_nonneg,
    prod_le_one₀ (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)⟩
  recursion j := by
    rw [fresh_price hp (testSet_meas ht s j)]
    by_cases hj : j < K
    · exact prod_eq_prod_Ico_succ_bot hj _
    have hs : j ∉ s := fun h ↦ hj (mem_range.mp (hK h))
    simp [Ico_eq_empty_of_le (not_lt.mp hj),Ico_eq_empty_of_le (show K ≤ j+1 by omega),
      testSet,hs]

#print axioms fresh_price
#print axioms cylinder
end
end KiwiLean.P5a.Crossing.Dual
