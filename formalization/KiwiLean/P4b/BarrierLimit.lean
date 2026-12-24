import KiwiLean.P4b.BlockGrid
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.DenseEmbedding

/-! Continuity extends Gaussian block association to arbitrary time subsets.
Only countably many path tests enter the probability limits. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {μ : Measure Ω}

def below (X : ℝ → Ω → ℝ) (s : Set ℝ) (b : ℝ → ℝ) : Set Ω :=
  {ω | ∀ t ∈ s, X t ω ≤ b t}

private def entry {s : Set ℝ} (z : ℕ → ↥s) (n : ℕ) (i : Fin n) : ℝ := z i

private def checkAt (X : ℝ → Ω → ℝ) {s : Set ℝ} (z : ℕ → ↥s) (b : ℝ → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ i, X (entry z n i) ω ≤ b (entry z n i)}

private lemma check_measurable (hm : ∀ t, Measurable (X t)) {s : Set ℝ}
    (z : ℕ → ↥s) (b : ℝ → ℝ) (n : ℕ) : MeasurableSet (checkAt X z b n) := by
  simp only [checkAt,ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (hm _) measurable_const

omit [MeasurableSpace Ω] in
private lemma check_antitone (X : ℝ → Ω → ℝ) {s : Set ℝ} (z : ℕ → ↥s) (b : ℝ → ℝ) :
    Antitone (checkAt X z b) :=
  fun _ _ h _ hw i ↦ hw (Fin.castLE h i)

omit [MeasurableSpace Ω] in
private lemma check_contains (X : ℝ → Ω → ℝ) {s : Set ℝ} (z : ℕ → ↥s) (b : ℝ → ℝ)
    (n : ℕ) : below X s b ⊆ checkAt X z b n :=
  fun _ hw i ↦ hw _ (z i).property

omit [MeasurableSpace Ω] in
private lemma check_all {s : Set ℝ} {z : ℕ → ↥s} {b : ℝ → ℝ} (hz : DenseRange z)
    (hb : Continuous b) {ω : Ω} (hx : Continuous (fun t ↦ X t ω)) :
    (∀ n, ω ∈ checkAt X z b n) ↔ ω ∈ below X s b := by
  constructor
  · intro h t ht
    refine hz.induction_on (p := fun v ↦ X v ω ≤ b v) ⟨t,ht⟩
      (isClosed_le (hx.comp continuous_subtype_val) (hb.comp continuous_subtype_val)) ?_
    exact fun j ↦ h (j+1) ⟨j,Nat.lt_succ_self j⟩
  · exact fun h n ↦ check_contains X z b n h

theorem continuous_blocks (h : IsGaussianProcess X μ) (hc : ∀ t, ∫ ω, X t ω ∂μ = 0)
    (hn : ∀ t u, 0 ≤ cov[X t,X u;μ]) (hm : ∀ t, Measurable (X t))
    (hx : ∀ᵐ ω ∂μ, Continuous (fun t ↦ X t ω)) {s t : Set ℝ} (hs : s.Nonempty)
    (ht : t.Nonempty) {b c : ℝ → ℝ} (hb : Continuous b) (hd : Continuous c) :
    μ.real (below X s b) * μ.real (below X t c) ≤
      μ.real (below X s b ∩ below X t c) := by
  let := h.isProbabilityMeasure
  let := hs.to_subtype
  let := ht.to_subtype
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq (↥s)
  obtain ⟨w,hw⟩ := TopologicalSpace.exists_dense_seq (↥t)
  let A := fun n ↦ checkAt X z b n ∩ checkAt X w c n
  have ha (n : ℕ) : MeasurableSet (A n) :=
    (check_measurable hm z b n).inter (check_measurable hm w c n)
  have han : Antitone A := fun _ _ hij ↦ inter_subset_inter
    (check_antitone X z b hij) (check_antitone X w c hij)
  have he : μ (⋂ n, A n) = μ (below X s b ∩ below X t c) := by
    apply measure_congr
    filter_upwards [hx] with ω hω
    simp only [mem_iInter,A,mem_inter_iff,forall_and,check_all hz hb hω,check_all hw hd hω]
  have hl := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (ha n).nullMeasurableSet)
    han ⟨0,measure_ne_top _ _⟩
  rw [he] at hl
  refine ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hl)
    (Eventually.of_forall fun n ↦ ?_)
  exact (mul_le_mul (measureReal_mono (check_contains X z b n))
    (measureReal_mono (check_contains X w c n)) measureReal_nonneg measureReal_nonneg).trans
    (finite_blocks h hc hn (entry z n) (entry w n) (b ∘ entry z n) (c ∘ entry w n))

#print axioms continuous_blocks
end KiwiLean.P4b.Gauss
