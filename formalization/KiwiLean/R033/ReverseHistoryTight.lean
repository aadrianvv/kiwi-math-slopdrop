import KiwiLean.R033.ReverseRows
import KiwiLean.R033.ReversePathDecay
import KiwiLean.R033.MarkTight

/-! Simultaneous tightness at all dyadic cuts, including the finite
initial measures preceding expansion of each monitored window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology

def reverseClock (s : ℝ) (j : ℕ) := s - j * log 2

def reverseAt (j : ℕ) (z : ReverseHistory) : C(ℝ,ℝ) := z j

theorem reverseAt_continuous (j : ℕ) : Continuous (reverseAt j) := continuous_apply j

def ExpandingReverseWindows (F : FBM.{0} (1/2)) (P : ℕ → ProbabilityMeasure ReverseHistory)
    (s : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (j : ℕ) (w : ℝ), 0 ≤ w → ∀ᶠ n in atTop,
    Nonempty (ReverseObservation F ((P n).map (reverseAt j)) (reverseClock s j) f (fun y t => y t) w)

theorem ExpandingReverseWindows.comp {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {s : ℝ} {f : ℝ → ℝ} (obs : ExpandingReverseWindows F P s f) {k : ℕ → ℕ}
    (mono : StrictMono k) : ExpandingReverseWindows F (P ∘ k) s f :=
  fun i w h => mono.tendsto_atTop.eventually (obs i w h)

theorem reverse_history_compact_of_marginals {P : ℕ → ProbabilityMeasure ReverseHistory}
    (cap : ∀ j (δ : ℝ≥0), 0 < δ → ∃ K : Set C(ℝ,ℝ), IsCompact K ∧
      ∀ᶠ n in atTop, ((P n).map (reverseAt j) : Measure C(ℝ,ℝ)) Kᶜ ≤ δ) :
    IsCompact (closure (Set.range P)) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply tight_of_block_compacts
  intro j δ dp
  obtain ⟨K,kc,small⟩ := cap j δ dp
  let μ := fun n => ((P n).map (reverseAt j) : Measure C(ℝ,ℝ))
  obtain ⟨N,late⟩ := eventually_atTop.mp small
  have early (k : Fin N) : ∃ L : Set C(ℝ,ℝ), IsCompact L ∧ μ k Lᶜ ≤ δ := by
    obtain ⟨L,lc,init⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := μ k)) (δ:ℝ≥0∞) (ENNReal.coe_pos.mpr dp)
    exact ⟨L,lc,init _ (mem_singleton _)⟩
  choose L lc init using early
  let A := K ∪ ⋃ k, L k
  have ac : IsCompact A := kc.union (isCompact_iUnion lc)
  refine ⟨A,ac,?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  change (P n : Measure ReverseHistory) (reverseAt j ⁻¹' Aᶜ) ≤ δ
  rw [← ProbabilityMeasure.map_apply' (P n) (reverseAt_continuous j).measurable.aemeasurable
    ac.isClosed.measurableSet.compl]
  by_cases h : N ≤ n
  · exact (measure_mono (compl_subset_compl_of_subset (show K ⊆ A from subset_union_left))).trans
      (late n h)
  let k : Fin N := ⟨n,lt_of_not_ge h⟩
  have sub : L k ⊆ A := (subset_iUnion L k).trans subset_union_right
  exact (measure_mono (compl_subset_compl_of_subset sub)).trans (init k)

theorem reverse_history_compact {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {s : ℝ} {f : ℝ → ℝ} (obs : ExpandingReverseWindows F P s f) :
    IsCompact (closure (Set.range P)) := by
  apply reverse_history_compact_of_marginals
  intro j δ dp
  obtain ⟨K,kc,small⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (reverse_path_tight F (reverseClock s j)) (δ:ℝ≥0∞) (ENNReal.coe_pos.mpr dp)
  refine ⟨K,kc,?_⟩
  filter_upwards [obs j 0 le_rfl] with n hn
  exact small _ ⟨(P n).map (reverseAt j),⟨f,0,hn⟩,rfl⟩

theorem reverse_history_cluster {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {s : ℝ} {f : ℝ → ℝ} (obs : ExpandingReverseWindows F P s f) :
    ∃ (μ : ProbabilityMeasure ReverseHistory) (k : ℕ → ℕ),
      StrictMono k ∧ Tendsto (P ∘ k) atTop (𝓝 μ) := by
  obtain ⟨μ,_,k,mono,lim⟩ := (reverse_history_compact obs).isSeqCompact
    (fun n => subset_closure (Set.mem_range_self (f := P) n))
  exact ⟨μ,k,mono,lim⟩

#print axioms reverse_history_cluster
end KiwiLean.R033
