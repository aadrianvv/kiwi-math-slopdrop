import KiwiLean.R404.TriangularClosedCrossingBlocks
import KiwiLean.R404.ReservoirTrials

/-! R404: the actual lower representatives have uniformly bounded
total probability from finite Bernoulli BK and a closed blocker
probability. The combinatorial count and geometric-series passage
are verified for the literal crossing events. -/

noncomputable section

open Set MeasureTheory Filter Finset
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

open RectangleCrossing

def disjointHorizontalCrossings (s k : ℕ) : Set Config :=
  {ω | ∃ f : Fin k → RectangleCrossing s,
    (∀ i, (f i).allOpen ω) ∧ Pairwise (fun i j => Disjoint (f i).vertices (f j).vertices)}

theorem measurableSet_disjointHorizontalCrossings (s k : ℕ) :
    MeasurableSet (disjointHorizontalCrossings s k) := by
  let I := {f : Fin k → RectangleCrossing s // Pairwise (fun i j => Disjoint (f i).vertices (f j).vertices)}
  have he : disjointHorizontalCrossings s k = ⋃ f : I, ⋂ i, {ω | (f.val i).allOpen ω} := by
    ext ω
    simp only [disjointHorizontalCrossings,mem_ofPred_eq,mem_iUnion,mem_iInter]
    exact ⟨fun ⟨f,ho,hD⟩ => ⟨⟨f,hD⟩,ho⟩,fun ⟨f,ho⟩ => ⟨f.val,ho,f.property⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun f => MeasurableSet.iInter fun i => (f.val i).measurableSet_allOpen

/-- The standard BK input at the one precise increasing rectangle
event: disjoint witnesses of k open crossings are no more probable
than the kth power of one crossing. No representative probability,
finite-size estimate or planar conclusion is a field. -/
def HorizontalCrossingBK (s : ℕ) (p : Set.Icc (0 : ℝ) 1) : Prop :=
  ∀ k, 0 < k → (siteLaw p).real (disjointHorizontalCrossings s k) ≤
    ((siteLaw p).real (openHorizontalCrossing s))^k

def representativeFinset (s : ℕ) (ω : Config) : Finset (CrossingTrace s) :=
  Finset.univ.filter fun T => ω ∈ (canonicalCrossing T).representativeEvent

def representativeCount (s : ℕ) (ω : Config) : ℕ :=
  (representativeFinset s ω).card

theorem representativeCount_le (s : ℕ) (ω : Config) :
    representativeCount s ω ≤ Fintype.card (CrossingTrace s) :=
  Finset.card_le_univ _

theorem representative_large_subset_disjointCrossings {s k : ℕ} (hs : 0 < s)
    (hSides : CrosscutTwoSides s) :
    {ω | k ≤ representativeCount s ω} ⊆ disjointHorizontalCrossings s k := by
  intro ω h
  let F := representativeFinset s ω
  have hK : k ≤ Fintype.card (↑F : Type) := by simpa [F,representativeCount] using h
  let e : Fin k ↪ (↑F : Type) :=
    (Fin.castLEEmb hK).trans ((Fintype.equivFin (↑F : Type)).symm.toEmbedding)
  let f (i : Fin k) := canonicalCrossing (e i).val
  have hR (i : Fin k) : ω ∈ (f i).representativeEvent :=
    (Finset.mem_filter.mp (e i).property).2
  have hne {i j : Fin k} (hn : i ≠ j) : (e i).val ≠ (e j).val :=
    fun h => hn (e.injective (Subtype.ext h))
  exact ⟨f,fun i => (hR i).1,fun i j hij =>
    canonicalCrossing_disjoint_of_representatives hs hSides (hne hij) (hR i) (hR j)⟩

theorem trialCount_representative_eq (s : ℕ) (ω : Config) :
    trialCount (fun T : CrossingTrace s => (canonicalCrossing T).representativeEvent) ω =
      (representativeCount s ω : ℝ) := by
  unfold trialCount representativeCount representativeFinset
  calc
    _ = ∑ T ∈ (Finset.univ : Finset (CrossingTrace s)).filter
        (fun T => ω ∈ (canonicalCrossing T).representativeEvent), (1 : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : ω ∈ (canonicalCrossing i).representativeEvent <;> simp [h]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_one]

theorem measurableSet_representativeCount_gt (s n : ℕ) :
    MeasurableSet {ω | n < representativeCount s ω} := by
  have he : {ω | n < representativeCount s ω} =
      {ω | (n : ℝ) < trialCount (fun T : CrossingTrace s => (canonicalCrossing T).representativeEvent) ω} := by
    ext ω
    simp only [mem_ofPred_eq,trialCount_representative_eq,Nat.cast_lt]
  rw [he]
  exact measurableSet_lt measurable_const (measurable_trialCount
    fun T => (canonicalCrossing T).measurableSet_representativeEvent)

theorem tail_indicator_sum_representative (s : ℕ) (ω : Config) :
    (∑ n ∈ Finset.range (Fintype.card (CrossingTrace s)),
      ({w | n < representativeCount s w} : Set Config).indicator (fun _ => (1 : ℝ)) ω) =
      (representativeCount s ω : ℝ) := by
  have he : (Finset.range (Fintype.card (CrossingTrace s))).filter (fun n => n < representativeCount s ω) =
      Finset.range (representativeCount s ω) := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun h => ⟨h.trans_le (representativeCount_le s ω),h⟩⟩
  have hI (n : ℕ) :
      ({w | n < representativeCount s w} : Set Config).indicator (fun _ => (1 : ℝ)) ω =
        if n < representativeCount s ω then 1 else 0 := by
    by_cases h : n < representativeCount s ω <;> simp [h]
  simp_rw [hI,← Finset.sum_filter,he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]

theorem total_representative_mass_eq_tails (s : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    (∑ T : CrossingTrace s, (siteLaw p).real (canonicalCrossing T).representativeEvent) =
      ∑ n ∈ Finset.range (Fintype.card (CrossingTrace s)), (siteLaw p).real {ω | n < representativeCount s ω} := by
  let E (T : CrossingTrace s) := (canonicalCrossing T).representativeEvent
  let A (n : ℕ) : Set Config := {ω | n < representativeCount s ω}
  have hE (T) : MeasurableSet (E T) := (canonicalCrossing T).measurableSet_representativeEvent
  have hA (n) : MeasurableSet (A n) := measurableSet_representativeCount_gt s n
  calc
    _ = ∫ ω, ∑ T, (E T).indicator (fun _ => (1 : ℝ)) ω ∂siteLaw p := by
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun T _ => (integral_indicator_one (hE T)).symm
      · exact fun T _ => (integrable_const 1).indicator (hE T)
    _ = ∫ ω, ∑ n ∈ Finset.range (Fintype.card (CrossingTrace s)),
        (A n).indicator (fun _ => (1 : ℝ)) ω ∂siteLaw p := by
      congr 1
      funext ω
      exact (trialCount_representative_eq s ω).trans (tail_indicator_sum_representative s ω).symm
    _ = _ := by
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun n _ => integral_indicator_one (hA n)
      · exact fun n _ => (integrable_const 1).indicator (hA n)

/-- Uniform expected number of distinct lower representatives: this
is exactly the representative summation constant needed in FISHER
(4). The external probability facts are ordinary finite BK and a
positive closed vertical-rectangle crossing probability. -/
theorem total_representative_mass_le_inv_closed {s : ℕ} (hs : 0 < s) (hSides : CrosscutTwoSides s)
    (p : Set.Icc (0 : ℝ) 1) (hBK : HorizontalCrossingBK s p)
    {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hRSW : c ≤ (siteLaw p).real (closedVerticalCrossing s)) :
    (∑ T : CrossingTrace s, (siteLaw p).real (canonicalCrossing T).representativeEvent) ≤ c⁻¹ := by
  let q := 1-c
  have hq₀ : 0 ≤ q := sub_nonneg.mpr hc₁
  have hq₁ : q < 1 := by dsimp [q]; linarith
  have hopen : (siteLaw p).real (openHorizontalCrossing s) ≤ q :=
    (measureReal_openHorizontalCrossing_le_one_sub_closed hSides p).trans (sub_le_sub_left hRSW _)
  have htail (n : ℕ) : (siteLaw p).real {ω | n < representativeCount s ω} ≤ q^(n+1) := by
    refine (measureReal_mono (representative_large_subset_disjointCrossings (k := n+1) hs hSides)).trans ?_
    exact (hBK (n+1) (by omega)).trans (pow_le_pow_left₀ measureReal_nonneg hopen _)
  rw [total_representative_mass_eq_tails]
  calc
    _ ≤ ∑ n ∈ Finset.range (Fintype.card (CrossingTrace s)), q^n := by
      apply Finset.sum_le_sum
      intro n _
      exact (htail n).trans (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq₀ _) hq₁.le)
    _ ≤ ∑' n : ℕ, q^n := (summable_geometric_of_lt_one hq₀ hq₁).sum_le_tsum _
      (fun i _ => pow_nonneg hq₀ i)
    _ = c⁻¹ := by rw [tsum_geometric_of_lt_one hq₀ hq₁]; dsimp [q]; ring_nf

#print axioms representative_large_subset_disjointCrossings
#print axioms total_representative_mass_eq_tails
#print axioms total_representative_mass_le_inv_closed

end KiwiLean.R404.Triangular
