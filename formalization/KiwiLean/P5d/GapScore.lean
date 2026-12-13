import KiwiLean.P5d.GridWord
import KiwiLean.P5d.MeshGap

/-! The integer-sample gap optimum has a uniformly positive chance
of attaining half its mean, with no density comparison needed here. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {N d m L : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

def gapScore (g : ℝ) (N : ℕ) (x : ℕ → VectorD d) :=
  chainLength (GapStep g) N (walk x)

def gapMean (B : ProbabilityMeasure (WalkPath d)) (m : ℕ) (g : ℝ) :=
  wordMean (gapScore g) (gridWord (Nat.succ_pos m)) (B : Measure (WalkPath d)) (m+1)

theorem gap_wordScore (g : ℝ) (d : ℕ) : WordScore (gapScore (d := d) g) := by
  apply walk_score (GapStep g)
  · intro z x y h r
    have hh : z r + x r + g < z r + y r := h r
    linarith only [hh]
  · intro i j
    simp only [GapStep,Set.ofPred_forall]
    exact MeasurableSet.iInter (fun r ↦ measurableSet_lt
      (((measurable_pi_apply r).comp (vector_walk_measurable i)).add measurable_const)
      ((measurable_pi_apply r).comp (vector_walk_measurable j)))

theorem gap_pos (g : ℝ) (hN : 0 < N) (x : ℕ → VectorD d) : 0 < gapScore g N x := by
  have hs : ({0} : Finset ℕ) ⊆ range N := singleton_subset_iff.mpr (mem_range.mpr hN)
  have hc : Chain (GapStep g) (walk x) {0} := by simp [Chain]
  exact (show 0 < ({0} : Finset ℕ).card by simp).trans_le (le_optimum hs hc)

theorem chain_map_match {R : VectorD d → VectorD d → Prop} {x y : ℕ → VectorD d}
    (h : ∀ i < N, ∀ j < N, R (x i) (x j) → R (y i) (y j)) :
    chainLength R N x ≤ chainLength R N y := by
  obtain ⟨s,hs,hc,he⟩ := chain_attained R N x
  rw [← he]
  apply le_optimum (P := Chain R y) hs
  intro i hi j hj hij
  exact h i (mem_range.mp (hs hi)) j (mem_range.mp (hs hj)) (hc i hi j hj hij)

theorem grid_gap_score (m : ℕ) (f : WalkPath d) (g : ℝ) :
    gapScore g (m+1) (gridWord (Nat.succ_pos m) f) =
      chainLength (GapStep g) (m+1) (extendWord (meshSample m f)) := by
  have he (i : ℕ) (hi : i < m+1) :
      walk (gridWord (Nat.succ_pos m) f) i = extendWord (meshSample m f) i - f 0 := by
    rw [grid_walk _ _ hi.le,starts_eq_mesh _ _ hi]
  unfold gapScore
  apply le_antisymm
  · apply chain_map_match
    intro i hi j hj h r
    rw [he i hi,he j hj] at h
    have hh := h r
    simp only [Pi.sub_apply] at hh
    linarith only [hh]
  · apply chain_map_match
    intro i hi j hj h
    rw [he i hi,he j hj]
    intro r
    simp only [Pi.sub_apply]
    linarith only [h r]

theorem BrownianMesh.gap_mean_pos (hB : BrownianMesh X μ B) (m : ℕ) (g : ℝ) :
    1 ≤ gapMean B m g :=
  (gap_wordScore g d).mean_pos (hB.grid_iid (Nat.succ_pos m)).measurable
    (gap_pos g (Nat.succ_pos m))

theorem BrownianMesh.gap_success (hB : BrownianMesh X μ B) {g : ℝ}
    (h : (L:ℝ) ≤ gapMean B m g / 2) :
    1/4 ≤ (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real (meshGap m L g) := by
  rw [meshLaw_real _ _ (meshGap_open _ _ _).measurableSet]
  have hr := ((gap_wordScore g d).restart (hB.grid_iid (Nat.succ_pos m))).half_mean
    (hB.gap_mean_pos m g)
  refine hr.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro f hf
  change L ≤ chainLength (GapStep g) (m+1) (extendWord (meshSample m f))
  rw [← grid_gap_score]
  exact Nat.cast_le.mp (h.trans hf)

#print axioms gap_wordScore
#print axioms BrownianMesh.gap_success
end
end KiwiLean.P5d
