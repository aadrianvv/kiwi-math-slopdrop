import KiwiLean.R404.TriangularArmGluing
import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R404.Dec23ArmPriceReads

/-! Native, translation-invariant pivotal window. Identical definitions and shift proof shared with the historical square-clock interface. -/
namespace KiwiLean.R404.Triangular.Clock
open KiwiLean.R398.Arm Pivotal MeasureTheory Set Function
open scoped Classical
noncomputable section

def boxMass (p : Icc (0:ℝ) 1) (k : ℕ) : ℝ :=
  (siteLaw p).real {ω | FourBox ω 0 k}

theorem four_at_origin {ω : Config} {x : Site} {k : ℕ} (h : FourBox ω x k) :
    FourBox (shiftConfig x ω) 0 k := by
  obtain ⟨W⟩ := h
  have move (t : Site) : latticeDist 0 (-x+t) = latticeDist x t := by
    simpa only [neg_add_cancel] using latticeDist_add_left (-x) x t
  refine ⟨⟨fun i => {t | x+t ∈ W.region i},fun i => -x+W.source i,
    fun i => -x+W.target i,?_,?_,?_,?_,?_⟩⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ a b => Set.disjoint_left.mp (W.disjoint ne) a b
  · intro i t ht
    obtain ⟨col,le⟩ := W.colored i ht
    constructor
    · cases i <;> exact col
    change latticeDist 0 t ≤ k
    simpa only [neg_add_cancel_left] using (move (x+t)).trans_le
      (show latticeDist x (x+t) ≤ k from le)
  · intro i
    exact (move (W.source i)).trans_le (W.starts i)
  · intro i
    exact (move (W.target i)).trans (W.ends i)
  intro i
  apply (W.walk i).add_left (-x)
  intro t ht
  change x+(-x+t) ∈ W.region i
  rwa [add_neg_cancel_left]

theorem four_prob_le_origin (p : Icc (0:ℝ) 1) (x : Site) (k : ℕ) :
    (siteLaw p).real {ω | FourBox ω x k} ≤ boxMass p k := by
  have ms := (reads_fourBox 0 k).asColors.measurableSet (finite_boxAround 0 k)
  have he : (siteLaw p).real (shiftConfig x ⁻¹' {ω | FourBox ω 0 k}) = boxMass p k := by
    rw [← map_measureReal_apply (measurePreserving_shiftConfig p x).measurable ms,
      (measurePreserving_shiftConfig p x).map_eq]
    rfl
  rw [← he]
  exact measureReal_mono fun _ h => four_at_origin h

def Window (E K : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ p : Icc (0:ℝ) 1,
    |(p:ℝ)-(critical:ℝ)| *(k:ℝ)^(3/4:ℝ) ≤ E →
    boxMass p k ≤ K * (k:ℝ)^(-(5/4:ℝ))

#print axioms four_prob_le_origin
end
end KiwiLean.R404.Triangular.Clock
