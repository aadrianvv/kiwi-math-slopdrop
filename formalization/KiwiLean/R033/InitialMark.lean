import KiwiLean.R033.TerminalSegment

/-! The selected lower blocks retain independence from the upper
ones before the barrier is imposed. The selection can observe the
entire coupling on each of the initial blocks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def InitialMark (F : FBM.{0} (1/2)) (k : ℕ) (A : Set (DyadicWorld F)) : Prop :=
  MeasurableSet A ∧ ∀ x y, (∀ i < k, x i = y i) → (x ∈ A ↔ y ∈ A)

theorem initial_independent {F : FBM.{0} (1/2)} {W : Measure (DyadicWorld F)}
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    {k : ℕ} {S T : Set (DyadicWorld F)} (ms : InitialMark F k S) (mt : MeasurableSet T)
    (tail : ∀ x y : DyadicWorld F, (∀ i, k ≤ i → x i = y i) → (x ∈ T ↔ y ∈ T)) :
    W (S ∩ T) = W S * W T := by
  classical
  let I := fun U : Set (DyadicWorld F) => U.indicator (fun _ => (1:ℝ))
  have mi {U} (m : MeasurableSet U) : Measurable (I U) := measurable_const.indicator m
  have eq {U} {x y : DyadicWorld F} (h : x ∈ U ↔ y ∈ U) : I U x = I U y := by
    by_cases b : x ∈ U
    · simp [I,b,h.mp b]
    · simp [I,b,h.not.mp b]
  have ip := independent_coordinate_factors ind (A:=Iio k) (B:=Ici k)
    (Set.disjoint_left.mpr fun i h e => (not_lt.mpr (show k ≤ i from e)) h) (mi ms.1) (mi mt)
    (fun x y h => eq (ms.2 x y h)) (fun x y h => eq (tail x y h))
  have read (U) : I U ⁻¹' ({1} : Set ℝ) = U := by
    ext x
    by_cases h : x ∈ U <;> simp [I,h]
  have h := ip.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 1)
    (measurableSet_singleton 1)
  rwa [read,read] at h

theorem terminalSegment_local (F : FBM.{0} (1/2)) (h j n : ℕ) {x y : DyadicWorld F}
    (eq : ∀ i : Fin n, x (j+i.val) = y (j+i.val)) :
    terminalSegmentPair F h j n x = terminalSegmentPair F h j n y := by
  have H (sg) : terminalSegment F h j n sg x = terminalSegment F h j n sg y := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [eq i]
  exact Prod.ext (H false) (H true)


theorem terminalSegment_marked {F : FBM.{0} (1/2)} {W : Measure (DyadicWorld F)}
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    {h k n : ℕ} {S : Set (DyadicWorld F)} (ms : InitialMark F k S)
    (low : Measurable (terminalSegmentPair F h 0 k))
    {ρ : Measure (C(ℝ,ℝ) × C(ℝ,ℝ))} [IsProbabilityMeasure ρ]
    (high : MeasurePreserving (terminalSegmentPair F h k n) W ρ) :
    MeasurePreserving (fun z => (terminalSegmentPair F h 0 k z,terminalSegmentPair F h k n z))
      (W.restrict S) (((W.restrict S).map (terminalSegmentPair F h 0 k)).prod ρ) := by
  have pair := low.prodMk high.measurable
  refine ⟨pair,(Measure.prod_eq ?_).symm⟩
  intro A B ma mb
  let L := terminalSegmentPair F h 0 k ⁻¹' A
  let H := terminalSegmentPair F h k n ⁻¹' B
  have ll : InitialMark F k (L ∩ S) := by
    refine ⟨(low ma).inter ms.1,fun x y e => and_congr ?_ (ms.2 x y e)⟩
    exact iff_of_eq (congrArg (· ∈ A) (terminalSegment_local F h 0 k (x:=x) (y:=y)
      (fun i => e _ (by simp))))
  have ip : W ((L ∩ S) ∩ H) = W (L ∩ S) * W H := by
    refine initial_independent ind ll (high.measurable mb) ?_
    intro x y e
    exact iff_of_eq (congrArg (· ∈ B) (terminalSegment_local F h k n (x:=x) (y:=y)
      (fun i => e _ (Nat.le_add_right ..))))
  rw [Measure.map_apply pair (ma.prod mb),Measure.restrict_apply (pair (ma.prod mb)),
    Measure.map_apply low ma,Measure.restrict_apply (low ma),← high.measure_preimage mb.nullMeasurableSet]
  change W ((L ∩ H) ∩ S) = W (L ∩ S) * W H
  rwa [inter_right_comm]

#print axioms terminalSegment_marked
end KiwiLean.R033
