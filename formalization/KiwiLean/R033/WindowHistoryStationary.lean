import KiwiLean.R033.ReverseWindowProduct
import KiwiLean.R033.WindowHistories

/-! Exact conditional stationarity at every cut retaining whole slabs,
with arbitrary lower endpoint and arbitrary finite wall. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem conditioned_preserving {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {W : Measure X} {Q : Measure Y} {T : X → Y} (p : MeasurePreserving T W Q)
    {A : Set Y} (ma : MeasurableSet A) :
    MeasurePreserving T (ProbabilityTheory.cond W (T ⁻¹' A)) (ProbabilityTheory.cond Q A) := by
  refine ⟨p.measurable,?_⟩
  ext1 B mb
  rw [Measure.map_apply p.measurable mb,cond_apply' (p.measurable mb),cond_apply' mb,
    ← preimage_inter,p.measure_preimage ma.nullMeasurableSet,
    p.measure_preimage (ma.inter mb).nullMeasurableSet]

theorem WindowHistories.stationary {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {s : ℝ} {l : ℕ → ℝ}
    {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ} (p : WindowHistories F P s l K g)
    (n : ℕ) {m : ℕ} (cut : l n ≤ reverseClock s m) :
    prefixUpdateKernel (reverseProposals F s m) (reverseAccept m (Icc (l n) s) (g n)) ∘ₘ
      (P n : Measure _).map (reverseSplit m) = (P n : Measure _).map (reverseSplit m) := by
  obtain ⟨σ,_,prod⟩ := reverseWindow_product F (p.cover n) cut
  have ma := (reverseAccept_closed m (Icc (l n) s) (g n)).measurableSet
  have move := conditioned_preserving prod ma
  have event : (reverseSplit m ∘ reverseWindowHistory F (l n) s (K n)) ⁻¹'
      reverseAccept m (Icc (l n) s) (g n) = reverseWindowEvent F (l n) s (K n) (g n) := by
    rw [preimage_comp,historyTest_split]
    rfl
  rw [event] at move
  rw [← (p.law n).map_eq,Measure.map_map (reverseSplit_continuous m).measurable
    (p.law n).measurable,move.map_eq]
  exact conditioned_prefix_invariant _ _ ma

#print axioms WindowHistories.stationary
end KiwiLean.R033
