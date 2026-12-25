import KiwiLean.R033.PhysicalSplitClock
import KiwiLean.R033.ReverseConditional

/-! Conditional suffix tests on the physical Brownian frequency blocks.
The actual final block may terminate between dyadic frequencies. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

theorem physical_reverse_test (F : FBM.{0} (1/2)) (h : ℕ)
    {Y : Type} [MeasurableSpace Y] (W : Measure Y) [IsProbabilityMeasure W]
    (e : Y → ℕ → F.Ω) {A B : Set Y}
    (ma : MeasurableSet A) (mb : MeasurableSet B) (sub : B ⊆ A)
    {C r : ℝ} (rp : 0 ≤ r) (prob : (1-r)*W.real A ≤ W.real B)
    {s hi J D δ : ℝ} (dp : 0 < D) (jp : 0 ≤ J) (n : ℕ)
    (margin : (D+1)*exp (-(1/4:ℝ)*J) ≤ δ) (f : ℝ → ℝ)
    (ih : Integrable (fun z => physicalCutHeight F h (e z) s) W)
    (moment : (∫ z in A, physicalCutHeight F h (e z) s ∂W)/W.real A ≤ C)
    (shave : ∀ z ∈ B, ∀ t ∈ Icc (s-J-n) s,
      (∑ i : Fin (prefixCover h), ordinaryRefPulse F i.val ((h:ℝ)+2) (e z i.val) t)
        ≤ radialShave s (1/4) δ f t) :
    W.real (A ∩ (reverseTests s hi J D f (fun z => physicalHalfRead F h (e z) s false) n)ᶜ) /
      W.real A ≤ C/D+r := by
  refine reverse_conditional_test W ma mb sub rp prob _ ?_ ih moment dp jp n margin f _
    (fun z => physicalHalfRead F h (e z) s true)
    (fun z => (physical_split_clock F h (e z) s).2.1)
    (fun z => (physical_split_clock F h (e z) s).2.2) ?_
  · intro z
    exact cutHeight_nonneg _ _ _ _ (fun i _ =>
      mul_nonneg (sqrt_nonneg _) (blockHeight_nonneg ..))
  · intro z hz t ht
    rw [(physical_split_clock F h (e z) s).1 t,← Fin.sum_univ_eq_sum_range]
    exact shave z hz t ht

#print axioms physical_reverse_test
end KiwiLean.R033
