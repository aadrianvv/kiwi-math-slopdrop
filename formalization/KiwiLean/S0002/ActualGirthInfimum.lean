import KiwiLean.S0002.ActualPathLower
import KiwiLean.S0002.ActualPathUpper
import KiwiLean.S0002.GirthContinuity

/-! The infimum taken in one round parameter sphere equals the actual
unrestricted norm-sphere girth, including arbitrary continuous rectifiable
paths that were not parameterized as a radial graph. -/
namespace KiwiLean.S0002.Arclength
noncomputable section
open Real Set MeasureTheory NormedSpace
open _root_.KiwiLean.S0002.Pullback GaugeMetric GirthContinuity
open scoped NNReal ENNReal Interval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure PhysicalHalfPath (N : AddGroupNorm E) where
  curve : ℝ→Space N
  continuous : ContinuousOn curve (Icc 0 π)
  bv : BoundedVariationOn curve (Icc 0 π)
  unit : ∀ t∈Icc 0 π,N (toRound N (curve t))=1
  anti : curve π= -curve 0

def physicalLength {N : AddGroupNorm E} (w : PhysicalHalfPath N) : ℝ :=
    2*(eVariationOn w.curve (Icc 0 π)).toReal

theorem actual_girth_infimum (N : AddGroupNorm E) (F : E→ℝ) (ε : ℝ)
    (hF : ContDiff ℝ 1 F) (even : ∀ x,F (-x)=F x) (eqN : ∀ x,N x=Pullback.gauge F ε x)
    (hom : ∀ r : ℝ,∀ x : E,N (r • x)=|r| * N x) (nc : Continuous (N : E→ℝ))
    {κ K : ℝ≥0} (low : ∀ x : E,‖x‖≤κ*N x) (up : ∀ x : E,N x≤K*‖x‖)
    {r : ℝ} (hr : 0<r) (rad : ∀ x : E,N x=1 → r≤‖x‖)
    (inverse : ∀ x : E,N x=1 → radial F ε (normalize x)=x)
    (unit : ∀ x : E,‖x‖=1→N (radial F ε x)=1)
    [Nonempty (RoundSpeedLoop E)] :
    value (physicalLength (N:=N)) = value (inducedLength F ε) := by
  have upPath (c : RoundSpeedLoop E) : ∃ w : PhysicalHalfPath N, physicalLength w ≤ inducedLength F ε c := by
    obtain ⟨w,wc,wb,wu,wa,wbnd⟩ := actual_loop_upper N F ε hF even eqN hom up unit c
    exact ⟨⟨w,wc,wb,wu,wa⟩,wbnd⟩
  have : Nonempty (PhysicalHalfPath N) := by obtain ⟨c⟩ := (inferInstance : Nonempty (RoundSpeedLoop E)); obtain ⟨w,_⟩:=upPath c; exact ⟨w⟩
  have nonneg (c : RoundSpeedLoop E) : (0:ℝ) ≤ inducedLength F ε c :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ ↦ by unfold Pullback.gauge; positivity)
  have nphys (w : PhysicalHalfPath N) : 0≤physicalLength w := by unfold physicalLength; positivity
  apply le_antisymm
  · apply le_csInf (range_nonempty _)
    rintro z ⟨c,rfl⟩
    obtain ⟨w,hw⟩:=upPath c
    exact (val_le _ nphys w).trans hw
  · apply le_csInf (range_nonempty _)
    rintro z ⟨w,rfl⟩
    have hp : ∀ a : ℝ,0<a→∀ x : E,N (a • x)=a*N x := fun a ha x ↦ by rw [hom,abs_of_pos ha]
    exact actual_doubled_path_lower N F ε hF even eqN hp nc low hr rad inverse
      (fun c ↦ val_le _ nonneg c) pi_pos.le w.curve w.continuous w.bv w.unit w.anti

#print axioms actual_girth_infimum
end
end KiwiLean.S0002.Arclength
