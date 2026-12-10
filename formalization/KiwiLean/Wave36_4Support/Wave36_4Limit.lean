module

public import KiwiLean.Wave36_4Support.Wave36_4Threshold
public import KiwiLean.Wave36_4Support.Wave36_4Tagged
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

open scoped Topology
open Filter MeasureTheory Set Real
namespace KiwiLean.Wave36_4

/-- Pathwise inputs for the Poisson coupling. The threshold comparisons
are the horizontal and vertical Busemann statements; the rank limits
are the two marginal Poisson count laws. In particular this structure
does not assert convergence of the two random permutation statistics. -/
structure CoupledRanks where
  marks : Set (ℝ × ℝ)
  first : ℕ → ℝ × ℝ
  vertical : ℕ → ℝ
  xRank : ℕ → ℝ → ℝ
  yRank : ℕ → ℝ → ℝ
  r : ℝ
  w : ℝ
  jumpHeight : ℝ

structure CoupledRanks.Valid (C : CoupledRanks) : Prop where
  localFinite : ∀ a b, (posBox C.marks a b).Finite
  uniqueX : Set.InjOn Prod.fst C.marks
  firstSpec : ∀ n, C.first n ∈ C.marks ∧ 0 < (C.first n).1 ∧ 0 < (C.first n).2 ∧
    (C.first n).2 ≤ C.vertical n
  rPos : 0 < C.r
  wPos : 0 < C.w
  xThreshold : ∀ q : ℚ, 0 < q → ∀ᶠ n in atTop, (C.first n).1 < q ↔ C.r < q
  yThreshold : ∀ q : ℚ, 0 < q → ∀ᶠ n in atTop, C.vertical n < q ↔ C.w < q
  xMono : ∀ n, Monotone (C.xRank n)
  yMono : ∀ n, Monotone (C.yRank n)
  xCount : ∀ q : ℚ, 0 < q → Tendsto (fun n => C.xRank n q) atTop (𝓝 (q : ℝ))
  yCount : ∀ q : ℚ, 0 < q → Tendsto (fun n => C.yRank n q) atTop (𝓝 (q : ℝ))
  isJumpMark : (C.r,C.jumpHeight) ∈ C.marks

def CoupledRanks.normalized (C : CoupledRanks) (n : ℕ) : ℝ × ℝ :=
  (C.xRank n (C.first n).1,C.yRank n (C.first n).2)

def CoupledRanks.target (C : CoupledRanks) : ℝ × ℝ := (C.r,C.jumpHeight)

theorem CoupledRanks.converges (C : CoupledRanks) (V : C.Valid) :
    Tendsto C.normalized atTop (𝓝 C.target) := by
  obtain ⟨z,hz,hzr,_,_,hlim⟩ :=
    coordinate_stabilization_from_two_axes C.marks C.first C.vertical C.r C.w
      V.localFinite V.uniqueX V.firstSpec V.rPos V.wPos V.xThreshold V.yThreshold
      C.xRank C.yRank V.xMono V.yMono V.xCount V.yCount
  have E : z = C.target := V.uniqueX hz V.isJumpMark hzr
  rw [← E]
  exact hlim

theorem CoupledRanks.jumpHeight_pos (C : CoupledRanks) (V : C.Valid) : 0 < C.jumpHeight := by
  obtain ⟨z,hz,hzr,hzy,_,_⟩ :=
    coordinate_stabilization_from_two_axes C.marks C.first C.vertical C.r C.w
      V.localFinite V.uniqueX V.firstSpec V.rPos V.wPos V.xThreshold V.yThreshold
      C.xRank C.yRank V.xMono V.yMono V.xCount V.yCount
  have E : z = C.target := V.uniqueX hz V.isJumpMark hzr
  rw [E] at hzy
  exact hzy

/-- Joint weak convergence of the two ranks, with the exact survival
measure of the identified limit. Neither the convergence nor the
survival of the final tag is assumed. The finite trace and its
fixed-height stationary input remain explicit. -/
theorem coupled_joint_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (C : Ω → CoupledRanks) (W : TaggedWindow Ω)
    (hN : ∀ n, AEMeasurable (fun ω => (C ω).normalized n) μ)
    (hZ : AEMeasurable (fun ω => (C ω).target) μ)
    (hValid : ∀ᵐ ω ∂μ, (C ω).Valid)
    (hFirst : ∀ y, 0 ≤ y → ∀ᵐ ω ∂μ,
      FirstPositive (W.start y ω) (W.before y ω) ∧ FirstPositive (C ω).r (W.after y ω))
    (hTrace : ∀ y, 0 ≤ y → ∀ᵐ ω ∂μ, (y < (C ω).jumpHeight) ↔
      (C ω).r ∈ W.before y ω ∧
        StationaryBarrierTrace (C ω).r (W.before y ω) (W.marks y ω) (W.after y ω))
    (hConditional : ∀ (y : ℝ), 0 ≤ y → ∀ A : Set ℝ, MeasurableSet A →
      μ.real {ω | W.start y ω ∈ A ∧ startSurvives W y ω ∧ emptyStrip W y ω} =
        ∫ r in A ∩ Ioi 0, exp (-r) * exp (-y) * exp (-(r*y))) :
    TendstoInDistribution (fun n ω => (C ω).normalized n) atTop
      (fun ω => (C ω).target) (fun _ => μ) μ ∧
    (∀ (y : ℝ), 0 ≤ y → ∀ A : Set ℝ, MeasurableSet A →
      μ.real {ω | (C ω).r ∈ A ∧ y < (C ω).jumpHeight} =
        ∫ r in A ∩ Ioi 0, exp (-r) * exp (-((1+r)*y))) := by
  exact ⟨tendstoInDistribution_of_ae_tendsto hN hZ
      (hValid.mono (fun ω hw => (C ω).converges hw)),
    tagged_joint_survival μ (fun ω => (C ω).r) (fun ω => (C ω).jumpHeight)
      W hFirst hTrace hConditional⟩

#print axioms CoupledRanks.converges
#print axioms coupled_joint_limit
end KiwiLean.Wave36_4
