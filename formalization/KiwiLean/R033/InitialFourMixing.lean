import KiwiLean.R033.InitialPairLimits
import KiwiLean.R033.MarkedLimit
import KiwiLean.R033.ConditionalWorlds

/-! Compact terminal path tests asymptotically decouple from arbitrary
measurable tests on two finite prefixes of the original couplings. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem WindowHistories.initial_four_mixing {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {h : ℕ → ℕ} (big : Tendsto h atTop atTop)
    (h2 : ∀ n, 2 ≤ h n) {L η : ℝ} (lp : 0 ≤ L)
    (p : WindowHistories F P 0 (fun n => terminalStart (h n) 0)
      (fun n => prefixCover (h n)) (terminalWall 0 L η ∘ h))
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ))
    {k : ℕ} {S T : ℕ → Set (DyadicWorld F)}
    (ms : ∀ n, InitialMark F k (S n)) (mt : ∀ n, InitialMark F k (T n))
    {C : Set TerminalFour} (mc : C ∈ continuityTests (signedFourLaw μ : Measure TerminalFour)) :
    let V n := ProbabilityTheory.cond (Measure.pi (fun _ : Fin 3 => W))
      (symmetricFourEvent F (h n) L η)
    let A n := firstWorlds F ⁻¹' (S n ×ˢ T n)
    Tendsto (fun n => (V n).real (A n ∩ signedTerminalFour F (h n) ⁻¹' C) -
      (signedFourLaw μ : Measure TerminalFour).real C * (V n).real (A n)) atTop (𝓝 0) := by
  intro V A
  choose U law push using fun n => conditional_worlds F W ind noise (h2 n) lp η
  let z n := signedTerminalPair F (h n)
  let Q := μ.map (reverseSignedAt 0)
  have lim {B : ℕ → Set (DyadicWorld F)} (m : ∀ n, InitialMark F k (B n)) :
      MarkedLimit U z B (Q.prod Q) :=
    p.initial_pair_limits big W ind noise (reverseEndWall_cont ..)
      (fun t _ => reverseEndWall_nonneg lp t) (terminalWall_eventually _ _ _ big) weak
      (Eventually.of_forall m) law
  have mz (n) : Measurable (z n) := by
    let G := clipBrownWindow F (exp_pos _) (exp_le_exp.mpr (reverseWindow_lt (p.wide n)).le)
    have mp := (physical_terminal_law F W ind noise (h n) 0 G).measurable
    exact (laplaceDecode_meas.prodMap laplaceDecode_meas).comp mp
  have H := ((lim ms).prod (lim mt) mz).price (fun n => (mz n).prodMap (mz n)) mc
  apply H.2.congr
  intro n
  let B := S n ×ˢ T n
  have mb : MeasurableSet B := (ms n).1.prod (mt n).1
  let E := Prod.map (z n) (z n) ⁻¹' C
  have me : MeasurableSet E := ((mz n).prodMap (mz n)) mc.1
  have eq {D} (md : MeasurableSet D) : (V n).real (firstWorlds F ⁻¹' D) =
      ((U n).prod (U n) : Measure _).real D :=
    congrArg ENNReal.toReal ((push n).measure_preimage md.nullMeasurableSet)
  rw [← eq (mb.inter me),← eq mb,preimage_inter]
  rfl

#print axioms WindowHistories.initial_four_mixing
end KiwiLean.R033
