import KiwiLean.R033.DoubleMixing
import KiwiLean.R033.InitialPairMixing

/-! Initial markings leave the entire limiting signed pair unchanged.
The marks may depend on the block couplings, even at atoms. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem WindowHistories.initial_pair_limits {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {h : ℕ → ℕ} (big : Tendsto h atTop atTop)
    {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}
    (p : WindowHistories F P 0 (fun n => terminalStart (h n) 0) K g)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {f : ℝ → ℝ} (cf : Continuous f) (fp : ∀ t ∈ Iic 0, 0 ≤ f t)
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r))
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ))
    {k : ℕ} {S : ℕ → Set (DyadicWorld F)} (ms : ∀ᶠ n in atTop, InitialMark F k (S n))
    {V : ℕ → ProbabilityMeasure (DyadicWorld F)}
    (law : ∀ n, (V n : Measure _) = ProbabilityTheory.cond W (terminalEvent F (h n) 0 (g n))) :
    let Q := μ.map (reverseSignedAt 0)
    let z n := signedTerminalPair F (h n)
    Tendsto (fun n => (V n).map (z n)) atTop (𝓝 (Q.prod Q)) ∧
      Tendsto (fun n => (twiceEvent (V n) (S n)).map (z n)) atTop (𝓝 (Q.prod Q)) := by
  intro Q z
  have mz (n) : Measurable (z n) := by
    let L := clipBrownWindow F (exp_pos _) (exp_le_exp.mpr
      (reverseWindow_lt (p.wide n)).le)
    have mt := (physical_terminal_law F W ind noise (h n) 0 L).measurable
    exact (laplaceDecode_meas.prodMap laplaceDecode_meas).comp mt
  apply rectangle_mixing mz
  intro B mb D md
  have mix {S : ℕ → Set (DyadicWorld F)} (mark : ∀ᶠ n in atTop, InitialMark F k (S n)) :
      Tendsto (fun n => (V n : Measure _).real (S n ∩ z n ⁻¹' (B ×ˢ D)) -
        (Q : Measure _).real B * (Q : Measure _).real D * (V n : Measure _).real (S n))
        atTop (𝓝 0) := by
    apply (p.initial_pair_mixing big W ind noise cf fp agree weak mb.1 mb.2 mark md.1 md.2).congr
    intro n
    rw [law n]
  refine ⟨?_,mix ms⟩
  have all : ∀ᶠ _ : ℕ in atTop, InitialMark F k univ :=
    Eventually.of_forall fun _ => ⟨MeasurableSet.univ,fun _ _ _ => Iff.rfl⟩
  have raw := mix (S:=fun _ => univ) all
  simp only [univ_inter,probReal_univ,mul_one] at raw
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs,abs_zero] using raw.abs)

#print axioms WindowHistories.initial_pair_limits
end KiwiLean.R033
