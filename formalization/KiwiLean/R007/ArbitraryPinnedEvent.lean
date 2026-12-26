import KiwiLean.R007.ArbitraryPinnedMonitors
import KiwiLean.R007.PinReadouts
import KiwiLean.R007.PinBoxes
/-! Simultaneous two-pin transfer for a genuine countable family of nonconstant
  thresholds at arbitrary physical positions in the window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal

def monitorBox {ι : Type} (b : ι → ℝ) (e : ℝ) : Set ((ι ⊕ Bool) → ℝ) :=
  {y | ∀ i, y (.inl i) ≤ b i} ∩ {y | ∀ j : Bool, y (.inr j)∈Icc 0 e}

theorem measurable_monitor_box {ι : Type} [Countable ι] (b : ι → ℝ) (e : ℝ) : MeasurableSet (monitorBox b e) := by
  apply MeasurableSet.inter
  · simp only [ofPred_forall];exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply _) measurable_const
  · simp only [ofPred_forall];exact MeasurableSet.iInter fun i => (measurable_pi_apply _) measurableSet_Icc

theorem equal_pinned_monitors {Ω Ω' ι : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable ι]
    {P : Measure Ω} {Q : Measure Ω'} {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    {I : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
    (law : ∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q) {T : ℝ} (hT : 0≤T)
    (s b : ι→ℝ) (hs : ∀i,s i∈Icc 0 T) (e : ℝ) :
    let Z := state I hidden
    P.real ({w | ∀i,J (load (s i)) w ≤ b i} ∩ whiteBox J T 0 e) =
      Q.real {w | (∀i,readout (Z (s i) w) ≤ b i) ∧ leftRead (Z 0 w)∈Icc 0 e ∧ rightRead (Z T w)∈Icc 0 e} := by
  let Z := state I hidden
  apply congrArg ENNReal.toReal
  have H := (white_causal_monitor_law law law' hT s hs).measure_mem_eq (s:=monitorBox b e) (measurable_monitor_box b e)
  refine H.trans (measure_congr ?_)
  filter_upwards [lpin_ae I 0,rpin_ae I T] with w L R
  change ((∀i,I ((hidden 0).load (s i)) w ≤ b i) ∧ ∀j : Bool,I (if j then rightPin T else leftPin 0) w∈Icc 0 e) = _
  simp only [Bool.forall_bool,ite_true,ite_eq_right (by decide : ¬ false=true)]
  rw [L,R]
  rfl
#print axioms equal_pinned_monitors
end KiwiLean.R007.Gaussian
