import KiwiLean.R007.ArbitraryPinnedMonitors
import KiwiLean.R007.PinReadouts
import KiwiLean.R007.PinBoxes
/-! Mathematical endpoint marks are not monotone barriers. This transfer
compares ANY Borel predicate on the entire monitored position record jointly
with the actual two pins. Only the two pointwise pin readouts use a.e. equality. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem equal_borel_pinned_monitors {Ω Ω' ι:Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P:Measure Ω} {Q:Measure Ω'} {J:Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    {I:KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
    (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law':∀ u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q) {T:ℝ} (hT:0≤T)
    (s:ι→ℝ) (hs:∀i,s i∈Icc 0 T) (E:Set (ι→ℝ)) (mE:MeasurableSet E) (a b:ℝ):
    let Z:=state I hidden
    P.real ({w|(fun i=>J (load (s i)) w)∈E}∩whiteBox J T a b)=
    Q.real {w|(fun i=>readout (Z (s i) w))∈E ∧ leftRead (Z 0 w)∈Icc a b ∧ rightRead (Z T w)∈Icc a b}:=by
  intro Z
  let V:=fun y:(ι⊕Bool)→ℝ=>fun i:ι=>y (.inl i)
  let A:=V ⁻¹' E ∩ {y:((ι⊕Bool)→ℝ)|∀j:Bool,y (.inr j)∈Icc a b}
  have mv:Measurable V:=Measurable.of_eval (fun _=>measurable_pi_apply _)
  have mA:MeasurableSet A:=(mv mE).inter <| by
    simp only [ofPred_forall];exact MeasurableSet.iInter fun j=>(measurable_pi_apply _) measurableSet_Icc
  apply congrArg ENNReal.toReal
  have H := (white_causal_monitor_law law law' hT s hs).measure_mem_eq (s:=A) mA
  refine H.trans (measure_congr ?_)
  filter_upwards [lpin_ae I 0,rpin_ae I T] with w L R
  change (((fun i=>I ((hidden 0).load (s i)) w)∈E) ∧ ∀j:Bool,I (if j then rightPin T else leftPin 0) w∈Icc a b) = _
  simp only [Bool.forall_bool,ite_true,ite_eq_right (by decide : ¬ false=true)]
  rw [L,R]
  rfl
#print axioms equal_borel_pinned_monitors
end KiwiLean.R007.Gaussian
