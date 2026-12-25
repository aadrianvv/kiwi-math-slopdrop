import KiwiLean.R007.ThreeGridMarked
import KiwiLean.R007.SoftCapApproximation
import KiwiLean.R007.RawSoftPinEstimate
import KiwiLean.R007.ExteriorBoxMass
import KiwiLean.R007.MarkSetGap
/-! An arbitrary event of the entire interior raw sheet, including a joint
nonmonotone test of the two ends, may be carried through both cap truncation
and pin removal with an error independent of the test. The price multiplies
only the *unmarked* capped survival, never its reciprocal. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem marked_soft_to_capped_pin {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J:Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {η:ℝ} (hη:0<η) : ∃ c d:ℝ,0≤c ∧ 0≤d ∧ ∀ {D S e:ℝ},0≤D→0≤S→0<e→e≤1/2→
    ∀ n:ℕ,1≤(n:ℝ)+S+n→∀{κ:Type} (u:κ→Gaussian.Driving),
    (∀i,sheetSupported (Ioc 0 ((n:ℝ)+S+n)) (u i))→∀(G:Set (κ→ℝ)),MeasurableSet G →
    let T:ℝ:=n+S+n;let t:=capTime n S;let k:=capThreshold n D η
    let M:=(fun (w:Ω) i=>J (u i) w) ⁻¹' G
    let Q:=P.real (M∩{w|∀q:ℚ,J (interior T (grid T q)) w≤softProfile T D η (grid T q)})
    let H:=P.real ((M∩{w|∀i,J (load (t i)) w≤k i})∩whiteBox J T 0 e)/independentPinMass 0 e
    0≤Q-H ∧ Q-H≤((exp (c*D*exp (-η)^n/(1-exp (-η)))-1)+d*e)*cappedMass P J n S D η:=by
  obtain ⟨c,hc,C⟩:=soft_vs_caps law hη
  obtain ⟨d,hd,D⟩:=raw_soft_pin_cost law
  refine ⟨c,d,hc,hd,?_⟩
  intro D' S e D0 S0 e0 e1 n hT κ u hu G mg T t k M Q H
  let A:={w|∀i,J (interior T (t i)) w≤k i}
  let Z:={w|∀i,J (interior T (t i)) w≤softProfile T D' η (t i)}
  have mm:MeasurableSet M:=mg.preimage (Measurable.of_eval (fun _=>eval_meas J _))
  have ma:MeasurableSet A:=by
    simp only [A,ofPred_forall];exact MeasurableSet.iInter fun i=>measurableSet_le (eval_meas J _) measurable_const
  have az:A⊆Z:=fun w h i=>(h i).trans (cap_uses_tail S0 D0 n i).2
  have hgrid:=three_grid_ae (J:=J) law (Nat.cast_nonneg n) S0 (soft_profile_cont T D' η)
  have link:Q=P.real (M∩Z):=by
    apply congrArg ENNReal.toReal;apply measure_congr
    filter_upwards [hgrid] with w eq;exact propext (and_congr_right (fun _=>eq))
  have zsoft:P.real Z=softMass P J T D' η:=by
    apply congrArg ENNReal.toReal;apply measure_congr
    filter_upwards [hgrid] with w eq;exact propext eq.symm
  have caps:=C D0 S0 n hT
  have Pn:=D hT e0 e1 t k (cap_time_mem (Nat.cast_nonneg n) S0) (cap_threshold_nonneg D0) u hu mg
  have hB:P.real (whiteBox J T 0 e)=independentPinMass 0 e:=white_box_mass law (show 0≤T from zero_le_one.trans hT) 0 e
  let K:=P.real ((M∩{w|∀i,J (load (t i)) w≤k i})∩whiteBox J T 0 e)
  change 0≤P.real (M∩A)-K/P.real (whiteBox J T 0 e) ∧ P.real (M∩A)-K/P.real (whiteBox J T 0 e)≤d*e*P.real A at Pn
  rw [hB] at Pn
  change 0≤P.real (M∩A)-H ∧ P.real (M∩A)-H≤d*e*P.real A at Pn
  have Cn:P.real A=cappedMass P J n S D' η:=rfl
  have gap:=marked_set_gap (μ:=P) (M:=M) az ma mm
  have lo:=measureReal_mono (μ:=P) (inter_subset_inter_right M az)
  rw [←link,zsoft,Cn] at gap
  rw [←link] at lo
  rw [Cn] at Pn
  change _≤softMass P J T D' η ∧ softMass P J T D' η≤_ at caps
  refine ⟨by linarith only [lo,Pn.1],?_⟩
  linarith only [gap,Pn.2,caps.2]
#print axioms marked_soft_to_capped_pin
end KiwiLean.R007.Gaussian
