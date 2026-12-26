import KiwiLean.R033.DoubleSech

/-! Restore the missing upper noise twice, reversing the inner
stationary completion. The positive scale factors preserve every
zero-barrier test including the common midpoint. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def reversedCompletion (G : PathLaw stationary) {a b : ℝ} (Q : PathLaw (windowKernel a b)) :
    PathLaw stationary where
  Ω := (completedSech G Q).Ω
  μ := (completedSech G Q).μ
  X := fun t w => (edge (-t) a)⁻¹ * (completedSech G Q).X (-t) w
  meas := fun t => ((completedSech G Q).meas (-t)).const_mul _
  cont := fun w => ((show Continuous (fun t => edge (-t) a) by unfold edge; fun_prop).inv₀
    (fun _ => (edge_pos ..).ne')).mul (((completedSech G Q).cont w).comp continuous_neg)
  gaussian := ((completedSech G Q).gaussian.comp_right (fun t => -t)).smul
    (fun t => (edge (-t) a)⁻¹)
  mean := fun t => by rw [integral_const_mul,(completedSech G Q).mean,mul_zero]
  covar := fun s t => by
    rw [covariance_const_mul_left,covariance_const_mul_right,(completedSech G Q).covar]
    have eq : stationary (-s) (-t) = stationary s t := by
      unfold stationary
      rw [show (-s - -t)/2 = -((s-t)/2) by ring,cosh_neg]
    rw [eq]
    field_simp [(edge_pos (-s) a).ne',(edge_pos (-t) a).ne']

theorem double_restoration (G : PathLaw stationary) {T : ℝ}
    (Q : PathLaw (windowKernel (exp (-T)) (exp 0))) (tp : 0 ≤ T) :
    (doubleLaw G (joinPathLaw Q) : Measure DoubleState).real (doubleTest (exp (-T)) T) =
      survival G.samples G.μ (2*T) := by
  let L := completedSech (reversedCompletion G Q) Q
  let r := fun z : L.Ω => ((Q.path z.1,Q.path z.2.1),G.path z.2.2)
  have pres : MeasurePreserving r L.μ (doubleLaw G (joinPathLaw Q) : Measure DoubleState) :=
    (((joinPathLaw_preserving Q).prod (joinPathLaw_preserving Q)).prod
      (joinPathLaw_preserving G)).comp ((measurePreserving_prodAssoc Q.μ Q.μ G.μ).symm _)
  have read (z : L.Ω) (t : ℝ) :
      doubleRead (exp (-T)) (r z) t = edge (-t) (exp (-T)) * L.X t z := by
    let a := edge (-t) (exp (-T))
    let b := edge t (exp 0)
    let y := Q.X (-t) z.2.1 + edge (-t) (exp 0) * G.X (-t) z.2.2
    change a*Q.X t z.1 + b*y = a*(Q.X t z.1 + b*(a⁻¹*y))
    have ap : a ≠ 0 := (edge_pos ..).ne'
    field_simp
  have eq : r ⁻¹' doubleTest (exp (-T)) T = below L.X (Icc (-T) T) 0 := by
    ext z
    refine forall_congr' fun t => forall_congr' fun _ => ?_
    change doubleRead (exp (-T)) (r z) t ≤ 0 ↔ L.X t z ≤ 0
    rw [read]
    exact ⟨fun h => nonpos_of_mul_nonpos_right h (edge_pos ..),
      mul_nonpos_of_nonneg_of_nonpos (edge_pos ..).le⟩
  rw [measureReal_def,←pres.measure_preimage (doubleTest_meas ..).nullMeasurableSet,eq]
  change L.μ.real (below L.X (Icc (-T) T) (fun _ => 0)) = _
  rw [L.zero_below_unique (upperEdgeLaw G (exp (-T))),←sech_shift G (-T)
    (show 0 ≤ 2*T by positivity),show -T+2*T = T by ring]
  change G.μ.real _ = _
  apply congrArg G.μ.real
  ext w
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  change edge t (exp (-T)) * G.X t w ≤ 0 ↔ G.X t w ≤ 0
  exact ⟨fun h => nonpos_of_mul_nonpos_right h (edge_pos ..),
    mul_nonpos_of_nonneg_of_nonpos (edge_pos ..).le⟩

#print axioms reversedCompletion
#print axioms double_restoration
end KiwiLean.R033
