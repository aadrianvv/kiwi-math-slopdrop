import KiwiLean.R033.ExteriorDominated
import KiwiLean.R033.CompleteUpperEdge
import KiwiLean.R033.CenteredBenchmark

/-! Restore the missing upper noise exactly. The lower cutoff only
multiplies the stationary path by a strictly positive function, so
the completed process has the exact stationary zero-barrier price. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def completedSech (G : PathLaw stationary) {a b : ℝ} (Q : PathLaw (windowKernel a b)) :
    PathLaw (fun s t => edge s a * edge t a * stationary s t) where
  Ω := Q.Ω × G.Ω
  μ := Q.μ.prod G.μ
  X := fun t w => combinedSample Q (upperEdgeLaw G b) w t
  meas := fun t => ((Q.meas t).comp measurable_fst).add
    (((upperEdgeLaw G b).meas t).comp measurable_snd)
  cont := fun w => (Q.cont w.1).add ((upperEdgeLaw G b).cont w.2)
  gaussian := by
    let R := upperEdgeLaw G b
    constructor
    intro I
    refine ⟨(Measurable.of_eval (fun _ : I => ((Q.meas _).comp measurable_fst).add
      ((R.meas _).comp measurable_snd))).aemeasurable,?_⟩
    exact (combined_grid Q R fun i : I => (i:ℝ)).gaussian
  mean := by
    let R := upperEdgeLaw G b
    intro t
    change (∫ w, Q.X t w.1 + R.X t w.2 ∂Q.μ.prod R.μ) = 0
    rw [integral_add (((Q.gaussian.hasGaussianLaw_eval t).integrable).comp_fst R.μ)
      (((R.gaussian.hasGaussianLaw_eval t).integrable).comp_snd Q.μ),integral_fun_fst,integral_fun_snd]
    simp [Q.mean,R.mean]
  covar := by
    let R := upperEdgeLaw G b
    intro s t
    let u := fun j : Bool => if j then s else t
    let f := fun (w : Q.Ω × R.Ω) (j : Bool) => combinedSample Q R w (u j)
    have mf : Measurable f := Measurable.of_eval (fun _ =>
      ((Q.meas _).comp measurable_fst).add ((R.meas _).comp measurable_snd))
    have h : cov[fun z : Bool → ℝ => z true,fun z : Bool → ℝ => z false;(Q.μ.prod R.μ).map f] = _ :=
      (combined_grid Q R u).covar true false
    rw [covariance_map_fun (measurable_pi_apply true).aestronglyMeasurable
      (measurable_pi_apply false).aestronglyMeasurable mf.aemeasurable] at h
    change cov[fun w => combinedSample Q R w s,fun w => combinedSample Q R w t; Q.μ.prod R.μ] =
      windowKernel a b s t + edge s b * edge t b * stationary s t at h
    exact h.trans (by rw [window_factors]; ring)

def exteriorPerturbation (G : PathLaw stationary) (w : G.Ω) (t : ℝ) :=
  -(edge t (exp 0) * G.X t w)

theorem exteriorPerturbation_cont (G : PathLaw stationary) (w : G.Ω) :
    Continuous (exteriorPerturbation G w) :=
  ((show Continuous (fun t => edge t (exp 0)) by unfold edge; fun_prop).mul (G.cont w)).neg

theorem exteriorPerturbation_band (G : PathLaw stationary) {D : ℝ} (dp : 0 ≤ D)
    {w : G.Ω} (hw : w ∈ exteriorEnvelope G D) (t : ℝ) (ht : t ≤ 0) :
    |exteriorPerturbation G w t| ≤ exteriorCap D t := by
  have high : |G.X t w| ≤ ouGain 0 t * D := by
    have H := hw.1 t ht
    have L := hw.2 t ht
    simp only [one_mul,neg_mul] at H L
    exact abs_le.mpr ⟨neg_le.mp L,H⟩
  rw [exteriorPerturbation,abs_neg,abs_mul,abs_of_pos (edge_pos ..)]
  apply (mul_le_mul_of_nonneg_left high (edge_pos ..).le).trans
  rw [←mul_assoc,exteriorCap,mul_comm D]
  apply mul_le_mul_of_nonneg_right _ dp
  rw [edge_at_clock (exp_pos _),log_exp,ouGain,←exp_add,exp_le_exp]
  linarith only [add_one_le_exp (0-t)]

theorem exterior_restoration (F : FBM.{0} (1/2)) (G : PathLaw stationary) {l : ℝ} {K : ℕ}
    (wide : l ≤ reverseClock 0 1) (cover : reverseClock 0 K ≤ l) :
    let f := fun w => exteriorPrice F l K (exteriorPerturbation G w)
    Measurable f ∧ (∫ w, f w ∂G.μ) = survival G.samples G.μ (-l) := by
  intro f
  obtain ⟨Q,rep⟩ := exterior_price_rep F wide cover
  let L := completedSech G Q
  let E := terminalTest l 0 0
  let A := L.path ⁻¹' E
  have ma : MeasurableSet A := L.path_meas (terminalTest_meas ..)
  have read : f = fun w => Q.μ.real ((fun x => (x,w)) ⁻¹' A) := by
    funext w
    unfold f
    rw [rep _ (exteriorPerturbation_cont ..)]
    apply congrArg Q.μ.real
    ext x
    apply forall_congr' fun t => forall_congr' fun ht => ?_
    change Q.X t x ≤ -(edge t (exp 0) * G.X t w) ↔ Q.X t x + edge t (exp 0) * G.X t w ≤ 0
    exact le_neg_iff_add_nonpos_right
  rw [read]
  have m := measurable_measure_prodMk_right (μ:=Q.μ) ma
  refine ⟨m.ennreal_toReal,?_⟩
  simp only [measureReal_def]
  rw [integral_toReal m.aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _),
    ← Measure.prod_apply_symm ma]
  change L.μ.real (below L.X (Icc l 0) (fun _ => 0)) = _
  rw [L.zero_below_unique (upperEdgeLaw G (exp l)),←sech_shift G l
    (neg_nonneg.mpr (reverseWindow_lt wide).le),add_neg_cancel]
  change G.μ.real _ = _
  apply congrArg G.μ.real
  ext w
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  change edge t (exp l) * G.X t w ≤ 0 ↔ G.X t w ≤ 0
  exact ⟨fun h => nonpos_of_mul_nonpos_right h (edge_pos ..),
    mul_nonpos_of_nonneg_of_nonpos (edge_pos ..).le⟩

#print axioms completedSech
#print axioms exterior_restoration
end KiwiLean.R033
