import KiwiLean.R033.ReverseGaussianLaw
import KiwiLean.R033.IndependentWindows

/-! At any time the stationary sech process is the sum of its
covariance column times one standard Gaussian and a signed, scaled
independent copy of the full process. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem sech_standard (G : PathLaw stationary) (s : ℝ) :
    MeasurePreserving (G.X s) G.μ (gaussianReal 0 1) := by
  refine ⟨G.meas s,?_⟩
  rw [(G.gaussian.hasGaussianLaw_eval s).map_eq_gaussianReal,G.mean,
    ←covariance_self (G.meas s).aemeasurable,G.covar]
  simp [stationary]

theorem sech_nonzero (G : PathLaw stationary) (s : ℝ) :
    ∀ᵐ w ∂G.μ, G.X s w ≠ 0 := by
  have a : ∀ᵐ x ∂(gaussianReal 0 1), x ≠ 0 :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le (Measure.ae_ne _ _)
  exact (sech_standard G s).quasiMeasurePreserving.ae a

def sechResidual (G : PathLaw stationary) (s : ℝ) :
    PathLaw (fun t u => arg (t-s)*arg (u-s)*stationary t u) where
  Ω := G.Ω
  μ := G.μ
  X := fun t w => arg (t-s)*G.X t w
  meas := fun _ => (G.meas _).const_mul _
  cont := fun w => (show Continuous (fun t => arg (t-s)) by
    unfold arg
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => (cosh_pos _).ne')).mul (G.cont w)
  gaussian := G.gaussian.smul (fun t => arg (t-s))
  mean := fun _ => by rw [integral_const_mul,G.mean,mul_zero]
  covar := fun _ _ => by
    rw [covariance_const_mul_left,covariance_const_mul_right,G.covar]
    ring

def sechScalar (G : PathLaw stationary) (s : ℝ) :
    PathLaw (fun t u => stationary t s*stationary u s) where
  Ω := G.Ω
  μ := G.μ
  X := fun t w => stationary t s*G.X s w
  meas := fun _ => (G.meas _).const_mul _
  cont := fun _ => (show Continuous (fun t => stationary t s) by
    unfold stationary
    exact Continuous.inv₀ (by fun_prop) (fun _ => (cosh_pos _).ne')).mul continuous_const
  gaussian := (G.gaussian.comp_right (fun _ => s)).smul (fun t => stationary t s)
  mean := fun _ => by rw [integral_const_mul,G.mean,mul_zero]
  covar := fun _ _ => by
    rw [covariance_const_mul_left,covariance_const_mul_right,G.covar]
    simp [stationary]

theorem sech_split_identity (s t u : ℝ) :
    arg (t-s)*arg (u-s)*stationary t u + stationary t s*stationary u s = stationary t u := by
  have gap := scale_gap (t-s) (u-s)
  rw [sub_sub_sub_cancel_right] at gap
  apply mul_left_cancel₀ (cosh_pos ((t-u)/2)).ne'
  change cosh _ * (_ * (cosh ((t-u)/2))⁻¹ + amplitude (t-s)*amplitude (u-s)) =
    cosh _ * (cosh ((t-u)/2))⁻¹
  rw [mul_add,mul_comm _ (amplitude _ * _),gap,mul_inv_cancel₀ (cosh_pos _).ne',
    mul_left_comm,mul_inv_cancel₀ (cosh_pos _).ne']
  ring

def sechSplit (G : PathLaw stationary) (s : ℝ) : PathLaw stationary where
  Ω := G.Ω × G.Ω
  μ := G.μ.prod G.μ
  X := fun t w => combinedSample (sechResidual G s) (sechScalar G s) w t
  meas := fun t => (((sechResidual G s).meas t).comp measurable_fst).add
    (((sechScalar G s).meas t).comp measurable_snd)
  cont := fun w => ((sechResidual G s).cont w.1).add ((sechScalar G s).cont w.2)
  gaussian := by
    let L := sechResidual G s
    let R := sechScalar G s
    constructor
    intro I
    refine ⟨(Measurable.of_eval (fun _ : I => ((L.meas _).comp measurable_fst).add
      ((R.meas _).comp measurable_snd))).aemeasurable,?_⟩
    exact (combined_grid L R fun i : I => (i:ℝ)).gaussian
  mean := by
    let L := sechResidual G s
    let R := sechScalar G s
    intro t
    change (∫ w, L.X t w.1 + R.X t w.2 ∂L.μ.prod R.μ) = 0
    rw [integral_add (((L.gaussian.hasGaussianLaw_eval t).integrable).comp_fst R.μ)
      (((R.gaussian.hasGaussianLaw_eval t).integrable).comp_snd L.μ),integral_fun_fst,integral_fun_snd]
    simp [L.mean,R.mean]
  covar := by
    let L := sechResidual G s
    let R := sechScalar G s
    intro t u
    let v := fun j : Bool => if j then t else u
    let f := fun (w : L.Ω × R.Ω) (j : Bool) => combinedSample L R w (v j)
    have mf : Measurable f := Measurable.of_eval (fun _ =>
      ((L.meas _).comp measurable_fst).add ((R.meas _).comp measurable_snd))
    have h : cov[fun z : Bool → ℝ => z true,fun z : Bool → ℝ => z false;(L.μ.prod R.μ).map f] = _ :=
      (combined_grid L R v).covar true false
    rw [covariance_map_fun (measurable_pi_apply true).aestronglyMeasurable
      (measurable_pi_apply false).aestronglyMeasurable mf.aemeasurable] at h
    exact h.trans (sech_split_identity s t u)

def sechLift (G : PathLaw stationary) (s : ℝ) (z : G.Ω × ℝ) : C(ℝ,ℝ) :=
  ⟨fun t => arg (t-s)*G.X t z.1 + stationary t s*z.2,
    ((sechResidual G s).cont z.1).add ((show Continuous (fun t => stationary t s) by
      unfold stationary
      exact Continuous.inv₀ (by fun_prop) (fun _ => (cosh_pos _).ne')).mul continuous_const)⟩

theorem sechLift_preserving (G : PathLaw stationary) (s : ℝ) :
    MeasurePreserving (sechLift G s) (G.μ.prod (gaussianReal 0 1)) (G.μ.map G.path) := by
  have hp := (MeasurePreserving.id G.μ).prod (sech_standard G s)
  have m : Measurable (sechLift G s) :=
    ContinuousMap.measurable_iff_eval.mpr (fun _ =>
      (((G.meas _).comp measurable_fst).const_mul _).add (measurable_snd.const_mul _))
  refine ⟨m,?_⟩
  rw [←hp.map_eq,Measure.map_map m hp.measurable]
  exact (sechSplit G s).path_law_unique G

theorem sechLift_integral (G : PathLaw stationary) (s : ℝ) {f : C(ℝ,ℝ) → ℝ} (mf : Measurable f) :
    (∫ w, f (G.path w) ∂G.μ) =
      ∫ z, f (sechLift G s z) ∂G.μ.prod (gaussianReal 0 1) := by
  rw [←integral_map G.path_meas.aemeasurable mf.aestronglyMeasurable,
    ←(sechLift_preserving G s).map_eq,
    integral_map (sechLift_preserving G s).measurable.aemeasurable mf.aestronglyMeasurable]

#print axioms sechLift_preserving
#print axioms sechLift_integral
end KiwiLean.R033
