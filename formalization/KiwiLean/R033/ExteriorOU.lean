import KiwiLean.R033.SechUnitPrice
import KiwiLean.P4a.UnitBall
import KiwiLean.P4b.FBMQuarterLaw
/-! Genuine finite or continuous exterior price. Compare the stationary
sech process to one (clock-reversed at the boundary) Brownian Lamperti
process and use a single Brownian unit-ball event, independent of how
long the Kac observation interval is. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal Topology ProbabilityTheory

def ouClock (c t:ℝ):ℝ:=exp (t-c)
def ouGain (c t:ℝ):ℝ:=exp (-(t-c)/2)
def ouCov (s t:ℝ):ℝ:=exp (-|s-t|/2)
def ouRead (F:FBM (1/2))(c t:ℝ)(z:F.Ω):ℝ:=ouGain c t*F.B (ouClock c t) z
def exteriorWeight (c t:ℝ):ℝ:=exp (-exp (c-t))
def exteriorWall (c t:ℝ):ℝ:=exp ((t-c)/2)
theorem ou_gram_fin (F:FBM (1/2))(c s t:ℝ):
    cov[ouRead F c s,ouRead F c t;F.μ]=ouCov s t:=by
  change cov[(fun z=>ouGain c s*F.B (ouClock c s) z),(fun z=>ouGain c t*F.B (ouClock c t) z);F.μ]=_
  rw [covariance_const_mul_left,covariance_const_mul_right]
  simp only [covariance,F.centered,sub_zero]
  have ord (x y:ℝ)(xy:x≤y):(∫z,F.B (ouClock c x) z*F.B (ouClock c y) z ∂F.μ)=ouClock c x:=
    F.brownian_second (exp_pos _).le (exp_le_exp.mpr (sub_le_sub_right xy c))
  rcases le_total s t with le|le
  · rw [ord s t le,ouCov,abs_of_nonpos (sub_nonpos.mpr le)]
    simp only [ouGain,ouClock,←exp_add];congr 1;ring
  · rw [show (fun z=>F.B (ouClock c s) z*F.B (ouClock c t) z)=
        (fun z=>F.B (ouClock c t) z*F.B (ouClock c s) z) by funext z;ring,ord t s le,ouCov,abs_of_nonneg (sub_nonneg.mpr le)]
    simp only [ouGain,ouClock,←exp_add];congr 1;ring

theorem ou_cov_le_stationary (s t:ℝ):ouCov s t≤stationary s t:=by
  let v:=(s-t)/2
  have E:cosh v≤exp |v|:=by rw [cosh_eq];linarith only [exp_le_exp.mpr (le_abs_self v),exp_le_exp.mpr (neg_le_abs v)]
  change exp (-|s-t|/2)≤(cosh v)⁻¹
  rw [show -|s-t|/2= -|v| by simp [v,abs_div];ring,exp_neg]
  exact inv_anti₀ (cosh_pos _) E

theorem exterior_ou_cap (F:FBM.{0} (1/2))(L:PathLaw stationary):
  ∃p:ℝ,0<p ∧ ∀{ι:Type}[Countable ι](c:ℝ)(t:ι→ℝ),(∀i,t i≤c)→
    p≤L.μ.real {z|∀i,exteriorWeight c (t i)*L.X (t i) z≤exteriorWall c (t i)}:=by
  refine ⟨KiwiLean.P4a.survivalProb F 1,KiwiLean.P4a.unit_survival_pos F,?_⟩
  intro ι ci c t bound
  let σ:=exteriorWeight c
  let b:=fun i=>exteriorWall c (t i)/σ (t i)
  have sig(t:ℝ):0<σ t:=exp_pos _
  have g:IsGaussianProcess (ouRead F c) F.μ:=(F.gaussian.comp_right (ouClock c)).smul (ouGain c)
  have ce(t:ℝ):(∫z,ouRead F c t z ∂F.μ)=0:=by simp [ouRead,integral_const_mul,F.centered]
  have target:{z|∀i,σ (t i)*L.X (t i) z≤exteriorWall c (t i)}={z|∀i,L.X (t i) z≤b i}:=by
    ext z;apply forall_congr';intro i
    exact (le_div_iff₀' (sig _)).symm
  rw [target]
  apply ge_of_tendsto (finite_test_limit (μ:=L.μ) (fun i=>L.meas (t i)) b)
  apply Eventually.of_forall
  intro S
  let u:=fun j:S=>t j
  have A:=centered_grid g ce (ou_gram_fin F c) u
  have cmp:=slepian_barrier A (L.grid u) (fun i=>by simp [ouCov,stationary])
    (fun i j=>ou_cov_le_stationary _ _) (fun i:S=>b i)
  have mg:AEMeasurable (fun z i=>ouRead F c (u i) z) F.μ:=(gaussian_grid g u).aemeasurable
  rw [←orthant_law mg,←orthant_law (gaussian_grid L.gaussian u).aemeasurable] at cmp
  apply (measureReal_mono (s₁:={z|∀u∈Icc (0:ℝ) 1,F.B u z≤1}) (s₂:={z|∀i:S,ouRead F c (u i) z≤b i}) ?_ (measure_ne_top F.μ _)).trans cmp
  intro z hz i
  have x:=hz (ouClock c (u i)) ⟨(exp_pos _).le,exp_le_one_iff.mpr (sub_nonpos.mpr (bound _))⟩
  have ur:ouRead F c (u i) z≤ouGain c (u i):=by
    exact (mul_le_mul_of_nonneg_left x (exp_pos _).le).trans_eq (mul_one _)
  apply (le_div_iff₀' (sig _)).2
  apply (mul_le_mul_of_nonneg_left ur (sig _).le).trans
  change exp (-exp (c-u i))*exp (-(u i-c)/2)≤exp ((u i-c)/2)
  rw [←exp_add]
  apply exp_le_exp.mpr
  linarith only [add_one_le_exp (c-u i)]

#print axioms ou_gram_fin
#print axioms exterior_ou_cap
end KiwiLean.R033
