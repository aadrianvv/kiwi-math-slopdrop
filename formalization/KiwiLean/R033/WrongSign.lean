import KiwiLean.R033.IIDCovariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Real
/-! An actual sign of the real polynomial, not a surrogate covariance test:
for positive mean, global negativity is negligible at every power smaller
than one (in particular the noncentered persistence exponent 3/8). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def negativeAt (a:ℕ→Ω→ℝ) (d:ℕ) : Set Ω := {ω| ∀x:ℝ,(kac d (fun i=>a i ω)).eval x<0}

theorem negative_sign_probability {a:ℕ→Ω→ℝ} {m:ℝ} (hm:0<m) (ma:∀i,μ[a i]=m)
    (indep:iIndepFun a μ) (L:∀i,MemLp (a i) 2 μ) (unitVar:∀i,Var[a i;μ]=1)
    (d:ℕ) (hd:0<d) :
    μ.real (negativeAt a d) ≤ 1 / ((d:ℝ)*m^2) := by
  let S:Ω→ℝ:=∑i∈range d,a i
  have E:μ[S]=(d:ℝ)*m:=by
    simp only [S,Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _=>(L i).integrable (by norm_num))]
    simp [ma]
  have V:Var[S;μ]=(d:ℝ):=by
    rw [show Var[S;μ]=_ from IndepFun.variance_sum
      (fun i (_:i∈range d)=>L i) (by intro i hi j hj h;exact indep.indepFun h)]
    simp [unitVar]
  have F:MemLp S 2 μ:=memLp_finsetSum' _ fun i _=>L i
  have D:0<(d:ℝ):=by exact_mod_cast hd
  have cpos:0<(d:ℝ)*m:=mul_pos D hm
  have inc : negativeAt a d ⊆ {ω | (d:ℝ)*m ≤ |S ω-μ[S]|} := by
    intro ω bad
    have B:S ω<0:=by simpa only [kac_eval,one_pow,mul_one,S,Finset.sum_apply] using bad 1
    change (d:ℝ)*m ≤ |S ω-μ[S]|
    rw [E,abs_of_nonpos (by linarith)]
    linarith
  have t:=ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono inc).trans (meas_ge_le_variance_div_sq F cpos))
  rw [V,ENNReal.toReal_ofReal (by positivity)] at t
  calc μ.real (negativeAt a d) ≤ (d:ℝ)/((d:ℝ)*m)^2 := t
    _ = _ := by field_simp

theorem negative_sign_scaled {a:ℕ→Ω→ℝ} {m:ℝ} (hm:0<m) (ma:∀i,μ[a i]=m)
    (indep:iIndepFun a μ) (L:∀i,MemLp (a i) 2 μ) (unitVar:∀i,Var[a i;μ]=1)
    {β:ℝ} (hβ:β<1) :
    Tendsto (fun d:ℕ=>(d:ℝ)^β*μ.real (negativeAt a d)) atTop (𝓝 0) := by
  have hlim:Tendsto (fun d:ℕ=>(d:ℝ)^(β-1)/m^2) atTop (𝓝 0):=by
    have h:= (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def,neg_sub] using h.div_const (m^2)
  apply squeeze_zero' (Eventually.of_forall fun _=>by positivity) _ hlim
  filter_upwards [eventually_gt_atTop 0] with d hd
  have pd:0<(d:ℝ):=by exact_mod_cast hd
  calc (d:ℝ)^β*μ.real (negativeAt a d) ≤ (d:ℝ)^β*(1/((d:ℝ)*m^2)) :=
      mul_le_mul_of_nonneg_left (negative_sign_probability hm ma indep L unitVar d hd) (Real.rpow_nonneg pd.le _)
    _ = _ := by rw [Real.rpow_sub_one pd.ne'];ring
#print axioms negative_sign_probability
#print axioms negative_sign_scaled
end KiwiLean.R033
