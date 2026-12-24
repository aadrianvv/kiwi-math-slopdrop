import KiwiLean.R033.GaussianReadout
import KiwiLean.R033.FourCharts

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal ProbabilityTheory
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} {a:ℕ→Ω→ℝ}
structure NormalCoeffs (a:ℕ→Ω→ℝ) (μ:Measure Ω) : Prop where
  meas:∀i,Measurable (a i)
  indep:iIndepFun a μ
  gauss:∀i,HasGaussianLaw (a i) μ
  centered:∀i,μ[a i]=0
  unitVar:∀i,Var[a i;μ]=1

theorem NormalCoeffs.ident (h:NormalCoeffs a μ) (i:ℕ):IdentDistrib (a i) (a 0) μ μ:=by
  refine ⟨(h.meas _).aemeasurable,(h.meas _).aemeasurable,?_⟩
  rw [(h.gauss _).map_eq_gaussianReal,(h.gauss _).map_eq_gaussianReal,h.centered,h.centered,h.unitVar,h.unitVar]

def revIndex (n j:ℕ):ℕ:=if j≤n then n-j else j
theorem revIndex_injective (n:ℕ):Function.Injective (revIndex n):=by
  intro i j h
  unfold revIndex at h
  split_ifs at h <;> omega

def signedReindex (a:ℕ→Ω→ℝ) (k:ℕ→ℕ) (s:ℕ→ℝ) (i:ℕ) (ω:Ω):ℝ:=s i*a (k i) ω

theorem NormalCoeffs.transform (h:NormalCoeffs a μ) {k:ℕ→ℕ} (hk:Function.Injective k)
    (s:ℕ→ℝ) (hs:∀j,(s j)^2=1):NormalCoeffs (signedReindex a k s) μ := by
  refine ⟨fun i=>measurable_const.mul (h.meas _),(h.indep.precomp hk).comp (fun i x=>s i*x)
    (fun _=>measurable_const.mul measurable_id),fun i=>(h.gauss (k i)).fun_smul _,?_,?_⟩
  · intro j;change (∫ω,s j*a (k j) ω ∂μ)=0;rw [integral_const_mul,h.centered,mul_zero]
  · intro j;change Var[fun ω=>s j*a (k j) ω;μ]=1;rw [variance_const_mul,h.unitVar,mul_one,hs]

theorem signed_eval (u:ℕ→ℝ) (d:ℕ) (e x:ℝ):
    (kac d (fun i=>e^i*u i)).eval x=(kac d u).eval (e*x):=by
  rw [kac_eval,kac_eval];apply sum_congr rfl;intro i hi;rw [mul_pow];ring

theorem rev_eval_eq (u:ℕ→ℝ) (n:ℕ) (z:ℝ):
    (kac (n+1) (fun i=>u (revIndex n i))).eval z=(printedReverse n u).eval z := by
  rw [printedReverse,kac_eval,kac_eval];apply sum_congr rfl;intro i hi
  rw [revIndex,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]


#print axioms NormalCoeffs.transform
end KiwiLean.R033
