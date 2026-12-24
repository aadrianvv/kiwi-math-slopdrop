import KiwiLean.R033.FiniteKacComparison
import KiwiLean.R033.GaussianReadout
import KiwiLean.R033.PathLaw
import KiwiLean.P4b.ShiftBarrier
import KiwiLean.P4b.GridPersistence
import KiwiLean.P4b.OrthantEnergy

/-! The finite Kac polynomial with actual iid normal coefficients dominates
the continuous stationary reference on every compact hyperbolic chart. The
assertion is a probability inequality, not just a covariance calculation.
No all-polynomial sign, non-Gaussian prefactor or persistence exponent is
assumed or claimed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P4b KiwiLean.P4b.Gauss Real
open scoped ENNReal ProbabilityTheory Topology
variable {Ω : Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {a : ℕ → Ω → ℝ}
def polynomialPath (d:ℕ) (ma:∀i,Measurable (a i)) (ind:iIndepFun a μ)
    (G:∀i,HasGaussianLaw (a i) μ) (M:∀i,μ[a i]=0) (V:∀i,Var[a i;μ]=1) :
    PathLaw (finiteK d) where
  Ω:=Ω
  μ:=μ
  X:=observe a d
  meas:=by intro t; unfold observe; fun_prop
  cont:=by
    intro ω;unfold observe weight amplitude arg
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    fun_prop (disch:=first | exact fun _=>(Real.cosh_pos _).ne' | positivity)
  gaussian:=finite_gaussian_readout ind G d
  mean:=by
    intro t;unfold observe
    rw [integral_finsetSum _ (fun i _=>((G i).memLp_two.const_mul (weight t i)).integrable (by norm_num))]
    simp_rw [integral_const_mul,M,mul_zero,Finset.sum_const_zero]
  covar:=kac_covariance ind (fun i=>(G i).memLp_two) V d

theorem finite_kac_dominates {d:ℕ} (hd:0<d) (L:PathLaw stationary)
    (Q:PathLaw (finiteK d)) {ι:Type} [Fintype ι] (t:ι→ℝ) (c:ι→ℝ) (hc:∀i,0≤c i) :
    Orthant (fun ω i=>L.X (t i) ω) L.μ c ≤ Orthant (fun ω i=>Q.X (t i) ω) Q.μ c := by
  let σ:=finiteSD d
  let S:=fun ω i=>σ (t i)*L.X (t i) ω
  let Y:=fun ω i=>Q.X (t i) ω
  have p:=slepian_barrier (L.scaled σ t) (Q.grid t)
    (fun i=>by rw [finiteK_diag _ hd];simp [σ,stationary,sq]) (fun i j=>finiteK_corr_ge _ _ hd) c
  have mS:AEMeasurable S L.μ:=Measurable.aemeasurable (Measurable.of_eval fun i=>(L.meas _).const_mul _)
  have mV:AEMeasurable Y Q.μ:=(gaussian_grid Q.gaussian t).aemeasurable
  rw [←orthant_law mS,←orthant_law mV] at p
  refine le_trans (measureReal_mono ?_) p
  intro ω h i
  exact (mul_le_mul_of_nonneg_left (h i) (finiteSD_pos _ hd).le).trans
    (mul_le_of_le_one_left (hc i) (finiteSD_le_one _ hd))

theorem actual_polynomial_persistence {d:ℕ} (hd:0<d) (ma:∀i,Measurable (a i))
    (ind:iIndepFun a μ) (G:∀i,HasGaussianLaw (a i) μ) (M:∀i,μ[a i]=0)
    (V:∀i,Var[a i;μ]=1) (L:PathLaw stationary) {T:ℝ} (ht:0≤T) :
    survival L.samples L.μ T ≤ μ.real {ω | ∀ t ∈ Icc 0 T,
      (kac d (fun i=>a i ω)).eval (arg t) ≤ 0} := by
  let Q:= polynomialPath d ma ind G M V
  have grid (s:Finset ℝ) : gridProb L.samples L.μ s ≤ gridProb Q.samples Q.μ s :=
    finite_kac_dominates hd L Q (fun i:↥s=>(i:ℝ)) 0 (fun _=>le_rfl)
  have h:=survival_le_of_grid (X:=L.samples) (Y:=Q.samples) ht (show (0:ℝ)≤1 by norm_num)
    L.meas (ae_of_all _ L.cont) Q.meas (ae_of_all _ Q.cont)
    (fun s _=>by simpa only [Real.rpow_one] using grid s)
  rw [Real.rpow_one] at h
  convert h using 1
  apply congrArg μ.real
  ext ω
  change (∀ t ∈ Icc 0 T, _ ≤ _) ↔ ∀ t ∈ Icc 0 T, observe a d t ω ≤ 0
  constructor
  · intro w t ht
    rw [observe_kac]
    exact mul_nonpos_of_nonneg_of_nonpos (amplitude_pos t).le (w t ht)
  · intro w t ht
    have u:=w t ht
    rw [observe_kac] at u
    exact le_of_not_gt (fun g=>(not_lt_of_ge u) (mul_pos (amplitude_pos t) g))

#print axioms actual_polynomial_persistence
end KiwiLean.R033

