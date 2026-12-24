import KiwiLean.R007.GaussianManyBands
import KiwiLean.R007.ShellSupport
import KiwiLean.R007.ClippedGeometricBudget
/-! An arbitrary exponentially decaying adverse soft wall costs only O(D)
of the survival mass, uniformly in the length of the finite window, when
0≤D≤1. This is a relative estimate for the actual correlated field, not a
union bound on its unconditional one-point probabilities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem adverse_envelope_band {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law : ∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {η:ℝ} (hη:0<η) : ∃ K:ℝ,0≤K ∧ ∀{T D:ℝ},1≤T → D∈Icc 0 1 →
    ∀{ι:Type} [Countable ι] (t k:ι→ℝ), (∀i,t i∈Icc 0 T) → (∀i,0≤k i) →
    let A: Set Ω := {w | ∀i,J (interior T (t i)) w≤k i}
    P.real A-P.real {w|∀i,J (interior T (t i)) w≤k i-D*exp (-η*endDepth T (t i))} ≤ K*D*P.real A := by
  obtain ⟨p,hp,p1,H⟩:=shell_support law
  let c:ℝ:=-log p
  let q:=exp (-η)
  have hc:0≤c:=neg_nonneg.mpr (log_nonpos hp.le p1)
  have qp:0<q:=exp_pos _
  have qs:q<1:=exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)
  refine ⟨c/(1-q),div_nonneg hc (sub_nonneg.mpr qs.le),?_⟩
  intro T D hT hD ι _ t k ht hk
  let j:=fun i=>⌊endDepth T (t i)⌋₊
  let n:=⌊T⌋₊+1
  let e:=fun m:ℕ=>D*q^m
  have inside (i:ι) : j i<n := Nat.lt_succ_of_le (Nat.floor_mono (endDepth_mem (ht i)).2)
  have he (m:ℕ) : e m∈Icc 0 1 := ⟨mul_nonneg hD.1 (pow_nonneg qp.le _),
    (mul_le_of_le_one_right hD.1 (pow_le_one₀ qp.le qs.le)).trans hD.2⟩
  have env (i:ι):D*exp (-η*endDepth T (t i))≤e (j i) := by
    apply mul_le_mul_of_nonneg_left _ hD.1
    rw [←exp_nat_mul];apply exp_le_exp.mpr
    rw [mul_comm (j i:ℝ)]
    exact mul_le_mul_of_nonpos_left (Nat.floor_le (endDepth_mem (ht i)).1) (neg_nonpos.mpr hη.le)
  have G:=finite_block_lower_band (eval_process law (interior T)) (fun _=>eval_meas J _)
    (fun _=>eval_mean law _) (finite_covariance_nonnegative law T) t k j e n
    (fun i _=>hk i) (fun m _=>he m) hp p1
    (fun m _=>H hT (fun i:{i//j i=m}=>t i) m (fun i=>ht i) (fun i=>i.property))
  let B:= {w:Ω|∀i,J (interior T (t i)) w≤k i+if j i<n then -e (j i) else 0}
  let A:= {w:Ω|∀i,J (interior T (t i)) w≤k i}
  have sub:B⊆{w|∀i,J (interior T (t i)) w≤k i-D*exp (-η*endDepth T (t i))} := by
    intro w hw i
    have d:=hw i
    rw [ite_eq_left (inside i)] at d
    linarith only [d,env i]
  have sum : ∑m∈Finset.range n,e m≤D/(1-q) := by
    change ∑ m∈Finset.range n,D*q^m ≤ _
    rw [←Finset.mul_sum]
    have S:=geom_sum_Ico_le_of_lt_one (m:=0) (n:=n) qp.le qs
    simp only [Finset.Ico_zero_eq_range,pow_zero] at S
    exact (mul_le_mul_of_nonneg_left S hD.1).trans_eq (by ring)
  refine (sub_le_sub_left (measureReal_mono (μ:=P) sub) (P.real A)).trans (G.trans ?_)
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  exact (mul_le_mul_of_nonneg_left sum hc).trans_eq (by ring)
#print axioms adverse_envelope_band
end KiwiLean.R007.Gaussian
