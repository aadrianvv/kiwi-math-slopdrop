import KiwiLean.R033.EndpointCap
import Mathlib.Algebra.Order.Field.GeomSum

/-! A genuinely uniform finite-degree estimate for the chance that the original
polynomial dips below zero on its endpoint cap. Uses only variance and the mass
of the endpoint, not Gaussianity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal ProbabilityTheory
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {a:ℕ→Ω→ℝ}

theorem capError_nonneg (n:ℕ) {r:ℝ} (hr:0≤r) (u:ℕ→ℝ):0≤capError n r u :=
  sum_nonneg fun _ _=>mul_nonneg (pow_nonneg hr _) (abs_nonneg _)

private theorem absJet_int (n k:ℕ) (H:∀j,MemLp (a j) 2 μ):
    Integrable (fun ω=>|endpointJet n k (fun j=>a j ω)|) μ := by
  have HJ:MemLp (fun ω=>endpointJet n k (fun j=>a j ω)) 2 μ:=
    memLp_finsetSum _ (fun j _=>(H j).const_mul _)
  simpa only [Real.norm_eq_abs] using (HJ.integrable (by norm_num)).norm

theorem capError_integrable (n:ℕ) (r:ℝ) (H:∀j,MemLp (a j) 2 μ) :
    Integrable (fun ω=>capError n r (fun j=>a j ω)) μ :=
  integrable_finsetSum _ fun k _=>(absJet_int n (k+1) H).const_mul _

theorem capError_mean (n:ℕ) {r:ℝ} (hr:0≤r) (hc:r*n<1)
    (ind:iIndepFun a μ) (H:∀j,MemLp (a j) 2 μ) (M:∀j,μ[a j]=0) (V:∀j,Var[a j;μ]=1) :
    (∫ω, capError n r (fun j=>a j ω) ∂μ) ≤ sqrt (n+1)*(r*n)/(1-r*n) := by
  unfold capError
  rw [integral_finsetSum _ (fun k _=>(absJet_int n (k+1) H).const_mul _)]
  simp_rw [integral_const_mul]
  let z:ℝ:=r*n
  have hz:0≤z:=mul_nonneg hr (by positivity)
  have rg:∑ k ∈ range n, z^(k+1) = z*(∑ k ∈ range n, z^k) := by
    simp only [Finset.mul_sum,pow_succ']
  calc _ ≤ ∑ k∈range n, r^(k+1)*(sqrt (n+1)*(n:ℝ)^(k+1)) := by
          apply sum_le_sum;intro k hk
          exact mul_le_mul_of_nonneg_left (endpointJet_abs_mean n (k+1) ind H M V) (pow_nonneg hr _)
       _ = sqrt (n+1) * (∑k∈range n, z^(k+1)) := by
          rw [Finset.mul_sum];apply sum_congr rfl;intro k hk
          dsimp [z];rw [mul_pow];ring
       _ ≤ sqrt (n+1) * z / (1-z) := by
          rw [rg,div_eq_mul_inv]
          have J : ∑ k ∈ range n, z^k ≤ (1-z)⁻¹ := by
            rw [← one_div, le_div_iff₀ (sub_pos.mpr hc), geom_sum_mul_neg]
            linarith [pow_nonneg hz n]
          calc _ ≤ sqrt (n+1)*(z*(1-z)⁻¹) :=
                   mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left J hz) (sqrt_nonneg _)
               _ = _ := by ring

def positiveCap (n:ℕ) (r:ℝ) (a:ℕ→Ω→ℝ):Set Ω :=
  {ω| ∀ x∈Icc (1-r) (1+r), 0<(kac (n+1) (fun j=>a j ω)).eval x}

theorem endpoint_probability_transfer (n:ℕ) {r b:ℝ} (hr:0≤r) (hc:r*n<1) (hb:0<b)
    (ind:iIndepFun a μ) (H:∀j,MemLp (a j) 2 μ) (M:∀j,μ[a j]=0) (V:∀j,Var[a j;μ]=1) :
    μ.real {ω | b*sqrt (n+1) < (kac (n+1) (fun j=>a j ω)).eval 1} -
      (r*n)/(b*(1-r*n)) ≤ μ.real (positiveCap n r a) := by
  let s:=sqrt ((n:ℝ)+1)
  have hs:0<s:=sqrt_pos_of_pos (by positivity)
  let Y:Ω→ℝ:=fun ω=>capError n r (fun j=>a j ω)
  let E:Set Ω:={ω|b*s<(kac (n+1) (fun j=>a j ω)).eval 1}
  let B:Set Ω:={ω|b*s≤Y ω}
  have I:E⊆positiveCap n r a ∪ B:=by
    intro ω he; by_cases h:ω∈B
    · exact Or.inr h
    · left; intro x hx
      have hy:Y ω<b*s:=lt_of_not_ge h
      have he':b*s<(kac (n+1) (fun j=>a j ω)).eval 1:=he
      have d:|x-1|≤r:=abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have osc:=kac_endpoint_oscillation n (fun j=>a j ω) d
      rw [show 1+(x-1)=x by ring] at osc
      change |_-_|≤Y ω at osc
      linarith [(abs_le.mp osc).1]
  have mm: μ.real E ≤ μ.real (positiveCap n r a)+μ.real B :=
    (measureReal_mono I).trans (measureReal_union_le _ _)
  have mk:=mul_meas_ge_le_integral_of_nonneg (f:=Y)
    (ae_of_all _ fun ω=>capError_nonneg n hr _) (capError_integrable n r H) (b*s)
  have m' : b*s*μ.real B ≤ s*(r*n)/(1-r*n) := mk.trans (capError_mean n hr hc ind H M V)
  have bd:μ.real B ≤ (r*n)/(b*(1-r*n)) := by
    apply (le_div_iff₀ (mul_pos hb (sub_pos.mpr hc))).2
    have m'':= (le_div_iff₀ (sub_pos.mpr hc)).1 m'
    apply le_of_mul_le_mul_left (a:=s) _ hs
    nlinarith only [m'']
  change μ.real E - _ ≤ _
  linarith

#print axioms capError_mean
#print axioms endpoint_probability_transfer
end KiwiLean.R033

