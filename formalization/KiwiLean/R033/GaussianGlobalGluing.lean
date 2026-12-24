import KiwiLean.R033.GaussianReadout
import KiwiLean.R033.DegreeDrop
import KiwiLean.P4b.BarrierLimit
import Mathlib.Algebra.Order.Ring.GeomSum

/-! Gluing in the physical variable, *without* declaring the Kac charts
independent. For an even-degree centered Gaussian Kac polynomial, its
covariance is strictly positive on all of the real line, including between
points in different signs and on opposite sides of the reciprocal cut.
Actual sign probabilities on arbitrary pieces therefore multiply as a lower
bound for global root avoidance. This is not a prefactor asymptotic. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set KiwiLean.P4b.Gauss
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {a:ℕ→Ω→ℝ}

def physical (a:ℕ→Ω→ℝ) (d:ℕ) (x:ℝ) (ω:Ω):ℝ :=
  (kac d (fun i=>a i ω)).eval x

omit [MeasurableSpace Ω] in
theorem physical_sum (d:ℕ) (x:ℝ) (ω:Ω):
    physical a d x ω=∑i∈range d,x^i*a i ω := by
  simp only [physical,kac_eval,mul_comm]

omit [IsProbabilityMeasure μ] in
theorem physical_gaussian (ind:iIndepFun a μ) (H:∀i,HasGaussianLaw (a i) μ) (d:ℕ):
    IsGaussianProcess (physical a d) μ := by
  apply (iid_gaussian_process ind H).of_isGaussianProcess
  intro t
  let I:=range d
  let L:(I→ℝ)→L[ℝ]ℝ:=∑i:I, t^(i:ℕ) • ContinuousLinearMap.proj i
  refine ⟨I,L,?_⟩
  intro ω
  simp only [L,_root_.sum_apply,smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,Finset.restrict_def,
    physical_sum]
  exact (I.sum_attach (fun i=>t^i*a i ω)).symm

theorem physical_covariance (ind:iIndepFun a μ) (H:∀i,MemLp (a i) 2 μ)
    (V:∀i,Var[a i;μ]=1) (d:ℕ) (s t:ℝ) :
    cov[physical a d s,physical a d t;μ]=∑ i∈range d,(s*t)^i := by
  simp_rw [funext (physical_sum (a:=a) d s),funext (physical_sum (a:=a) d t)]
  rw [covariance_fun_sum_fun_sum' (fun i _=>(H i).const_mul (s^i))
    (fun j _=>(H j).const_mul (t^j))]
  simp_rw [covariance_const_mul_left,covariance_const_mul_right]
  apply sum_congr rfl;intro i hi
  rw [sum_eq_single i]
  · rw [covariance_self (H i).aemeasurable,V,mul_pow]; ring
  · intro j _ hj
    rw [(ind.indepFun hj.symm).covariance_eq_zero (H i) (H j)];ring
  · intro bad;exact (bad hi).elim

theorem gaussian_kac_block_gluing {d:ℕ} (od:Odd d) (ma:∀i,Measurable (a i)) (ind:iIndepFun a μ)
    (H:∀i,HasGaussianLaw (a i) μ) (M:∀i,μ[a i]=0) (V:∀i,Var[a i;μ]=1)
    {s t:Set ℝ} (hs:s.Nonempty) (ht:t.Nonempty) {b c:ℝ→ℝ} (hb:Continuous b) (hc:Continuous c) :
    μ.real (below (physical a d) s b)*μ.real (below (physical a d) t c) ≤
      μ.real (below (physical a d) s b ∩ below (physical a d) t c) := by
  apply continuous_blocks (physical_gaussian ind H d) _ _ _ _ hs ht hb hc
  · intro x
    rw [funext (physical_sum (a:=a) d x),
      integral_finsetSum _ (fun i _=>((H i).memLp_two.const_mul (x^i)).integrable (by norm_num))]
    simp_rw [integral_const_mul,M,mul_zero,Finset.sum_const_zero]
  · intro s t
    rw [physical_covariance ind (fun i=>(H i).memLp_two) V]
    exact (od.geom_sum_pos).le
  · intro t;rw [funext (physical_sum (a:=a) d t)];fun_prop
  · exact ae_of_all _ fun ω=>(kac d (fun i=>a i ω)).continuous

theorem gaussian_kac_global_from_cover {d:ℕ} (od:Odd d) (ma:∀i,Measurable (a i))
    (ind:iIndepFun a μ) (H:∀i,HasGaussianLaw (a i) μ) (M:∀i,μ[a i]=0) (V:∀i,Var[a i;μ]=1)
    {s t:Set ℝ} (hs:s.Nonempty) (ht:t.Nonempty) (cover:s∪t=univ) {b c:ℝ→ℝ}
    (hb:Continuous b) (hc:Continuous c) (bn:∀x∈s,b x<0) (cn:∀x∈t,c x<0) :
    μ.real (below (physical a d) s b)*μ.real (below (physical a d) t c) ≤
      μ.real {ω|Avoid (kac d (fun i=>a i ω))} := by
  apply (gaussian_kac_block_gluing od ma ind H M V hs ht hb hc).trans (measureReal_mono ?_)
  intro ω h x
  have hx:x∈s∪t:=cover.symm ▸ mem_univ x
  rcases hx with h1|h2
  · exact ((h.1 x h1).trans_lt (bn x h1)).ne
  · exact ((h.2 x h2).trans_lt (cn x h2)).ne

#print axioms physical_covariance
#print axioms gaussian_kac_global_from_cover
end KiwiLean.R033
