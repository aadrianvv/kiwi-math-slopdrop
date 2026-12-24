import KiwiLean.R033.IIDCovariance
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! A finite endpoint oscillation envelope from Taylor coefficients of the
actual random polynomial at one. Its mean is uniform after dividing by
sqrt(number of coefficients); no Gaussian approximation or bounded density
is used. The envelope controls the entire boundary layer simultaneously. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory

def endpointJet (n k:ℕ) (u:ℕ→ℝ) : ℝ :=
  ∑ j ∈ range (n+1), (j.choose k:ℝ)*u j

def capError (n:ℕ) (r:ℝ) (u:ℕ→ℝ) : ℝ :=
  ∑ k ∈ range n, r^(k+1)*|endpointJet n (k+1) u|

private theorem finiteBinomial (h:ℝ) (j n:ℕ) (hj:j≤n) :
    (1+h)^j = ∑ k ∈ range (n+1), (j.choose k:ℝ)*h^k := by
  calc (1+h)^j = ∑ k ∈ range (j+1), (j.choose k:ℝ)*h^k := by
         simpa [add_comm, mul_comm] using add_pow h (1:ℝ) j
       _ = _ := sum_subset (range_mono (Nat.succ_le_succ hj)) (by
         intro i _ hi
         have hji : j < i := by
           simp only [mem_range,not_lt] at hi
           omega
         simp [Nat.choose_eq_zero_of_lt hji])

theorem kac_endpointTaylor (n:ℕ) (u:ℕ→ℝ) (h:ℝ) :
    (kac (n+1) u).eval (1+h) =
      ∑ k ∈ range (n+1), endpointJet n k u * h^k := by
  rw [kac_eval]
  calc _ = ∑ j ∈ range (n+1), ∑ k ∈ range (n+1), (j.choose k:ℝ)*u j*h^k := by
          apply sum_congr rfl
          intro j hj
          rw [finiteBinomial h j n (Nat.le_of_lt_succ (mem_range.mp hj)),mul_sum]
          apply sum_congr rfl;intro k hk;ring
       _ = _ := by rw [sum_comm];simp only [endpointJet,Finset.sum_mul]

theorem kac_endpoint_oscillation (n:ℕ) (u:ℕ→ℝ) {h r:ℝ} (hr:|h|≤r) :
    |(kac (n+1) u).eval (1+h) - (kac (n+1) u).eval 1| ≤ capError n r u := by
  rw [kac_endpointTaylor, sum_range_succ',pow_zero,mul_one]
  have zero : endpointJet n 0 u=(kac (n+1) u).eval 1:=by simp [endpointJet,kac_eval]
  rw [zero,add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro k hk
  rw [abs_mul,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hr _) (abs_nonneg _)

variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {a:ℕ→Ω→ℝ}

omit [IsProbabilityMeasure μ] in
private theorem jet_variance (n k:ℕ) (ind:iIndepFun a μ) (H:∀j,MemLp (a j) 2 μ)
    (V:∀j,Var[a j;μ]=1) :
    Var[fun ω=>endpointJet n k (fun j=>a j ω);μ] = ∑ j∈range (n+1), (j.choose k:ℝ)^2 := by
  let c:ℕ→ℝ:=fun j=>(j.choose k:ℝ)
  let Y:ℕ→Ω→ℝ:=fun j ω=>c j*a j ω
  have E:(fun ω=>endpointJet n k (fun j=>a j ω))=∑j∈range (n+1),Y j:=by
    funext ω;simp only [endpointJet,Finset.sum_apply,Y,c]
  have iv:Pairwise (fun i j=>IndepFun (Y i) (Y j) μ):=by
    intro i j ij
    exact (ind.indepFun ij).comp ((measurable_const.mul measurable_id):Measurable (fun x:ℝ=>c i*x))
      ((measurable_const.mul measurable_id):Measurable (fun x:ℝ=>c j*x))
  rw [E,IndepFun.variance_sum (fun j (_:j∈range (n+1))=>(H j).const_mul _) (by
    intro i _ j _ ij;exact iv ij)]
  simp [c,variance_const_mul,V]

theorem endpointJet_abs_mean (n k:ℕ) (ind:iIndepFun a μ) (H:∀j,MemLp (a j) 2 μ)
    (M:∀j,μ[a j]=0) (V:∀j,Var[a j;μ]=1) :
    (∫ω, |endpointJet n k (fun j=>a j ω)| ∂μ) ≤ sqrt (n+1) * (n:ℝ)^k := by
  let Y:Ω→ℝ:=fun ω=>endpointJet n k (fun j=>a j ω)
  have HY:MemLp Y 2 μ:=memLp_finsetSum _ (fun j _=>(H j).const_mul _)
  have MY:μ[Y]=0:=by
    dsimp [Y,endpointJet]
    rw [integral_finsetSum _ (fun j _=>((H j).const_mul (j.choose k:ℝ)).integrable (by norm_num))]
    simp_rw [integral_const_mul,M,mul_zero,Finset.sum_const_zero]
  have B:Var[Y;μ] ≤ ((n:ℝ)+1)*((n:ℝ)^k)^2:=by
    change Var[fun ω=>endpointJet n k (fun j=>a j ω);μ] ≤ _
    rw [jet_variance n k ind H V]
    calc (∑j∈range (n+1), (j.choose k:ℝ)^2) ≤ ∑ _j∈range (n+1), ((n:ℝ)^k)^2 := by
           apply sum_le_sum;intro j hj
           have h:(j.choose k:ℝ)≤(n:ℝ)^k:=by
             exact_mod_cast ((Nat.choose_le_pow j k).trans (Nat.pow_le_pow_left (Nat.le_of_lt_succ (mem_range.mp hj)) k))
           exact pow_le_pow_left₀ (by positivity) h 2
         _ = _ := by simp
  have Habs:MemLp (fun ω=>|Y ω|) 2 μ:=by simpa only [Real.norm_eq_abs] using HY.norm
  have VF:=variance_eq_sub Habs
  have vy:=variance_of_integral_eq_zero HY.aemeasurable MY
  have A: (μ[fun ω=>|Y ω|])^2 ≤ Var[Y;μ]:=by
    have non:=variance_nonneg (fun ω=>|Y ω|) μ
    simp only [Pi.pow_apply,sq_abs] at VF
    linarith
  have F:(sqrt ((n:ℝ)+1)*(n:ℝ)^k)^2=((n:ℝ)+1)*((n:ℝ)^k)^2:=by rw [mul_pow,sq_sqrt (by positivity)]
  change (μ[fun ω=>|Y ω|]) ≤ _
  exact (sq_le_sq₀ (integral_nonneg (fun _=>abs_nonneg _)) (by positivity)).1 ((A.trans B).trans_eq F.symm)

#print axioms kac_endpoint_oscillation
#print axioms endpointJet_abs_mean
end KiwiLean.R033
