import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
/-! Exact summation of all marked block configurations in the Kac
rare-event transfer. One exponential tilt handles the union over every
possible bad block jointly, uniformly in both the number of blocks and
the level cutoff. No probabilistic independence after conditioning. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset Real
def levelWeight {M:ℕ}(a s:ℝ):Option (Fin M)→ℝ
  | none=>1
  | some k=>a*s^k.val

theorem level_nonnegative {M:ℕ}{a s:ℝ}(a0:0≤a)(s0:0≤s)(x:Option (Fin M)):
    0≤levelWeight a s x:=by cases x <;>simp only [levelWeight] <;>positivity

theorem level_tilt {M:ℕ}(a s:ℝ)(x:Option (Fin M)):
    levelWeight a (s^2) x=levelWeight a s x*levelWeight 1 s x:=by
  cases x with
  | none=>simp [levelWeight]
  | some k=>simp only [levelWeight,one_mul];ring

theorem level_mass {M:ℕ}{a s:ℝ}(a0:0≤a)(s0:0≤s)(s1:s<1):
    ∑x:Option (Fin M),levelWeight a s x≤1+a/(1-s):=by
  have geo(n:ℕ):∑j∈range n,s^j≤1/(1-s):=by
    induction n with
    | zero=>simp only [range_zero,sum_empty];positivity
    | succ n ih=>
      rw [sum_range_succ',pow_zero]
      simp_rw [pow_succ']
      rw [←mul_sum]
      have g:=mul_le_mul_of_nonneg_left ih s0
      have e:s*(1/(1-s))+1=1/(1-s):=by field_simp [sub_ne_zero.mpr s1.ne'];ring
      linarith only [g,e]
  rw [Fintype.sum_option]
  simp only [levelWeight,←mul_sum,Fin.sum_univ_eq_sum_range (fun j=>s^j)]
  have g:=mul_le_mul_of_nonneg_left (geo M) a0
  simpa only [one_div,div_eq_mul_inv,one_mul] using add_le_add (le_refl (1:ℝ)) g

theorem level_configuration_bound {ι:Type*} [Fintype ι] [DecidableEq ι] (a:ι→ℝ)(a0:∀i,0≤a i)
    {s:ℝ}(s0:0≤s)(s1:s<1)(M K:ℕ):
    (∑v:ι→Option (Fin M),if ∃i k,v i=some k ∧ K≤k.val then ∏i,levelWeight (a i) (s^2) (v i) else 0)
     ≤s^K*exp (∑i,a i/(1-s)):=by
  classical
  have factor(v:ι→Option (Fin M)) (ev:∃i k,v i=some k ∧ K≤k.val):
      (∏i,levelWeight 1 s (v i)) ≤s^K:=by
    obtain ⟨i,k,e,b⟩:=ev
    have le(j:ι):levelWeight 1 s (v j)≤1:=by
      cases v j with
      | none=>exact le_rfl
      | some r=>simpa only [levelWeight,one_mul] using pow_le_one₀ s0 s1.le (n:=r.val)
    have rest:(∏j∈univ.erase i,levelWeight 1 s (v j))≤1:=
      prod_le_one₀ (fun j _=>level_nonnegative zero_le_one s0 (v j)) (fun j _=>le j)
    rw [←prod_erase_mul _ _ (mem_univ i),e]
    calc _ ≤ levelWeight 1 s (some k):=mul_le_of_le_one_left (level_nonnegative zero_le_one s0 _) rest
         _ ≤ _ :=by simpa only [levelWeight,one_mul] using pow_le_pow_of_le_one s0 s1.le b
  have term(v:ι→Option (Fin M)):
      (if ∃i k,v i=some k ∧ K≤k.val then ∏i,levelWeight (a i) (s^2) (v i) else 0)
      ≤s^K*∏i,levelWeight (a i) s (v i):=by
    split_ifs with h
    · simp_rw [level_tilt];rw [Finset.prod_mul_distrib,mul_comm (s^K)]
      exact mul_le_mul_of_nonneg_left (factor v h) (prod_nonneg (fun j _=>level_nonnegative (a0 j) s0 (v j)))
    · exact mul_nonneg (pow_nonneg s0 _) (prod_nonneg (fun j _=>level_nonnegative (a0 j) s0 (v j)))
  have total:(∑v:ι→Option (Fin M),∏i,levelWeight (a i) s (v i))≤exp (∑i,a i/(1-s)):=by
    rw [←Fintype.prod_sum,Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro i _;exact sum_nonneg (fun x _=>level_nonnegative (a0 i) s0 x)
    · intro i _;exact (level_mass (M:=M) (a0 i) s0 s1).trans (by simpa only [add_comm] using add_one_le_exp (a i/(1-s)))
  calc _ ≤ ∑v:ι→Option (Fin M),s^K*∏i,levelWeight (a i) s (v i):=sum_le_sum (fun v _=>term v)
       _ = s^K*(∑v:ι→Option (Fin M),∏i,levelWeight (a i) s (v i)):=by rw [mul_sum]
       _ ≤ _ :=mul_le_mul_of_nonneg_left total (pow_nonneg s0 _)
#print axioms level_configuration_bound
end KiwiLean.R033
