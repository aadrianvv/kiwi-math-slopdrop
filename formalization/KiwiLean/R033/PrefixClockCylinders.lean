import KiwiLean.R033.ReverseAbelWord
import KiwiLean.R033.DyadWordCut
/-! At the borderline scale of the prefix the new cylinder supplies a
linear-size deterministic margin. This includes the reciprocal argument
and allows arbitrary asymmetric centered coefficient laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem word_with_sign (k:ℕ)(v:ℕ→ℝ)(s x:ℝ):
    (kac k v).eval (s*x)=(kac k (fun j=>s^j*v j)).eval x:=by
  simp only [kac_eval,mul_pow]
  apply sum_congr rfl;intro j _;ring

theorem prefix_clock_powers {H:ℕ}(H0:0<H){x:ℝ}
    (xl:exp (-1/(H:ℝ))≤x)(xu:x≤exp (1/(H:ℝ))){j:ℕ}(jH:j≤H):
    exp (-1)≤x^j ∧ x^j≤exp 1:=by
  have H':0<(H:ℝ):=by exact_mod_cast H0
  have j':(j:ℝ)≤H:=by exact_mod_cast jH
  have L:=pow_le_pow_left₀ (exp_pos _).le xl j
  have U:=pow_le_pow_left₀ ((exp_pos _).le.trans xl) xu j
  rw [←Real.exp_nat_mul] at L U
  have LE: -1≤(j:ℝ)*(-1/(H:ℝ)):=by
    rw [←mul_div_assoc];apply (le_div_iff₀ H').2;linarith
  have UE:(j:ℝ)*(1/(H:ℝ))≤1:=by
    rw [←mul_div_assoc];apply (div_le_iff₀ H').2;linarith
  exact ⟨(exp_le_exp.mpr LE).trans L,U.trans (exp_le_exp.mpr UE)⟩

theorem clock_mass_lower {L:ℕ}(L0:0<L){s x:ℝ}(sg:s^2=1)
    (xl:exp (-1/((2*L:ℕ):ℝ))≤x)(xu:x≤exp (1/((2*L:ℕ):ℝ))):
    (L:ℝ)*exp (-1)≤evenMass L (s*x):=by
  calc _ = ∑_j∈range L,exp (-1):=by simp
       _ ≤ _ :=by
         apply sum_le_sum;intro j hj
         rw [mul_pow,sg,one_mul,←pow_mul]
         exact (prefix_clock_powers (by omega:0<2*L) xl xu (by have b:=mem_range.mp hj;omega:2*j≤2*L)).1

theorem signed_prefix_clock_cap {H:ℕ}(H0:0<H)(v:ℕ→ℝ)(s:ℝ){x:ℝ}
    (xl:exp (-1/(H:ℝ))≤x)(xu:x≤exp (1/(H:ℝ))):
    |(kac H v).eval (s*x)|≤2*exp 1*runAbs (fun j=>s^j*v j) H:=by
  let f:=fun j:ℕ=>s^j*v j
  rw [word_with_sign]
  by_cases small:x≤1
  · have bound:=finite_abel_cap f H (runAbs_nonneg f H) ((exp_pos _).le.trans xl) small
       (fun m hi=>pref_le_runAbs f hi)
    have one:(1:ℝ)≤2*exp 1:=by linarith only [Real.add_one_le_exp (1:ℝ)]
    exact bound.trans (le_mul_of_one_le_left (runAbs_nonneg ..) one)
  · exact bounded_increasing_word f (le_of_not_ge small) (prefix_clock_powers H0 xl xu (Nat.sub_le H 1)).2

theorem small_prefix_clock_advance {L:ℕ}(L0:0<L)(old fresh:ℕ→ℝ){s x κ:ℝ}(sg:s^2=1)
    (xl:exp (-1/((2*L:ℕ):ℝ))≤x)(xu:x≤exp (1/((2*L:ℕ):ℝ)))(cp:0≤κ)
    (word:(kac (2*L) fresh).eval (s*x)≤ -(κ*evenMass L (s*x)))
    (oldCap:2*exp 1*runAbs (fun j=>s^j*old j) (2*L)≤κ*((L:ℝ)*exp (-1))):
    (kac (2*L) fresh).eval (s*x)≤(kac (2*L) old).eval (s*x):=by
  have a:=signed_prefix_clock_cap (by omega:0<2*L) old s xl xu
  have b:=mul_le_mul_of_nonneg_left (clock_mass_lower L0 sg xl xu) cp
  linarith only [word,(abs_le.mp a).1,oldCap,b]

#print axioms clock_mass_lower
#print axioms signed_prefix_clock_cap
#print axioms small_prefix_clock_advance
end KiwiLean.R033
