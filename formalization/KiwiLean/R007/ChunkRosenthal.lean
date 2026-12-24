import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Prod
/-! An elementary Rosenthal estimate for heterogeneous centered letters.
After scaling, the sum of variances and the sum of pth moments each
cost at most one. A scalar binomial remainder and an exponential
telescope avoid importing a martingale moment inequality. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Moments
open MeasureTheory ProbabilityTheory Finset Real

theorem lower_power (x:ℝ) {k p:ℕ} (H:k≤p):|x|^k≤1+|x|^p := by
  cases le_total |x| 1 with
  | inl a=>exact (pow_le_one₀ (abs_nonneg x) a).trans (by linarith only [pow_nonneg (abs_nonneg x) p])
  | inr a=>exact (pow_le_pow_right₀ a H).trans (by linarith)

theorem intermediate_power (y:ℝ) {k p:ℕ} (L:2≤k) (H:k≤p):|y|^k≤y^2+|y|^p := by
  cases le_total |y| 1 with
  | inl a=>
      have B:=pow_le_pow_of_le_one (abs_nonneg y) a L
      rw [sq_abs] at B
      exact B.trans (by linarith only [pow_nonneg (abs_nonneg y) p])
  | inr a=>exact (pow_le_pow_right₀ a H).trans (by linarith [sq_nonneg y])

/-- The linear term is retained with its sign; it integrates to zero
for a centered independent new letter. -/
theorem signed_binomial_upper (x y:ℝ) (p:ℕ) (hp:2≤p):
    (x+y)^p≤x^p+(p:ℝ)*x^(p-1)*y+
      2^p*((1+|x|^p)*(y^2+|y|^p)) := by
  let B:=(1+|x|^p)*(y^2+|y|^p)
  have BP:0≤B:=by dsimp [B];positivity
  have E:(∑j∈range (p+1),(p.choose j:ℝ))=2^p:=by exact_mod_cast Nat.sum_range_choose p
  have J:(1:ℕ)∈range (p+1):=by simp;omega
  rw [add_comm x y,add_pow]
  calc
    _ ≤ ∑j∈range (p+1),((if j=0 then x^p else 0)+(if j=1 then (p:ℝ)*x^(p-1)*y else 0)+(p.choose j:ℝ)*B) := by
      apply sum_le_sum;intro j hj
      by_cases Z:j=0
      · subst j;simp [BP]
      by_cases Z1:j=1
      · subst j
        simp only [one_ne_zero,↓reduceIte,zero_add,pow_one,Nat.choose_one_right]
        have Q:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) BP
        nlinarith only [Q]
      have ht:2≤j:=by omega
      have jt:j≤p:=by simpa using mem_range.mp hj
      simp only [Z,Z1,↓reduceIte,zero_add]
      calc
        _ ≤ |y^j*x^(p-j)*(p.choose j:ℝ)| := le_abs_self _
        _ = (p.choose j:ℝ)*(|x|^(p-j)*|y|^j) := by simp only [abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (p.choose j))];ring
        _ ≤ (p.choose j:ℝ)*B := by
            gcongr
            dsimp [B]
            exact mul_le_mul (lower_power x (Nat.sub_le _ _)) (intermediate_power y ht jt)
              (pow_nonneg (abs_nonneg _) _) (by positivity)
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,←sum_mul,E]
      simp [J,B]

def moment (μ:Measure ℝ) (p:ℕ):ℝ:=∫x,|x|^p ∂μ
theorem moment_nonneg (μ:Measure ℝ) (p:ℕ):0≤moment μ p:=integral_nonneg (fun _=>by positivity)

theorem subordinate (μ:Measure ℝ) [IsProbabilityMeasure μ] {p k:ℕ} (h:k≤p)
    (I:Integrable (fun x:ℝ=>|x|^p) μ):Integrable (fun x:ℝ=>x^k) μ :=
  Integrable.mono' ((integrable_const 1).add I) (by fun_prop)
    (ae_of_all _ fun x=>by change ‖x^k‖≤1+|x|^p;simpa only [Real.norm_eq_abs,abs_pow] using lower_power x h)

theorem moment_one_step (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p:ℕ) (hp:2≤p) (even:Even p)
    (I:Integrable (fun x:ℝ=>|x|^p) μ) (H:Integrable (fun x:ℝ=>|x|^p) ν)
    (mean:(∫y,y ∂ν)=0):
    1+∫z:ℝ×ℝ,|z.1+z.2|^p ∂μ.prod ν ≤
      (1+moment μ p)*(1+2^p*(moment ν 2+moment ν p)) := by
  let A:=fun x:ℝ=>x^p
  let C:=fun x:ℝ=>(p:ℝ)*x^(p-1)
  let D:=fun x:ℝ=>1+|x|^p
  let G:=fun y:ℝ=>y^2+|y|^p
  have ia:Integrable A μ:=subordinate μ (le_refl p) I
  have ic:Integrable C μ:=(subordinate μ (Nat.sub_le p 1) I).const_mul _
  have iy:Integrable (fun y:ℝ=>y) ν:=by simpa using subordinate ν (show 1≤p by omega) H
  have ip:Integrable (fun z:ℝ×ℝ=>A z.1) (μ.prod ν):=
    measurePreserving_fst.integrable_comp_of_integrable ia
  have iq:Integrable (fun z:ℝ×ℝ=>C z.1*z.2) (μ.prod ν):=ic.mul_prod iy
  have ir:Integrable (fun z:ℝ×ℝ=>D z.1*G z.2) (μ.prod ν):=
    ((integrable_const 1).add I).mul_prod ((subordinate ν hp H).add H)
  have M:(∫z:ℝ×ℝ,|z.1+z.2|^p ∂μ.prod ν) ≤
      ∫z:ℝ×ℝ,A z.1+C z.1*z.2+2^p*(D z.1*G z.2) ∂μ.prod ν:=by
    apply integral_mono_of_nonneg (ae_of_all _ fun _=>by positivity) ((ip.add iq).add (ir.const_mul _))
    exact ae_of_all _ fun z=>by change |z.1+z.2|^p ≤ A z.1+C z.1*z.2+2^p*(D z.1*G z.2);rw [even.pow_abs];exact signed_binomial_upper z.1 z.2 p hp
  have HA:(∫z:ℝ×ℝ,A z.1 ∂μ.prod ν)=moment μ p:=by
    rw [integral_fun_fst,probReal_univ,one_smul]
    simp only [moment,A,even.pow_abs]
  have B:(∫z:ℝ×ℝ,C z.1*z.2 ∂μ.prod ν)=0:=by
    rw [integral_prod_mul C (fun y:ℝ=>y),mean,mul_zero]
  have Y:(∫y,G y ∂ν)=moment ν 2+moment ν p:=by
    simp only [G,integral_add (subordinate ν hp H) H,moment,sq_abs]
  have X:(∫x,D x ∂μ)=1+moment μ p:=by simp [D,moment,integral_add (integrable_const 1) I]
  have ipq:Integrable (fun z:ℝ×ℝ=>A z.1+C z.1*z.2) (μ.prod ν):=ip.add iq
  have irest:Integrable (fun z:ℝ×ℝ=>(2:ℝ)^p*(D z.1*G z.2)) (μ.prod ν):=ir.const_mul _
  rw [integral_add ipq irest,integral_add ip iq,integral_const_mul,
    integral_prod_mul D G,HA,B,X,Y] at M
  linarith only [M]

/-- Numerical suffix for any independent finite row to which the
one-letter inequality was applied after common normalization. -/
theorem moment_telescope (A b:ℕ→ℝ) (K:ℝ) (hk:0≤K) (hb:∀i,0≤b i)
    (base:A 0=0) (step:∀i,1+A (i+1)≤(1+A i)*(1+K*b i)) (n:ℕ):
    1+A n≤Real.exp (K*∑i∈range n,b i) := by
  induction n with
  | zero=>simp [base]
  | succ n ih=>
    rw [sum_range_succ,mul_add,Real.exp_add]
    refine (step n).trans ((mul_le_mul_of_nonneg_right ih (add_nonneg zero_le_one (mul_nonneg hk (hb n)))).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith only [Real.add_one_le_exp (K*b n)]
#print axioms signed_binomial_upper
#print axioms moment_one_step
#print axioms moment_telescope
end KiwiLean.R007.Moments
