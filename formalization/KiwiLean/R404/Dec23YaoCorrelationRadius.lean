import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-! Exact infimum convention for Yao's critical-four-arm definition of L(p),
including the paper's 1/2 fallback on the empty set. A positive critical
square four-arm lower bounds its length with NO monotonicity of R²π4(R),
attainment of its infimum, or Kesten characteristic product. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Yao
open Set Filter Real
open scoped Topology Classical

def thresholdRadii (P:ℝ→ℝ)(δ:ℝ):Set ℝ:={R|1≤R ∧ 1/δ≤R^2*P R}
def correlationLength (P:ℝ→ℝ)(δ:ℝ):ℝ:=
  if (thresholdRadii P δ).Nonempty then sInf (thresholdRadii P δ) else 1/2

theorem correlation_length_upper (P:ℝ→ℝ){a:ℝ}(ap:0<a)
    (lower:∀ᶠ R:ℝ in atTop,a≤R^(5/4:ℝ)*P R):
    ∃A:ℝ,0<A ∧ ∀δ:ℝ,0<δ→δ≤1→1≤correlationLength P δ ∧
       correlationLength P δ≤A*δ^(-(4/3:ℝ)):=by
  obtain ⟨R₀,bound⟩:=eventually_atTop.mp lower
  let A:=max 1 (max R₀ ((1/a)^(4/3:ℝ)))
  have A1:1≤A:=le_max_left _ _
  have A0:0<A:=zero_lt_one.trans_le A1
  have RA:R₀≤A:=(le_max_left _ _).trans (le_max_right _ _)
  have tail:1/a≤A^(3/4:ℝ):=by
    have H:=Real.rpow_le_rpow (Real.rpow_nonneg (by positivity:0≤1/a) (4/3:ℝ))
      ((le_max_right R₀ ((1/a)^(4/3:ℝ))).trans (le_max_right 1 _)) (by norm_num:0≤(3/4:ℝ))
    rwa [←Real.rpow_mul (by positivity:0≤1/a),show (4/3:ℝ)*(3/4:ℝ)=1 by norm_num,Real.rpow_one] at H
  refine ⟨A,A0,?_⟩
  intro δ dp δ1
  let R:=A*δ^(-(4/3:ℝ))
  have p1:1≤δ^(-(4/3:ℝ)):=by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos dp δ1 (by norm_num:-(4/3:ℝ)≤0)
  have big:A≤R:=le_mul_of_one_le_right A0.le p1
  have rp:0<R:=A0.trans_le big
  have pow:R^(3/4:ℝ)=A^(3/4:ℝ)/δ:=by
    dsimp only [R]
    rw [Real.mul_rpow A0.le (Real.rpow_nonneg dp.le _),←Real.rpow_mul dp.le,
      show (-(4/3:ℝ))*(3/4:ℝ)= -1 by norm_num,Real.rpow_neg_one,div_eq_mul_inv (A^(3/4:ℝ)) δ]
  have low:1≤a*A^(3/4:ℝ):=by
    have H:1≤A^(3/4:ℝ)*a:=(div_le_iff₀ ap).mp tail
    simpa only [mul_comm] using H
  have hit:R∈thresholdRadii P δ:=by
    refine ⟨A1.trans big,?_⟩
    calc 1/δ≤(a*A^(3/4:ℝ))/δ:=div_le_div_of_nonneg_right low dp.le
         _ = R^(3/4:ℝ)*a:=by rw [pow];ring
         _ ≤ R^(3/4:ℝ)*(R^(5/4:ℝ)*P R):=mul_le_mul_of_nonneg_left (bound R (RA.trans big)) (Real.rpow_nonneg rp.le _)
         _ = R^2*P R:=by rw [←mul_assoc,←Real.rpow_add rp,show (3/4:ℝ)+5/4=2 by norm_num,Real.rpow_two]
  have non:(thresholdRadii P δ).Nonempty:=⟨R,hit⟩
  rw [correlationLength,ite_eq_left non]
  have lb:∀x∈thresholdRadii P δ,(1:ℝ)≤x:=fun _ h=>h.1
  exact ⟨le_csInf non lb,csInf_le ⟨1,lb⟩ hit⟩

#print axioms correlation_length_upper
end KiwiLean.R404.Triangular.Yao
end
