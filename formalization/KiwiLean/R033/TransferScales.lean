import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Genuine exponents for the original logarithmic energy. No artificial
finite 2+δ moment and no exact persistence exponent are necessary to
control all rare error groups. A rate strictly below one third suffices. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Filter Real Finset
theorem transfer_parameter_range {γ β:ℝ}(hg:3<γ)(hb:β<1/3):
    ∃p r ε:ℝ,1<p ∧ 0<r ∧ r<1 ∧ 0<ε ∧ 1<r*(γ-2*p) ∧ 6*(β+ε)<2*r:=by
  let p:ℝ:=(γ+1)/4
  have hp:1<p:=by dsimp only [p];linarith
  let d:ℝ:=γ-2*p
  have hd:1<d:=by dsimp only [d,p];linarith
  have pos:0<d:=by linarith
  have iv:1/d<1:=by apply (div_lt_iff₀ pos).mpr;linarith
  let w:=max (1/d) (3*β)
  have w1:w<1:=max_lt iv (by linarith)
  let r:ℝ:=(w+1)/2
  have wr:w<r:=by dsimp only [r];linarith
  have r1:r<1:=by dsimp only [r];linarith
  have ir:1/d<r:=lt_of_le_of_lt (le_max_left _ _) wr
  have br:3*β<r:=lt_of_le_of_lt (le_max_right _ _) wr
  let ε:ℝ:=(r/3-β)/2
  exact ⟨p,r,ε,hp,(one_div_pos.mpr pos).trans ir,r1,by dsimp only [ε];linarith,
    (div_lt_iff₀ pos).mp ir,by dsimp only [ε];linarith⟩

theorem error_share {x y U V a b:ℝ}(yU:0<U+V)(u0:0≤U)(v0:0≤V)
    (hx:x≤U*a)(hy:y≤V*b)(a0:0≤a)(b0:0≤b):(x+y)/(U+V)≤a+b:=by
  apply (div_le_iff₀ yU).mpr
  nlinarith only [hx,hy,mul_nonneg a0 v0,mul_nonneg b0 u0]

theorem power_sum_major {a b k:ℝ}(a0:0≤a)(b0:0≤b)(k0:0≤k):
    (a+b)^k≤(2:ℝ)^k*(a^k+b^k):=by
  rcases le_total a b with h|h
  · have c:=rpow_le_rpow (add_nonneg a0 b0) (by linarith only [h]:a+b≤2*b) k0
    rw [mul_rpow (by norm_num:(0:ℝ)≤2) b0] at c
    exact c.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (rpow_nonneg a0 k)) (by positivity))
  · have c:=rpow_le_rpow (add_nonneg a0 b0) (by linarith only [h]:a+b≤2*a) k0
    rw [mul_rpow (by norm_num:(0:ℝ)≤2) a0] at c
    exact c.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (rpow_nonneg b0 k)) (by positivity))

theorem uniform_level_moments {a k ρ:ℝ}(k0:0<k)(tail:a*k < -1)(ρ0:0<ρ)(ρ1:ρ<1):
   ∃C:ℝ,∀n:ℕ, (∑i∈range n,(((i:ℝ)+1)^a+ρ^(n-1-i))^k)≤C:=by
  let f:=fun i:ℕ=>((i:ℝ)+1)^(a*k)
  let h:=ρ^k
  have hf:Summable f:=by
    have H:=(_root_.summable_nat_add_iff (f:=fun i:ℕ=>(i:ℝ)^(a*k)) 1).2 (Real.summable_nat_rpow.mpr tail)
    simpa only [f,Nat.cast_add,Nat.cast_one] using H
  have h0:0≤h:=rpow_nonneg ρ0.le _
  have h1:h<1:=Real.rpow_lt_one ρ0.le ρ1 k0
  have hh:Summable (fun i:ℕ=>h^i):=summable_geometric_of_lt_one h0 h1
  refine ⟨(2:ℝ)^k*((∑'i:ℕ,f i)+(∑'i:ℕ,h^i)),?_⟩
  intro n
  have local_bound(i:ℕ):(((i:ℝ)+1)^a+ρ^(n-1-i))^k≤2^k*(f i+h^(n-1-i)):=by
    have b:=power_sum_major (rpow_nonneg (by positivity:(0:ℝ)≤(i:ℝ)+1) a) (pow_nonneg ρ0.le (n-1-i)) k0.le
    rw [←rpow_mul (by positivity:(0:ℝ)≤(i:ℝ)+1)] at b
    have eq:(ρ^(n-1-i))^k=h^(n-1-i):=by
      rw [←Real.rpow_natCast_mul ρ0.le, mul_comm, Real.rpow_mul_natCast ρ0.le]
    simpa only [f,eq] using b
  apply (sum_le_sum (fun i _=>local_bound i)).trans
  rw [←mul_sum,sum_add_distrib,Finset.sum_range_reflect]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (hf.sum_le_tsum _ (fun i _=>rpow_nonneg (by positivity) _))
      (hh.sum_le_tsum _ (fun i _=>pow_nonneg h0 i))
#print axioms transfer_parameter_range
#print axioms uniform_level_moments
end KiwiLean.R033
