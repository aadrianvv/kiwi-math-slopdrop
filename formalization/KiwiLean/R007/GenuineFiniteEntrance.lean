import KiwiLean.R007.LowDyadicTransfer
import KiwiLean.R007.ExponentialRounding
/-! Genuine finite entrance marks on the actual integer Durfee arrays.
Rounding at the true temperature changes every cut by at most N²/M
simultaneously. The sign of a rounding remainder is used: a difference
of two letters costs one cell width, not two. This estimate is pathwise
and survives *any* reweighting, including rare Gaussian retention. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset Filter Real Set KiwiLean.R007.Switch KiwiLean.R007.Switch.Low KiwiLean.R007.BlockFourier
open scoped Topology

theorem rounded_remainder {a x:ℝ}(p:0<a)(x0:0≤x):
    0≤x-a*(rounded a x:ℝ) ∧ x-a*(rounded a x:ℝ)≤a:=by
  let j:=rounded a x
  have lower:(j:ℝ)≤x/a:=Nat.floor_le (div_nonneg x0 p.le)
  have upper:x/a<(j:ℝ)+1:=Nat.lt_floor_add_one _
  have l:((j:ℝ)*a)≤x:=(le_div_iff₀ p).mp lower
  have u:x<((j:ℝ)+1)*a:=(div_lt_iff₀ p).mp upper
  change 0≤x-a*j ∧ x-a*j≤a
  constructor <;> nlinarith only [l,u]

theorem actual_finite_entrance_uniform {n:ℕ}{M:ℝ}(mp:0<M)(x y:Fin n→ℝ)
    (x0:∀i,0≤x i)(y0:∀i,0≤y i)(k:ℕ):
    let a:=fun i:Fin n=>((i.val:ℝ)+1)/M
    let v:=((fun i=>rounded (a i) (x i)),(fun i=>rounded (a i) (y i)))
    |lowGap M v k-∑i:Fin n,cutW k i.val*(y i-x i)|≤(n:ℝ)^2/M:=by
  intro a v
  have wt(i:Fin n):0≤cutW k i.val ∧ cutW k i.val≤1:=by
    unfold cutW;exact ⟨le_min zero_le_one (by positivity),min_le_left ..⟩
  have ai(i:Fin n):0<a i:=div_pos (by positivity) mp
  have bound(i:Fin n):abs ((a i*(rounded (a i) (y i):ℝ)-a i*(rounded (a i) (x i):ℝ))-
      (y i-x i))≤a i:=by
    obtain ⟨p,q⟩:=rounded_remainder (ai i) (x0 i)
    obtain ⟨s,t⟩:=rounded_remainder (ai i) (y0 i)
    exact abs_le.mpr ⟨by linarith only [p,t],by linarith only [q,s]⟩
  have expr:lowGap M v k=∑i:Fin n,cutW k i.val*(a i*(rounded (a i) (y i):ℝ)-
        a i*(rounded (a i) (x i):ℝ)):=by
    unfold lowGap cappedMass;push_cast
    rw [←sum_sub_distrib,sum_div];apply sum_congr rfl;intro i _
    have w:cutW k i.val*((i.val:ℝ)+1)=(min k (i.val+1):ℕ):=by
      rw [cutW,min_mul_of_nonneg _ _ (by positivity),one_mul,div_mul_cancel₀ _ (by positivity)]
      simp [min_comm]
    push_cast at w
    dsimp only [v,a]
    rw [←w];ring
  rw [expr,←sum_sub_distrib]
  calc _≤∑i:Fin n,|(cutW k i.val*(a i*(rounded (a i) (y i):ℝ)-a i*(rounded (a i) (x i):ℝ)))-
            cutW k i.val*(y i-x i)|:=abs_sum_le_sum_abs _ _
       _≤∑_i:Fin n,((n:ℝ)/M):=by
          apply sum_le_sum;intro i _
          rw [←mul_sub,abs_mul,abs_of_nonneg (wt i).1]
          apply (mul_le_mul (wt i).2 (bound i) (abs_nonneg _) zero_le_one).trans
          rw [one_mul];exact div_le_div_of_nonneg_right (by exact_mod_cast i.isLt) mp.le
       _=(n:ℝ)^2/M:=by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring

#print axioms actual_finite_entrance_uniform
end KiwiLean.R007.BlockApprox
