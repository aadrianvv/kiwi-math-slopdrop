import KiwiLean.R007.StableEarlyDyadic
import KiwiLean.R007.WeightedPrefix
/-! All entrance thresholds simultaneously survive a temperature change
on the same fixed exponential marks; the deterministic price has the
correct small-cut factor k/L. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R007.BlockFourier

theorem frozen_weighted_rounding_short (L n:ℕ)(Lp:0<L)(nl:n≤L):
    ∀ᵐx ∂expNoise n,∀ M:ℝ,∀mp:0<M,∀_sz:(L:ℝ)^2≤M,∀k:ℕ,
    let a:=fun i:Fin n=>((L:ℝ)+i.val)/M
    let h:=1/(L:ℝ)
    abs ((∑i:Fin n,rowWeight k L i.val*(a i*centeredGeo (expSuccess (a i) (by positivity)) (rounded (a i) (x i))))-
      (∑i:Fin n,rowWeight k L i.val*(h*centeredGeo (expSuccess h (by positivity)) (rounded h (x i)))))≤
        min 1 ((k:ℝ)/L)*3:=by
  have lp:0<(L:ℝ):=by exact_mod_cast Lp
  filter_upwards [stable_all_temperatures (fun _:Fin n=>1/(L:ℝ)) (fun _=>one_div_pos.mpr lp)] with x A M mp sz k a h
  have A':=A a (fun i=>by dsimp only [a];positivity) univ (fun i=>rowWeight k L i.val)
  apply A'.trans
  let W:=min 1 ((k:ℝ)/L)
  have wp:0≤W:=le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) lp.le)
  have B(i:Fin n):abs (rowWeight k L i.val)≤W:=by
    have d:0<(L:ℝ)+i.val:=by positivity
    unfold rowWeight
    push_cast
    rw [abs_of_nonneg (le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) d.le))]
    exact min_le_min_left _ (div_le_div_of_nonneg_left (Nat.cast_nonneg _) lp (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have tempUp (i:Fin n):a i≤2/(L:ℝ):=by
    apply (div_le_div_iff₀ mp lp).mpr
    have I:(i.val:ℝ)≤L:=by exact_mod_cast i.isLt.le.trans nl
    nlinarith only [sz,mul_le_mul_of_nonneg_right I lp.le]
  have bound(i:Fin n):abs (rowWeight k L i.val)*(a i+h)≤W*(3/(L:ℝ)):=by
    have a0:0≤a i:=by dsimp only [a];positivity
    have hh:0≤h:=by dsimp only [h];positivity
    exact mul_le_mul (B i) (by dsimp only [h];calc a i+1/(L:ℝ)≤2/(L:ℝ)+1/(L:ℝ):=add_le_add (tempUp i) le_rfl
                                                  _=3/(L:ℝ):=by ring) (add_nonneg a0 hh) wp
  calc _≤∑_i:Fin n,W*(3/(L:ℝ)):=sum_le_sum (fun i _=>bound i)
       _=(n:ℝ)*(W*(3/(L:ℝ))):=by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
       _≤(L:ℝ)*(W*(3/(L:ℝ))):=mul_le_mul_of_nonneg_right (by exact_mod_cast nl) (mul_nonneg wp (by positivity))
       _=W*3:=by field_simp

theorem frozen_weighted_rounding (L:ℕ)(Lp:0<L):
    ∀ᵐx ∂expNoise L,∀ M:ℝ,∀mp:0<M,∀_sz:(L:ℝ)^2≤M,∀k:ℕ,
    let a:=fun i:Fin L=>((L:ℝ)+i.val)/M
    let h:=1/(L:ℝ)
    abs ((∑i:Fin L,rowWeight k L i.val*(a i*centeredGeo (expSuccess (a i) (by positivity)) (rounded (a i) (x i))))-
      (∑i:Fin L,rowWeight k L i.val*(h*centeredGeo (expSuccess h (by positivity)) (rounded h (x i)))))≤
        min 1 ((k:ℝ)/L)*3:=frozen_weighted_rounding_short L L Lp le_rfl

#print axioms frozen_weighted_rounding_short
#print axioms frozen_weighted_rounding
end KiwiLean.R007.BlockApprox
