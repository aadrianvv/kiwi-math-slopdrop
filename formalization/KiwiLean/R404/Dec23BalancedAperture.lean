import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-! Genuine Hölder gain from annular sealing/truncated-square estimates.
The exponent depends only on the probability to see a fair monochrome ring. -/
noncomputable section
namespace KiwiLean.R404.BalancedAperture
open Filter Real
open scoped Topology

theorem change_across_all_crops {ρ:ℝ}(pos:0<ρ)(sub:ρ<1):
   ∃γ:ℝ,0<γ ∧ γ<1 ∧ ∀{H A B d:ℝ},0≤A→0≤B→0≤d→d≤1→
    (∀n:ℕ,H≤A*ρ^n+B*(d*(16:ℝ)^n))→H≤((A+B)/ρ)*d^γ:=by
  let z:=ρ/16
  have zp:0<z:=by dsimp [z];positivity
  have zρ:z<ρ:=by dsimp [z];linarith
  have z1:=zρ.trans sub
  have lz:=Real.log_neg zp z1
  have lr:=Real.log_neg pos sub
  let γ:=Real.log ρ/Real.log z
  have gp:0<γ:=div_pos_of_neg_of_neg lr lz
  have g1:γ<1:=by
    dsimp [γ]
    apply (div_lt_iff_of_neg lz).mpr
    simpa using Real.log_lt_log zp zρ
  have zg:z^γ=ρ:=by
    rw [Real.rpow_def_of_pos zp]
    have eq:Real.log z*γ=Real.log ρ:=by dsimp [γ];field_simp [lz.ne]
    rw [eq,Real.exp_log pos]
  refine ⟨γ,gp,g1,?_⟩
  intro H A B d A0 B0 d0 d1 prices
  rcases d0.eq_or_lt with he|dp
  · subst d
    have Hle:∀n:ℕ,H≤A*ρ^n:=fun n=>by simpa using prices n
    have tiny:Tendsto (fun n:ℕ=>A*ρ^n) atTop (𝓝 (A*0)):=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le sub)
    simpa [Real.zero_rpow gp.ne'] using (ge_of_tendsto tiny (Eventually.of_forall Hle))
  obtain ⟨n,lo,hi⟩:=exists_nat_pow_near_of_lt_one dp d1 zp z1
  have mass:ρ^(n+1)≤d^γ:=by
    apply le_trans _ (Real.rpow_le_rpow (by positivity) lo.le gp.le)
    apply le_of_eq
    rw [←Real.rpow_natCast_mul zp.le, mul_comm ((n+1:ℕ):ℝ),Real.rpow_mul_natCast zp.le, zg]
  have budget:d*(16:ℝ)^n≤ρ^n:=by
    apply (mul_le_mul_of_nonneg_right hi (by positivity:(0:ℝ)≤16^n)).trans_eq
    rw [←mul_pow]
    congr 1
    dsimp [z];ring
  have total:= (prices n).trans (add_le_add_right (mul_le_mul_of_nonneg_left budget B0) (A*ρ^n))
  have raw:ρ^n≤d^γ/ρ:=(le_div_iff₀ pos).mpr (by simpa [pow_succ] using mass)
  calc H≤(A+B)*ρ^n:=by simpa [add_mul] using total
       _≤(A+B)*(d^γ/ρ):=mul_le_mul_of_nonneg_left raw (add_nonneg A0 B0)
       _=_:=by ring

#print axioms change_across_all_crops
end KiwiLean.R404.BalancedAperture
