import KiwiLean.R404.TriangularFisherWidth
/-! Scalar floor/ceiling and exponential arithmetic for the physical last-exit tail. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set MeasureTheory Filter
open scoped ENNReal Classical Topology
def shapeRate:ℝ:=Real.log 2/202
theorem shapeRate_pos:0<shapeRate:=div_pos (Real.log_pos (by norm_num)) (by norm_num)
lemma half_floor (K:ℝ): (1/2:ℝ)^⌊K/202⌋₊≤2*Real.exp (-(shapeRate*K)):=by
  let m:=⌊K/202⌋₊
  have sm:K/202<((m:ℕ):ℝ)+1:=Nat.lt_floor_add_one _
  have logp:0<Real.log 2:=Real.log_pos (by norm_num)
  have ex:(1/2:ℝ)=Real.exp (-Real.log 2):=by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]
  calc
    _ = Real.exp ((m:ℝ)*(-Real.log 2)):=by rw [ex,Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log 2 -(shapeRate*K)):=by
      apply Real.exp_le_exp.mpr
      dsimp [shapeRate]
      nlinarith only [mul_le_mul_of_nonneg_left sm.le logp.le]
    _ = _:=by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
theorem floor_cap {v R b:ℝ}(vp:0≤v)(bp:0<b)(two:2≤R):
    ⌊v*R^volumeExponent⌋₊ < (⌈v*2^volumeExponent/b⌉₊+1)*⌈b*(⌊R⌋₊:ℝ)^volumeExponent⌉₊:=by
  let G:ℕ:=⌈v*2^volumeExponent/b⌉₊
  let H:=⌊R⌋₊
  let k:=⌈b*(H:ℝ)^volumeExponent⌉₊
  let V:=⌊v*R^volumeExponent⌋₊
  have rp:0<R:=by linarith
  have hp:0<H:=Nat.floor_pos.mpr (by linarith)
  have HB:R≤2*(H:ℝ):=by have :=Nat.lt_floor_add_one R;dsimp [H];linarith
  have pw:R^volumeExponent≤2^volumeExponent*(H:ℝ)^volumeExponent:=by
    rw [←Real.mul_rpow (by norm_num) (Nat.cast_nonneg H)]
    exact Real.rpow_le_rpow rp.le HB volumeExponent_pos.le
  have pay:v*2^volumeExponent≤(G:ℝ)*b:=(div_le_iff₀ bp).mp (Nat.le_ceil _)
  have kpos:0<b*(H:ℝ)^volumeExponent:=mul_pos bp (Real.rpow_pos_of_pos (by exact_mod_cast hp) _)
  have cap:V<(G+1)*k:=by
    have low:b*(H:ℝ)^volumeExponent≤(k:ℝ):=Nat.le_ceil _
    have hi:(V:ℝ)≤v*R^volumeExponent:=Nat.floor_le (mul_nonneg vp (Real.rpow_nonneg rp.le _))
    have cap':(V:ℝ)<((G:ℝ)+1)*(k:ℝ):=by
      calc
        _ ≤ v*(2^volumeExponent*(H:ℝ)^volumeExponent):=hi.trans (mul_le_mul_of_nonneg_left pw vp)
        _ ≤ (G:ℝ)*(b*(H:ℝ)^volumeExponent):=by
          rw [←mul_assoc,←mul_assoc];exact mul_le_mul_of_nonneg_right pay (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ < ((G:ℝ)+1)*(b*(H:ℝ)^volumeExponent):=by linarith
        _ ≤ _:=mul_le_mul_of_nonneg_left low (by positivity)
    exact_mod_cast cap'
  exact cap
#print axioms floor_cap
#print axioms half_floor
end KiwiLean.R404.Triangular.Shape
