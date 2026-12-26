import KiwiLean.S0003.PoissonSeries

/-! Lower-dimensional terms vanish after normalization by the
volume of a growing cube. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Arrangement

lemma side_ratio (a : ℝ) :
    Tendsto (fun L : ℝ => (L+a)/L) atTop (𝓝 1) := by
  have K := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have E := (tendsto_const_nhds (x := 1)).add (K.const_mul a)
  rw [mul_zero,add_zero] at E
  refine E.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L h
  field_simp

lemma smaller_power {d k : ℕ} (h : k < d) (a : ℝ) :
    Tendsto (fun L : ℝ => (L+a)^k / L^d) atTop (𝓝 0) := by
  have K := ((side_ratio a).pow k).mul (tendsto_inv_atTop_zero (𝕜 := ℝ) |>.pow (d-k))
  rw [zero_pow (Nat.sub_pos_of_lt h).ne',mul_zero] at K
  refine K.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L _
  rw [div_pow,inv_pow,←div_eq_mul_inv,div_div,←pow_add,Nat.add_sub_of_le h.le]

lemma lower_ratio (d : ℕ) (β D : ℝ) :
    Tendsto (fun L : ℝ => lowerPowers (β*(D*(L+1))) d / L^d) atTop (𝓝 0) := by
  unfold lowerPowers
  simp_rw [Finset.sum_div]
  have H (k : ℕ) (hk : k ∈ Finset.range d) :
      Tendsto (fun L : ℝ => (β*(D*(L+1)))^k/k.factorial/L^d) atTop (𝓝 0) := by
    have K := (smaller_power (Finset.mem_range.mp hk) 1).const_mul ((β*D)^k/k.factorial)
    rw [mul_zero] at K
    refine K.congr' (Eventually.of_forall fun L => ?_)
    dsimp only
    rw [←mul_assoc β,mul_pow (β*D)]
    ring
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range d) H

def faceCharge (d : ℕ) (β D Γ L : ℝ) :=
  lowerPowers (β*(D*(L+1))) d + 2*(L+2)^(d-1)*Γ

theorem charge_ratio {d : ℕ} (p : 0 < d) (β D Γ : ℝ) (N : ℕ) :
    Tendsto (fun L : ℝ => N * faceCharge d β D Γ L / L^d) atTop (𝓝 0) := by
  have H := smaller_power (k := d-1) (d := d) (by omega) 2
  have K := ((lower_ratio d β D).add (H.const_mul (2*Γ))).const_mul (N:ℝ)
  simp only [mul_zero,add_zero] at K
  refine K.congr' (Eventually.of_forall fun L => ?_)
  unfold faceCharge
  ring

end Arrangement
end KiwiLean.S0003
