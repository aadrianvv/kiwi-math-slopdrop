import KiwiLean.S0009.PeakLower
import KiwiLean.S0009.KilledResidual

/-! Localized high point under killing, with terminal position in
a bounded forward interval and the parity of the duration fixed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology
open scoped ENNReal

namespace Tilt
variable (V : Tilt)

lemma experiment_chain {A : Set Word} (h : Stop A) {B : Word → Set Word}
    {r : ℝ} (rn : 0 ≤ r) (low : ∀ u ∈ A, r ≤ V.experiment.real (B u)) :
    V.killed.law.real A*r ≤ V.experiment.real (chain A B) := by
  have E : V.killed.law A*ENNReal.ofReal r ≤ V.experiment (chain A B) := by
    rw [experiment,Measure.smul_apply,smul_eq_mul,Coin.chain_law _ h,
      Coin.full _ A,←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun u => ?_
    have H := ENNReal.ofReal_le_ofReal (low u u.property)
    rw [ofReal_measureReal (measure_ne_top V.experiment _),experiment,Measure.smul_apply,
      smul_eq_mul] at H
    rw [mul_left_comm]
    exact mul_le_mul_right H _
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal rn] using
    ENNReal.toReal_mono (measure_ne_top V.experiment _) E

def BandEvent (V : Tilt) (x : ℝ) (r : ℕ) : Set Word :=
  {w | w.length%2 = r%2 ∧ 1 ≤ tip w*V.speed ∧ tip w*V.speed ≤ 6 ∧
    ∃ a : ℤ, 3 ≤ a*V.speed ∧ a*V.speed ≤ 4 ∧ x ≤ V.height w a}

lemma band_extend {x : ℝ} {a : ℤ} (l : 3 ≤ a*V.speed) (u : a*V.speed ≤ 4)
    {n : ℕ} (f : x ≤ V.speed*n + V.speed) (r : ℕ) :
    chain (Tick {a} (n+1)) (fun w => V.residual r w.length) ⊆
      V.BandEvent x r ∩ {w | x ≤ V.height w a} := by
  rintro _ ⟨w,hw,v,⟨d,e⟩,rfl⟩
  have H : tip w = a := (tick_pos hw).2
  have M : x ≤ V.height (w++v) a := by
    apply V.height_of_ticks f
    rw [localCount_append,show localCount w a = n+1 from hw.1];omega
  have F : |(tip v:ℝ)*V.speed| ≤ 2 := by
    rw [abs_mul,abs_of_pos V.speed_pos,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
    exact d
  refine ⟨⟨by rw [List.length_append];exact e,?_,?_,a,l,u,M⟩,M⟩
  · rw [tip_append,H,Int.cast_add]
    linarith [(abs_le.mp F).1]
  rw [tip_append,H,Int.cast_add]
  linarith [(abs_le.mp F).2]

lemma band_site {x : ℝ} (p : 128 ≤ x) (q : V.speed*x ≤ 1/8) (r : ℕ)
    (a : ℤ) (l : 3 ≤ a*V.speed) (u : a*V.speed ≤ 4) :
    exp (-10)/80*exp (1-x) ≤ V.experiment.real
      (V.BandEvent x r ∩ {w | x ≤ V.height w a}) := by
  have E := V.speed_pos
  have D : 0 < (a:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (a:ℝ)*V.speed) E.le
  have Ap : 0 < a := by exact_mod_cast D
  have M : V.dist a ≤ 4 := by
    unfold dist
    rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_pos Ap]
    exact u
  obtain ⟨n,t,f,_⟩ := V.height_ticks (by linarith : 0 < x)
  apply le_trans _ (measureReal_mono (V.band_extend l u f r))
  apply le_trans _ (V.experiment_chain (tick_stop _ _) (by norm_num : (0:ℝ) ≤ 1/80)
    (fun w _ => V.parity_mass (by nlinarith) r w.length))
  rw [V.killed_visits Ap.ne' n]
  have H := V.corr_large (by nlinarith) a
  have G := retention V.speed_pos (le_refl (0:ℝ)) (by linarith : 1 ≤ x) q (by norm_num) t
  rw [sub_zero,div_one] at G
  have L := mul_le_mul H G (exp_pos _).le (V.corr_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_right L (by norm_num : (0:ℝ) ≤ 1/80))
  rw [div_mul_eq_mul_div,←exp_add,←exp_add,mul_one_div]
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by norm_num)

theorem band_price {x : ℝ} (p : 128 ≤ x) (q : V.speed*x ≤ 1/8) (r : ℕ) :
    localConstant (exp (-10)/80)*x*exp (-x) ≤ V.experiment.real (V.BandEvent x r) :=
  V.band_lower p q (by positivity) (V.band_site p q r)

end Tilt
end KiwiLean.S0009
