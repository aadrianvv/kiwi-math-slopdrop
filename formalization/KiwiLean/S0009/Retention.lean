import KiwiLean.S0009.Before

/-! A site a sufficient distance below the crossing level has
marginal occupation tail bounded below by the stationary exponential
price, up to an absolute constant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

lemma retention {θ q x : ℝ} (tp : 0 < θ) (qn : 0 ≤ q) (xp : 1 ≤ x)
    (b : θ*x ≤ 1/8) (l : q*x ≤ 1/8) {n : ℕ} (u : θ*n ≤ x) :
    exp (-x-1) ≤ (1-θ/(1-q))^n := by
  have P : 0 < x := by linarith
  have Q : 0 < 1-q := by nlinarith
  have C : x ≤ (1-q-θ)*(x+1) := by nlinarith
  let t := θ*((x+1)/x)
  have T : 0 < t := by unfold t;positivity
  have E : exp (-t) ≤ 1-θ/(1-q) := by
    rw [exp_neg,←one_div]
    apply (one_div_le_one_div_of_le (by positivity) (add_one_le_exp t)).trans
    unfold t
    field_simp
    linarith [mul_le_mul_of_nonneg_left C tp.le]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le E n)
  rw [←Real.exp_nat_mul,exp_le_exp]
  unfold t
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right u (show 0 ≤ x+1 by linarith)]

namespace Tilt
variable (V : Tilt)

lemma height_of_ticks {x : ℝ} {w : Word} {z : ℤ} {n : ℕ}
    (b : x ≤ V.speed*n + V.speed) (t : n+1 ≤ localCount w z) : x ≤ V.height w z := by
  have H := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t) V.speed_pos.le
  rw [Nat.cast_add,Nat.cast_one] at H
  unfold height
  linarith

lemma drift_high {a h : ℕ} (p : 0 < a) (q : a < h) {x : ℝ} (xp : 1 ≤ x)
    (b : V.speed*x ≤ 1/8) (l : V.corr (h-a)^2*x ≤ 1/8) :
    exp (-x-1) ≤ (V.through h).real {w | x ≤ V.height w a} := by
  obtain ⟨n,u,f,_⟩ := V.height_ticks (zero_lt_one.trans_le xp)
  apply (retention V.speed_pos (sq_nonneg _) xp b l u).trans
  apply (V.visits_before p q n).trans
  exact measureReal_mono (fun _ hw => V.height_of_ticks f hw)

lemma killed_high {a : ℤ} (e : a ≠ 0) {x : ℝ} (xp : 1 ≤ x)
    (b : V.speed*x ≤ 1/8) :
    V.corr a * exp (-x-1) ≤ V.experiment.real {w | x ≤ V.height w a} := by
  obtain ⟨n,u,f,_⟩ := V.height_ticks (zero_lt_one.trans_le xp)
  have G := retention V.speed_pos (le_refl (0:ℝ)) xp b (by norm_num) u
  rw [sub_zero,div_one] at G
  let A := Tick {a} (n+1)
  have H : join A univ ⊆ {w | x ≤ V.height w a} := by
    rintro _ ⟨v,hv,w,_,rfl⟩
    exact V.height_of_ticks f (by rw [localCount_append,show localCount v a = n+1 from hv.1];omega)
  apply le_trans _ (measureReal_mono H)
  rw [measureReal_def,V.before_kill (tick_stop _ _)]
  change _ ≤ V.killed.law.real A
  unfold A
  rw [V.killed_visits e n]
  exact mul_le_mul_of_nonneg_left G (V.corr_pos _).le

end Tilt
end KiwiLean.S0009
