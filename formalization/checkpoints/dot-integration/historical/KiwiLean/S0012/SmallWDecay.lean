import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The small-martingale-weight estimate used in strict dimension drop.
A distributional smoothing inequality gives an exponential bound at each
exponentially shrinking scale; no regularity of the distribution is assumed. -/
namespace KiwiLean.S0012
open Filter
open scoped Topology
noncomputable section

/-- Iteration of the small-tail contraction at the geometric scale. -/
theorem small_tail_iterate (F : ℝ→ℝ) (mono : Monotone F) (m p x₀ : ℝ)
    (hm : 1<m) (hp : 0≤p) (hp1 : p<1) (hx : 0<x₀)
    (hF : ∀ x, 0≤F x) (hsmall : F x₀≤1/2)
    (rec : ∀ x>0, F x≤p*F (m*x)+(1-p)*F (m*x)^2) :
    ∀ n : ℕ, F (x₀/(m^n)) ≤ ((1+p)/2)^n := by
  have mpos : 0<m := zero_lt_one.trans hm
  have qpos : 0≤(1+p)/2 := by linarith
  intro n
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have he : m*(x₀/m^(n+1))=x₀/m^n := by field_simp [pow_succ, mpos.ne']; ring
    have hb : F (x₀/m^n)≤1/2 := (mono (div_le_self hx.le (one_le_pow₀ hm.le))).trans hsmall
    have hsq : F (x₀/m^n)^2 ≤ (1/2)*F (x₀/m^n) := by nlinarith [mul_nonneg (hF (x₀/m^n)) (sub_nonneg.mpr hb)]
    calc
      _ ≤ p*F (m*(x₀/m^(n+1)))+(1-p)*F (m*(x₀/m^(n+1)))^2 := rec _ (div_pos hx (pow_pos mpos _))
      _ ≤ p*F (x₀/m^n)+(1-p)*((1/2)*F (x₀/m^n)) := by rw [he]; gcongr; linarith
      _ = ((1+p)/2)*F (x₀/m^n) := by ring
      _ ≤ ((1+p)/2)*((1+p)/2)^n := mul_le_mul_of_nonneg_left ih qpos
      _ = ((1+p)/2)^(n+1) := by rw [pow_succ,mul_comm]

/-- From a distributional recurrence and right continuity at zero, derive
an exponential decay at every exponentially shrinking sequence. -/
theorem small_tail_exp (F : ℝ→ℝ) (mono : Monotone F) (m p a x₀ : ℝ)
    (hm : 1<m) (hp : 0≤p) (hp1 : p<1) (ha : 0<a)
    (hF : ∀ x, 0≤F x) (hx : 0<x₀) (hsmall : F x₀≤1/2)
    (rec : ∀ x>0, F x≤p*F (m*x)+(1-p)*F (m*x)^2) :
    ∃ c>0, ∀ᶠ n : ℕ in atTop, F (Real.exp (-a*(n:ℝ))) ≤ Real.exp (-c*(n:ℝ)) := by
  let q := (1+p)/2
  have qpos : 0<q := by dsimp [q]; linarith
  have qlt : q<1 := by dsimp [q]; linarith
  have mpos : 0<m := zero_lt_one.trans hm
  have lm : 0<Real.log m := Real.log_pos hm
  have lq : Real.log q<0 := Real.log_neg qpos qlt
  let c := -Real.log q*a/(4*Real.log m)
  have cp : 0<c := div_pos (mul_pos (neg_pos.mpr lq) ha) (mul_pos (by norm_num) lm)
  refine ⟨c,cp,?_⟩
  have an : Tendsto (fun n : ℕ => a*(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have B : ∀ᶠ n : ℕ in atTop, max (4*Real.log m) (-2*Real.log x₀) ≤ a*(n:ℝ) :=
    an.eventually (eventually_ge_atTop _)
  filter_upwards [B] with n hn
  let t := a*(n:ℝ)/(2*Real.log m)
  let k := ⌊t⌋₊
  have ht : 0≤t := by dsimp [t]; positivity
  have k_le : (k:ℝ)≤t := Nat.floor_le ht
  have k_gt : t < (k:ℝ)+1 := Nat.lt_floor_add_one t
  have klower : a*(n:ℝ)/(4*Real.log m) ≤ (k:ℝ) := by
    have ht2 : 2≤t := (le_div_iff₀ (by positivity)).mpr (by linarith [le_max_left (4*Real.log m) (-2*Real.log x₀) |>.trans hn])
    have hhalf : a*(n:ℝ)/(4*Real.log m)=t/2 := by dsimp [t]; ring
    rw [hhalf]; linarith
  have exn : Real.exp (-a*(n:ℝ))≤x₀/m^k := by
    have hlog : -a*(n:ℝ)≤Real.log x₀-(k:ℝ)*Real.log m := by
      have H := mul_le_mul_of_nonneg_right k_le lm.le
      have E : t*Real.log m = a*(n:ℝ)/2 := by dsimp [t]; field_simp
      rw [E] at H
      linarith [le_max_right (4*Real.log m) (-2*Real.log x₀) |>.trans hn]
    calc
      _ ≤ Real.exp (Real.log x₀-(k:ℝ)*Real.log m) := Real.exp_le_exp.mpr hlog
      _ = _ := by rw [Real.exp_sub,Real.exp_log hx,Real.exp_nat_mul,Real.exp_log mpos]
  calc
    F (Real.exp (-a*(n:ℝ))) ≤ F (x₀/m^k) := mono exn
    _ ≤ q^k := small_tail_iterate F mono m p x₀ hm hp hp1 hx hF hsmall rec k
    _ = Real.exp ((k:ℝ)*Real.log q) := by rw [Real.exp_nat_mul,Real.exp_log qpos]
    _ ≤ Real.exp (-c*(n:ℝ)) := by
      apply Real.exp_le_exp.mpr
      have H := mul_le_mul_of_nonpos_right klower lq.le
      convert H using 1 <;> dsimp [c] <;> ring

#print axioms small_tail_iterate
#print axioms small_tail_exp
end
end KiwiLean.S0012
