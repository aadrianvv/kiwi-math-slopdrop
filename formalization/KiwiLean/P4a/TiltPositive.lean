import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A power-saving expansion and an arbitrarily small Hölder loss relative
to a positive comparison rule out a zero or negative leading coefficient. -/
namespace KiwiLean.P4a
open Set Filter Real
open scoped Topology
noncomputable section

theorem positive_of_tilt {p q : ℝ → ℝ} {θ C δ K c : ℝ}
    (hθ : 0 ≤ θ) (hδ : 0 < δ) (hK : 0 < K) (hc : 0 < c)
    (hp : ∀ᶠ s in atTop, 0 ≤ p s)
    (hq : ∀ᶠ s in atTop, c ≤ exp (θ*s)*q s)
    (ht : ∀ r : ℝ, 1 < r → ∃ B : ℝ, 0 < B ∧
      ∀ᶠ s in atTop, q s ≤ B*(p s)^(1-1/r))
    (he : ∀ᶠ s in atTop, |exp (θ*s)*p s - C| ≤ K*exp (-δ*s)) : 0 < C := by
  by_contra! hC
  let r := 2*(θ+δ)/δ
  have hr : 1 < r := (lt_div_iff₀ hδ).mpr (by linarith)
  have hr' : 0 < r := zero_lt_one.trans hr
  let a := 1-1/r
  have ha : 0 < a := sub_pos.mpr ((div_lt_iff₀ hr').mpr (by linarith))
  have hz : θ + -(θ+δ)*a = -(δ/2) := by
    have hu : 0 < θ+δ := by linarith
    unfold a r
    field_simp
    ring
  obtain ⟨B,hB,hb⟩ := ht r hr
  have hm : Tendsto (fun s : ℝ ↦ B*K^a*exp (-(δ/2)*s)) atTop (𝓝 0) := by
    have hu : Tendsto (fun s : ℝ ↦ exp (-(δ/2)*s)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -(δ/2) < 0))
    simpa only [mul_zero] using hu.const_mul (B*K^a)
  apply hc.not_ge
  refine ge_of_tendsto hm ?_
  filter_upwards [hp,hq,hb,he] with s hps hqs hbs hes
  have hu : p s ≤ K*exp (-(θ+δ)*s) := by
    apply (mul_le_mul_iff_right₀ (exp_pos (θ*s))).mp
    rw [mul_left_comm,← exp_add,show θ*s + -(θ+δ)*s = -δ*s by ring]
    linarith only [(abs_le.mp hes).2,hC]
  calc
    c ≤ exp (θ*s) * q s := hqs
    _ ≤ exp (θ*s) * (B * (p s)^a) := mul_le_mul_of_nonneg_left hbs (exp_pos _).le
    _ ≤ exp (θ*s) * (B * (K * exp (-(θ+δ)*s))^a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hps hu ha.le) hB.le) (exp_pos _).le
    _ = _ := by
      rw [Real.mul_rpow hK.le (exp_pos _).le,← Real.exp_mul,
        ← hz,add_mul,mul_right_comm (-(θ+δ)),exp_add]
      ring

#print axioms positive_of_tilt
end
end KiwiLean.P4a
