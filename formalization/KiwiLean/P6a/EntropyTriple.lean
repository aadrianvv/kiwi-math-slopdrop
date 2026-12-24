module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! An entropy-decreasing perturbation preserving mass and collision probability. -/
@[expose] public section
namespace KiwiLean.P6a.Entropy
open Real Set Filter Topology
noncomputable section

/-- Apply this formula cyclically to rotate three entries in the plane
of constant sum, about their common mean. -/
private def turn (x y z t : ℝ) :=
  (x + 2*(z-y)*t + (2*y+2*z-x)*t^2) / (1+3*t^2)

private lemma turn_sum (x y z t : ℝ) :
    turn x y z t + turn y z x t + turn z x y t = x+y+z := by
  unfold turn
  field_simp
  ring

private lemma turn_sq (x y z t : ℝ) :
    (turn x y z t)^2 + (turn y z x t)^2 + (turn z x y t)^2 = x^2+y^2+z^2 := by
  unfold turn
  field_simp
  ring

private lemma turn_deriv (x y z t : ℝ) :
    HasDerivAt (turn x y z) (2/(1+3*t^2)*(turn z x y t - turn y z x t)) t := by
  have ht := hasDerivAt_id' t
  have ha := ((ht.const_mul (2*(z-y))).const_add x).add ((ht.pow 2).const_mul (2*y+2*z-x))
  have hb := ((ht.pow 2).const_mul 3).const_add 1
  convert ha.div hb (show 1+3*t^2 ≠ 0 by positivity) using 1
  · rfl
  simp only [turn, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

private lemma turn_cont (x y z : ℝ) : Continuous (turn x y z) :=
  continuous_iff_continuousAt.mpr fun t => (turn_deriv x y z t).continuousAt

variable {x y z t : ℝ}

private lemma turn_order (hxy : y < x) (hyz : z ≤ y) (ht : 0 < t) (hs : 0 < 1 - 3*t^2) :
    turn z x y t < turn y z x t := by
  unfold turn
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  linarith only [mul_nonneg hs.le (sub_nonneg.mpr hyz),
    mul_pos ht (show 0 < 2*x-y-z by linarith)]

private lemma tangent (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    y * (log x - log y) < x-y := by
  have h := log_lt_sub_one_of_pos (div_pos hx hy) (mt (div_eq_one_iff_eq hy.ne').mp hne)
  rw [log_div hx.ne' hy.ne'] at h
  have h' := mul_lt_mul_of_pos_right h hy
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hy.ne'] at h'
  linarith only [h']

/-- Strict concavity of log fixes the sign along a sorted arc. -/
private lemma log_sign (hz : 0 < z) (hyz : z < y) (hxy : y < x) :
    0 < (log x + 1)*(z-y) + (log y + 1)*(x-z) + (log z + 1)*(y-x) := by
  have hy := hz.trans hyz
  have ha := mul_lt_mul_of_pos_right (tangent (hy.trans hxy) hy hxy.ne') (sub_pos.mpr hyz)
  have hb := mul_lt_mul_of_pos_right (tangent hz hy hyz.ne) (sub_pos.mpr hxy)
  apply (mul_lt_mul_iff_right₀ hy).mp
  linarith only [ha, hb]

private def cost (x y z t : ℝ) :=
  turn x y z t * log (turn x y z t) + turn y z x t * log (turn y z x t) +
    turn z x y t * log (turn z x y t)

private lemma cost_cont (x y z : ℝ) : Continuous (cost x y z) :=
  ((continuous_mul_log.comp (turn_cont x y z)).add
    (continuous_mul_log.comp (turn_cont y z x))).add
      (continuous_mul_log.comp (turn_cont z x y))

private lemma cost_increases (hz : 0 < turn z x y t) (hyz : turn z x y t < turn y z x t)
    (hxy : turn y z x t < turn x y z t) :
    ∃ d : ℝ, HasDerivAt (cost x y z) d t ∧ 0 < d := by
  have hx := (hz.trans hyz).trans hxy
  have dx := (hasDerivAt_mul_log hx.ne').comp t (turn_deriv x y z t)
  have dy := (hasDerivAt_mul_log (hz.trans hyz).ne').comp t (turn_deriv y z x t)
  have dz := (hasDerivAt_mul_log hz.ne').comp t (turn_deriv z x y t)
  refine ⟨_, (dx.add dy).add dz, ?_⟩
  linarith only [mul_pos (show 0 < 2/(1+3*t^2) by positivity) (log_sign hz hyz hxy)]

/-- If one positive entry is larger than two other positive entries,
the three can be changed to strictly decrease entropy, preserving both
constraints. The two smaller entries may initially coincide. -/
theorem improve (hz : 0 < z) (hyz : z ≤ y) (hxy : y < x) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c = x+y+z ∧
      a^2+b^2+c^2 = x^2+y^2+z^2 ∧
      x*log x + y*log y + z*log z < a*log a + b*log b + c*log c := by
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, 0 < turn z x y t :=
    continuousAt_const.eventually_lt (turn_cont z x y).continuousAt (by simpa [turn])
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, turn y z x t < turn x y z t :=
    (turn_cont y z x).continuousAt.eventually_lt (turn_cont x y z).continuousAt
      (by simpa [turn])
  have h₃ : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1-3*t^2 :=
    continuousAt_const.eventually_lt (by fun_prop) (by norm_num)
  obtain ⟨ε, he, hall⟩ := Metric.eventually_nhds_iff.mp (h₁.and (h₂.and h₃))
  have ok (t : ℝ) (ht : 0 < t) (he' : t ≤ ε/2) :
      0 < turn z x y t ∧ turn z x y t < turn y z x t ∧ turn y z x t < turn x y z t := by
    obtain ⟨ha, hb, hc⟩ := hall (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; linarith)
    exact ⟨ha, turn_order hxy hyz ht hc, hb⟩
  have deriv (t : ℝ) (ht : t ∈ interior (Icc 0 (ε/2))) :
      ∃ d, HasDerivAt (cost x y z) d t ∧ 0 < d := by
    rw [interior_Icc] at ht
    obtain ⟨ha, hb, hc⟩ := ok t ht.1 ht.2.le
    exact cost_increases ha hb hc
  have hm : StrictMonoOn (cost x y z) (Icc 0 (ε/2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..) (cost_cont x y z).continuousOn ?_
    intro t ht
    obtain ⟨d, hd, hp⟩ := deriv t ht
    rwa [hd.deriv]
  have h := half_pos he
  obtain ⟨ha, hb, hc⟩ := ok _ h le_rfl
  refine ⟨_, _, _, (ha.trans hb).trans hc, ha.trans hb, ha,
    turn_sum .., turn_sq .., ?_⟩
  have hlt := hm (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
  rw [show cost x y z 0 = x*log x+y*log y+z*log z by simp [cost, turn]] at hlt
  exact hlt

end
end KiwiLean.P6a.Entropy
