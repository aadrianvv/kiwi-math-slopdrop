import KiwiLean.S0003.CenterIntensity

/-! A microscopic change of detection radius shifts the limiting vacancy intensity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology

variable {ι : Type*} {l : Filter ι}

theorem center_unique {d : ℕ} (hd : 0 < d) {r : ι → ℝ} (hr : Tendsto r l (𝓝[>] 0))
    (A : ℝ) : ∀ᶠ i in l, ∀ b : ℝ, (d:ℝ) ≤ b →
      (b - d * log b = d * log (1 / r i) + log A ↔ b = center d A (r i)) := by
  filter_upwards [center_eventually hd hr A] with i h
  intro b hb
  change balance d b = _ ↔ _
  rw [← h.2]
  exact ⟨fun e => (balance_strict hd).injOn hb h.1 e, congrArg (balance d)⟩

lemma radius_shift (β : ℕ) {u : ι → ℝ} (hu : Tendsto u l atTop) (ζ : ℝ) :
    Tendsto (fun i => (1 - ζ / u i)^β * u i - u i) l (𝓝 (-(β:ℝ) * ζ)) := by
  induction β with
  | zero => simp; exact tendsto_const_nhds
  | succ n ih =>
    have t := ((tendsto_const_nhds (x := (1:ℝ))).sub (hu.const_div_atTop ζ)).mul ih
    have e : (1 - 0) * (-(n:ℝ) * ζ) - ζ = -(↑(n+1:ℕ):ℝ) * ζ := by push_cast; ring
    have g := t.sub_const ζ
    rw [e] at g
    refine g.congr' ?_
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with i hi
    rw [pow_succ]
    field_simp
    ring

theorem shifted_intensity {d : ℕ} (hd : 0 < d) {A : ℝ} (ha : 0 < A)
    {r : ι → ℝ} (hr : Tendsto r l (𝓝[>] 0)) (x ζ : ℝ) (β : ℕ) :
    Tendsto (fun i => (1 / r i)^d * (center d A (r i) + x)^d *
      exp (-((1 - ζ / (center d A (r i) + x))^β * (center d A (r i) + x))))
      l (𝓝 (exp (-x + β * ζ) / A)) := by
  let u (i : ι) := center d A (r i) + x
  have t := center_intensity hd ha hr (tendsto_const_nhds (x := x))
  have g : Tendsto u l atTop := tendsto_atTop_add_const_right l x (center_large hd hr A)
  have f := radius_shift β g ζ
  have e : Tendsto (fun i => exp (-((1 - ζ / u i)^β * u i - u i)))
      l (𝓝 (exp (-(-(β:ℝ) * ζ)))) := Real.continuous_exp.continuousAt.tendsto.comp f.neg
  have h := t.mul e
  rw [neg_mul, neg_neg, div_mul_eq_mul_div, ← exp_add] at h
  refine h.congr fun i => ?_
  rw [mul_assoc, ← exp_add]
  unfold u
  ring_nf

#print axioms shifted_intensity

end KiwiLean.S0003
