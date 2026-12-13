import KiwiLean.P5e.MeshMonitor
import KiwiLean.P5e.WienerMesh

/-! A bounded substitute for the quadratic maximal inequality. The
complement of a broad Gaussian bump gains at most h/T per mesh tick. -/
namespace KiwiLean.P5e.Range
open Real MeasureTheory Filter
noncomputable section

def bump (T s : ℝ) := exp (-s/(2*T))
def warning (T : ℝ) (x : Plane) := 2 * (1/T + 1 - bump T (radial x))

variable {T h : ℝ}

theorem bump_eq (ht : 0 < T) (s : ℝ) : bump T s = T * heat T s := by
  unfold bump heat
  field_simp

theorem bump_cap (ht : 0 < T) (x : Plane) : bump T (radial x) ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (radial_nonneg _)) (by positivity))

theorem bump_fade (ht : 0 < T) (hh : 0 < h) (x : Plane) :
    bump T (radial x) - h/T ≤ T * heat (T+h) (radial x) := by
  have he : bump T (radial x) ≤ bump (T+h) (radial x) := by
    unfold bump
    rw [exp_le_exp,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (radial_nonneg x) hh.le]
  have hu := mul_le_mul_of_nonneg_left
    ((heat_upper (add_pos ht hh) (radial_nonneg x)).trans
      (one_div_le_one_div_of_le ht (by linarith))) hh.le
  rw [bump_eq (add_pos ht hh)] at he
  rw [show h/T = h*(1/T) by ring]
  linarith only [he,hu]

theorem warning_bounds (ht : 0 < T) (x : Plane) :
    0 ≤ warning T x ∧ warning T x ≤ 2*(1/T+1) := by
  have hb : 0 < bump T (radial x) := exp_pos _
  unfold warning
  constructor <;> linarith only [bump_cap ht x,hb,one_div_pos.mpr ht]

theorem warning_far (ht : 0 < T) {x : Plane} (hx : 2*T < radial x) :
    1 ≤ warning T x := by
  have he : bump T (radial x) ≤ exp (-1) := by
    unfold bump
    rw [exp_le_exp,div_le_iff₀ (by positivity)]
    linarith
  have hl : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  unfold warning
  linarith only [hl,he,one_div_pos.mpr ht]

theorem warning_step (ht : 0 < T) (hh : 0 < h) (x : Plane) :
    decay h * (∫ y, warning T (x+y) ∂planar h) ≤ warning T x := by
  have hb : Integrable (fun y ↦ T * heat T (radial (x+y))) (planar h) :=
    (heat_int ht x h).const_mul T
  have hf := bump_fade ht hh x
  have hc := mul_le_mul_of_nonneg_left (sub_nonneg.mpr (bump_cap ht x)) hh.le
  unfold warning
  simp_rw [bump_eq ht]
  rw [integral_const_mul,integral_sub (integrable_const _) hb,integral_const,
    probReal_univ,one_smul,integral_const_mul,heat_average hh ht,
    decay,inv_mul_le_iff₀ (by positivity)]
  rw [bump_eq ht] at hf hc
  rw [show h/T = h*(1/T) by ring] at hf
  linarith only [hf,hc]

def alert (T : ℝ) (b : Bool) (x : Plane) : Bool :=
  if 2*T < radial x then true else b

def wealth (T : ℝ) (b : Bool) (x : Plane) := if b then 1 else warning T x

def monitor (ht : 0 < T) (hh : 0 < h) : Monitor Bool h where
  start := false
  feed := alert T
  test := wealth T
  B := 2*(1/T+1)
  feed_meas := by
    refine measurable_from_prod_countable_right fun b ↦ ?_
    have he : MeasurableSet {x : Plane | 2*T < radial x} :=
      measurableSet_lt measurable_const (by unfold radial; fun_prop)
    exact Measurable.ite he (show Measurable (fun _ : Plane ↦ true) from measurable_const)
      (show Measurable (fun _ : Plane ↦ b) from measurable_const)
  test_meas := by
    refine measurable_from_prod_countable_right fun b ↦ ?_
    change Measurable (fun x ↦ wealth T b x)
    cases b
    · simp only [wealth,Bool.false_eq_true,↓reduceIte]
      unfold warning bump radial
      fun_prop
    · exact measurable_const
  bounds := by
    intro b x
    cases b
    · exact warning_bounds ht x
    · exact ⟨zero_le_one,show (1:ℝ) ≤ 2*(1/T+1) by linarith only [one_div_pos.mpr ht]⟩
  move := by
    intro b x
    cases b
    · by_cases hx : 2*T < radial x
      · simp only [alert,ite_eq_left hx,wealth,↓reduceIte,Bool.false_eq_true,
          integral_const,probReal_univ,one_smul,mul_one]
        exact (decay_le hh).trans (warning_far ht hx)
      · rw [alert,ite_eq_right hx]
        exact warning_step ht hh x
    · simpa [alert,wealth] using decay_le hh

def Escape (T : ℝ) (X : ℝ → Plane) := ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ 2*T < radial (X t)

theorem reached (ht : 0 < T) (hh : 0 < h) (X : Trajectory) (N : ℕ)
    (hs : ∃ i ≤ N, 2*T < radial (X i)) : (monitor ht hh).run X (N+1) = true := by
  obtain ⟨i,hi,he⟩ := hs
  induction N,hi using Nat.le_induction with
  | base => exact ite_eq_left he
  | succ n _ ih =>
    rw [Monitor.run,ih]
    simp [monitor,alert]

theorem escape_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ → Plane} (H : PlanarLaw X μ) (ht : 0 < T) :
    μ.real {ω | Escape T (X ω)} ≤ exp 1 * (2/T) := by
  let S (N : ℕ) := {w : Trajectory | ∃ i ≤ N, 2*T < radial (w i)}
  refine eventual_bound (U := fun N ↦ (sample N ∘ X) ⁻¹' S N) ?_ ?_
  · rintro ω ⟨t,hl,hu,hx⟩
    have hc : Continuous (fun t ↦ radial (X ω t)) := by
      have := H.continuous ω
      unfold radial
      fun_prop
    filter_upwards [((hc.tendsto _).comp (limit_index hl)).eventually
      (lt_mem_nhds hx)] with N hN
    exact ⟨_,index_le hu N,hN⟩
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hh := inv_pos.mpr hp
  refine (monitor ht hh).bound (H.mesh N hn) hh (mul_inv_cancel₀ hp.ne') ?_
    (T := {true}) (measurableSet_singleton _) (fun x hx ↦ reached ht hh x N hx) ?_
  · filter_upwards [H.start] with ω hw
    change warning T (X ω (((0:ℕ):ℝ)/N)) ≤ _
    simp [warning,radial,bump,hw,div_eq_mul_inv]
  · intro b x hb
    change alert T b x = true at hb
    rw [alert] at hb
    split at hb
    next hx => cases b
               · exact warning_far ht hx
               · exact le_rfl
    · subst b; exact le_rfl

#print axioms escape_bound
end
end KiwiLean.P5e.Range