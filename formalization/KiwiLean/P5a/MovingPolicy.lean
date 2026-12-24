module

public import KiwiLean.P5a.MovingMartingale
public import KiwiLean.P5a.BernsteinCode

/-!
# Finite sums of predictable moving comparisons

Each step has its own finite set of terms and signed coefficients. We bound
the jump by the sum of the absolute coefficients times target separations.
The variance evaluates the whole sum on a single fresh increment, preserving
any cancellation among terms driven by that increment.
-/

@[expose] public section
namespace KiwiLean.P5a
open Filter MeasureTheory ProbabilityTheory Finset Real

structure MovingPolicy (Ω ι : Type*) where
  terms : ℕ → Finset ι
  A : ι → ℕ → Ω → ℝ
  B : ι → ℕ → Ω → ℝ
  W : ι → ℕ → Ω → ℝ

variable {Ω ι : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {n : ℕ} {b : ℝ}

namespace MovingPolicy

variable (p : MovingPolicy Ω ι)

noncomputable def width (t : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ p.terms t, |p.W k t ω| * |p.A k t ω - p.B k t ω|

noncomputable def weight (t : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ p.terms t, |p.W k t ω|

noncomputable def eval (μ : Measure Ω) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (y : ℝ) : ℝ :=
  ∑ k ∈ p.terms t, p.W k t ω * movingDifference μ X (p.A k) (p.B k) t ω y

noncomputable def obs (μ : Measure Ω) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  p.eval μ X t ω (X t ω)

noncomputable def varianceAt (μ : Measure Ω) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∫ x, p.eval μ X t ω (X 0 x) ^ 2 ∂μ

noncomputable def variance (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ range n, p.varianceAt μ X t ω

/-- Only terms with nonzero coefficients need to lie in the block. -/
def InBlock (t : ℕ) (ω : Ω) (a z : ℝ) : Prop :=
  ∀ k ∈ p.terms t, p.W k t ω ≠ 0 →
    p.A k t ω ∈ Set.Icc a z ∧ p.B k t ω ∈ Set.Icc a z

omit m in
theorem width_le {t : ℕ} {ω : Ω} {a z : ℝ} (h : p.InBlock t ω a z) :
    p.width t ω ≤ p.weight t ω * (z-a) := by
  unfold width weight
  rw [sum_mul]
  refine sum_le_sum fun k hk => ?_
  by_cases hw : p.W k t ω = 0
  · simp [hw]
  obtain ⟨⟨ha,ha'⟩,hb,hb'⟩ := h k hk hw
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)

omit m in
theorem width_le_of_weight {t : ℕ} {ω : Ω} {a c : ℝ} (hb : 0 ≤ b)
    (h : p.InBlock t ω a (a+b)) (hw : p.weight t ω ≤ c) :
    p.width t ω ≤ c * b := by
  exact (p.width_le h).trans (by rw [add_sub_cancel_left]; gcongr)

theorem abs_eval_le (h : ClockLaw X μ) (t : ℕ) (ω : Ω) (y : ℝ) :
    |p.eval μ X t ω y| ≤ 4 * p.width t ω := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  unfold eval width
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul, mul_left_comm (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (abs_interpolatedNoise_sub_le (h.square.integrable (by norm_num)) _ _ _ _) (abs_nonneg _)

/-- Cauchy–Schwarz with the absolute weights, before bounding any individual
comparison. This allows different deterministic estimates on different terms. -/
theorem varianceAt_le (h : ClockLaw X μ) (t : ℕ) (ω : Ω) :
    p.varianceAt μ X t ω ≤ p.weight t ω *
      ∑ k ∈ p.terms t, |p.W k t ω| *
        ∫ x, movingDifference μ X (p.A k) (p.B k) t ω (X 0 x) ^ 2 ∂μ := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let Y := fun k x => movingDifference μ X (p.A k) (p.B k) t ω (X 0 x)
  have hy (k) : MemLp (Y k) 2 μ :=
    (memLp_interpolatedNoise h.square _ _).sub (memLp_interpolatedNoise h.square _ _)
  have hs : MemLp (fun x => p.eval μ X t ω (X 0 x)) 2 μ :=
    memLp_finsetSum _ (f := fun k x => p.W k t ω * Y k x) fun k _ => (hy k).const_mul _
  have hi (k) (_ : k ∈ p.terms t) :
      Integrable (fun x => |p.W k t ω| * Y k x ^ 2) μ := (hy k).integrable_sq.const_mul _
  refine (integral_mono hs.integrable_sq
    ((integrable_finsetSum _ hi).const_mul (p.weight t ω)) ?_).trans_eq ?_
  · intro x
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => abs_nonneg _)
      (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by
        intro k _
        dsimp only [Y]
        rw [mul_pow, ← mul_assoc, ← sq, sq_abs])
  · rw [integral_const_mul, integral_finsetSum _ hi]
    simp only [integral_const_mul, Y]

theorem varianceAt_le_of_weight (h : ClockLaw X μ) {t : ℕ} {ω : Ω}
    (hw : p.weight t ω ≤ 1) :
    p.varianceAt μ X t ω ≤ ∑ k ∈ p.terms t, |p.W k t ω| *
      ∫ x, movingDifference μ X (p.A k) (p.B k) t ω (X 0 x) ^ 2 ∂μ :=
  (p.varianceAt_le h t ω).trans (mul_le_of_le_one_left
    (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => sq_nonneg _)) hw)

theorem varianceAt_le_of_block (h : ClockLaw X μ) {t : ℕ} {ω : Ω} {a z : ℤ}
    (hblock : p.InBlock t ω a z) :
    p.varianceAt μ X t ω ≤ p.weight t ω ^ 2 * (4 * (1 + ∫ x, X 0 x ^ 2 ∂μ) *
      ∑ j ∈ Icc a z, clock μ (X 0) (walk (sample X ω) t - j)) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hw : 0 ≤ p.weight t ω := sum_nonneg fun _ _ => abs_nonneg _
  refine (p.varianceAt_le h t ω).trans ?_
  rw [sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hw
  unfold weight
  rw [sum_mul]
  refine sum_le_sum fun k hk => ?_
  by_cases hz : p.W k t ω = 0
  · simp [hz]
  obtain ⟨ha,hb⟩ := hblock k hk hz
  exact mul_le_mul_of_nonneg_left (integral_interpolatedNoise_sub_sq_le
    h.square h.centered h.near _ ha hb) (abs_nonneg _)

structure Predictable (ℱ : Filtration ℕ m) (n : ℕ) : Prop where
  left : ∀ t < n, ∀ k ∈ p.terms t, Measurable[ℱ t] (p.A k t)
  right : ∀ t < n, ∀ k ∈ p.terms t, Measurable[ℱ t] (p.B k t)
  coeff : ∀ t < n, ∀ k ∈ p.terms t, Measurable[ℱ t] (p.W k t)

theorem martingale (h : ClockLaw X μ) (hp : p.Predictable (walkPast h.meas) n)
    (hw : ∀ t < n, ∀ ω, p.width t ω ≤ b) :
    BoundedDifferences μ (walkPast h.meas) (p.obs μ X) n (4*b) ∧
    ∀ᵐ ω ∂μ, predictableVariance μ (walkPast h.meas) (p.obs μ X) n ω =
      p.variance μ X n ω := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hi := h.square.integrable (by norm_num)
  let f := fun t (q : Ω × ℝ) => p.eval μ X t q.1 q.2
  have hm : ∀ t < n, Measurable[(walkPast h.meas t).prod inferInstance] (f t) := by
    intro t ht
    have hs := measurable_position h.meas t
    unfold f eval
    refine Finset.measurable_fun_sum _ fun k hk => ?_
    exact ((hp.coeff t ht k hk).comp measurable_fst).mul
      ((measurable_interpolatedNoise hi (hs.comp measurable_fst)
        ((hp.left t ht k hk).comp measurable_fst) measurable_snd).sub
      (measurable_interpolatedNoise hi (hs.comp measurable_fst)
        ((hp.right t ht k hk).comp measurable_fst) measurable_snd))
  have hsize : ∀ t < n, ∀ ω y, |f t (ω,y)| ≤ 4*b :=
    fun t ht ω y => (p.abs_eval_le h t ω y).trans
      (mul_le_mul_of_nonneg_left (hw t ht ω) (by norm_num))
  have hcenter : ∀ t < n, ∀ ω, (∫ x, f t (ω, X t x) ∂μ) = 0 := by
    intro t ht ω
    have hme : Measurable (fun y => f t (ω, y)) := (hm t ht).comp measurable_prodMk_left
    have he : (∫ x, f t (ω, X t x) ∂μ) = ∫ x, f t (ω, X 0 x) ∂μ :=
      ((h.law t 0).comp hme).integral_eq
    rw [he]
    dsimp only [f, eval, movingDifference]
    have hi' (a : ℝ) := (memLp_interpolatedNoise h.square
      (walk (sample X ω) t) a).integrable (by norm_num)
    rw [integral_finsetSum]
    case hf => exact fun k _ => ((hi' _).sub (hi' _)).const_mul _
    refine sum_eq_zero fun k _ => ?_
    rw [integral_const_mul, integral_sub (hi' _) (hi' _),
      integral_interpolatedNoise h.square, integral_interpolatedNoise h.square, sub_self, mul_zero]
  obtain ⟨hD,hV⟩ := boundedDifferences_fresh
    (fun t _ => measurable_walkPast h.meas (Nat.lt_succ_self t))
    (fun t _ => walkPast_indep h.meas h.indep t) f hm hsize hcenter
  refine ⟨hD, ?_⟩
  filter_upwards [hV] with ω hω
  refine hω.trans (sum_congr rfl fun t ht => ?_)
  have hme : Measurable (fun y => f t (ω, y)) :=
    (hm t (mem_range.mp ht)).comp measurable_prodMk_left
  exact ((h.law t 0).comp (hme.pow_const 2)).integral_eq

/-- Set all coefficients to zero at a step if its width exceeds the budget.
This keeps the policy predictable on every prefix, including those that will
never be selected by the encoder. -/
noncomputable def clip (b : ℝ) : MovingPolicy Ω ι :=
  { p with W := fun k t ω => if p.width t ω ≤ b then p.W k t ω else 0 }

omit m in
theorem width_clip (hb : 0 ≤ b) (t : ℕ) (ω : Ω) : (p.clip b).width t ω ≤ b := by
  rw [width]
  by_cases hw : p.width t ω ≤ b
  · simp only [clip, ite_eq_left hw]
    exact hw
  · simp only [clip, ite_eq_right hw, abs_zero, zero_mul, sum_const_zero, hb]

theorem predictable_clip {ℱ : Filtration ℕ m} (hp : p.Predictable ℱ n) (b : ℝ) :
    (p.clip b).Predictable ℱ n := by
  refine ⟨hp.left, hp.right, ?_⟩
  intro t ht k hk
  have hm : Measurable[ℱ t] (p.width t) := by
    refine Finset.measurable_fun_sum _ fun i hi => ?_
    have hm : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable
    exact (hm.comp (hp.coeff t ht i hi)).mul
      (hm.comp ((hp.left t ht i hi).sub (hp.right t ht i hi)))
  exact Measurable.ite (measurableSet_le hm measurable_const) (hp.coeff t ht k hk)
    measurable_const

theorem eval_clip {t : ℕ} {ω : Ω} (hw : p.width t ω ≤ b) (y : ℝ) :
    (p.clip b).eval μ X t ω y = p.eval μ X t ω y := by
  simp only [eval, clip, ite_eq_left hw]

theorem variance_clip {ω : Ω} (hw : ∀ t < n, p.width t ω ≤ b) :
    (p.clip b).variance μ X n ω = p.variance μ X n ω := by
  refine sum_congr rfl fun t ht => ?_
  simp only [varianceAt, eval_clip _ (hw t (mem_range.mp ht))]

theorem sum_clip {ω : Ω} (hw : ∀ t < n, p.width t ω ≤ b) :
    ∑ t ∈ range n, (p.clip b).obs μ X t ω = ∑ t ∈ range n, p.obs μ X t ω :=
  sum_congr rfl fun t ht => p.eval_clip (hw t (mem_range.mp ht)) _

end MovingPolicy

variable {κ : Type*}

private theorem ClockLaw.moving_policy_event [Countable κ] (h : ClockLaw X μ)
    (p : κ → MovingPolicy Ω ι) (b u : κ → ℝ)
    (hp : ∀ i, (p i).Predictable (walkPast h.meas) n) (hb : ∀ i, 0 < b i)
    (hu : ∀ i, 0 ≤ u i)
    (htail : ∀ D : κ → ℕ → Ω → ℝ,
      (∀ i, BoundedDifferences μ (walkPast h.meas) (D i) n (4*b i)) →
      μ.real {ω | ∃ i, 56 * (√(predictableVariance μ (walkPast h.meas) (D i) n ω * u i) +
        4*b i * u i) ≤ |∑ t ∈ range n, D i t ω|} ≤ 1/(n : ℝ)^10) :
    ∃ E : Set Ω, μ.real E ≤ 1/(n : ℝ)^10 ∧ ∀ ω ∉ E, ∀ i,
      (∀ t < n, (p i).width t ω ≤ b i) → ∀ v : ℝ, (p i).variance μ X n ω ≤ v →
        |∑ t ∈ range n, (p i).obs μ X t ω| ≤ 56 * (√(v * u i) + 4*b i * u i) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let D := fun i => ((p i).clip (b i)).obs μ X
  have hm (i) := ((p i).clip (b i)).martingale h ((p i).predictable_clip (hp i) _)
    (fun t _ => (p i).width_clip (hb i).le t)
  have hv := ae_all_iff.mpr (fun i => (hm i).2)
  let E := {ω | ∃ i, 56 * (√((p i).variance μ X n ω * u i) + 4*b i * u i) ≤
    |∑ t ∈ range n, (p i).obs μ X t ω| ∧ ∀ t < n, (p i).width t ω ≤ b i}
  refine ⟨E, ?_, ?_⟩
  · refine le_trans ?_ (htail D (fun i => (hm i).1))
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    apply measure_mono_ae
    filter_upwards [hv] with ω hω
    rintro ⟨i,hi,hw⟩
    refine ⟨i, ?_⟩
    dsimp only [D]
    rwa [hω i, (p i).variance_clip hw, (p i).sum_clip hw]
  · intro ω hω i hw v hv'
    have hh : |∑ t ∈ range n, (p i).obs μ X t ω| <
        56 * (√((p i).variance μ X n ω * u i) + 4*b i * u i) :=
      lt_of_not_ge fun hh => hω ⟨i,hh,hw⟩
    exact hh.le.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_right hv' (hu i))) _) (by norm_num))

/-- A single event for all coded policies. The width and variance bounds are
only required on the realized path of the particular policy selected. -/
theorem ClockLaw.moving_policy_code (h : ClockLaw X μ) (hn : 2 ≤ n)
    (code : κ → List Bool) (hi : Function.Injective code)
    (p : κ → MovingPolicy Ω ι) (b : κ → ℝ)
    (hp : ∀ i, (p i).Predictable (walkPast h.meas) n) (hb : ∀ i, 0 < b i) :
    ∃ E : Set Ω, μ.real E ≤ 1/(n : ℝ)^10 ∧ ∀ ω ∉ E, ∀ i,
      (∀ t < n, (p i).width t ω ≤ b i) → ∀ v : ℝ, (p i).variance μ X n ω ≤ v →
        |∑ t ∈ range n, (p i).obs μ X t ω| ≤
          56 * (√(v * ((code i).length + log n)) + 4*b i * ((code i).length + log n)) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have : Countable κ := hi.countable
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine h.moving_policy_event p b (fun i => (code i).length + log n) hp hb
    (fun _ => add_nonneg (Nat.cast_nonneg _) (log_nonneg hn')) ?_
  exact fun D hd => simultaneous_bernstein_code hn code hi D _ hd
    (fun i => mul_pos (by norm_num) (hb i))

/-- The same pathwise statement with arbitrary summable exponential costs. -/
theorem ClockLaw.moving_policy_cost [Countable κ] (h : ClockLaw X μ) (hn : 2 ≤ n)
    (p : κ → MovingPolicy Ω ι) (b u : κ → ℝ)
    (hp : ∀ i, (p i).Predictable (walkPast h.meas) n) (hb : ∀ i, 0 < b i)
    (hs : Summable (fun i => exp (-u i))) (hc : ∑' i, exp (-u i) ≤ 1) :
    ∃ E : Set Ω, μ.real E ≤ 1/(n : ℝ)^10 ∧ ∀ ω ∉ E, ∀ i,
      (∀ t < n, (p i).width t ω ≤ b i) → ∀ v : ℝ, (p i).variance μ X n ω ≤ v →
        |∑ t ∈ range n, (p i).obs μ X t ω| ≤
          56 * (√(v * (u i + log n)) + 4*b i * (u i + log n)) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine h.moving_policy_event p b (fun i => u i + log n) hp hb ?_ ?_
  · intro i
    have hu := exp_le_one_iff.mp ((hs.le_tsum i (fun j _ => (exp_pos _).le)).trans hc)
    exact add_nonneg (by linarith) (log_nonneg hn')
  · exact fun D hd => simultaneous_bernstein_cost hn D _ u hd
      (fun i => mul_pos (by norm_num) (hb i)) hs hc

end KiwiLean.P5a
