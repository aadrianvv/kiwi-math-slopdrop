import KiwiLean.P5a.DualWeight

/-! A single nonnegative discount, independent of the interior
starting point, suffices to compare the killed and ordinary walks. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter
noncomputable section

def discount (V m D x : ℝ) := max (1 - V * |x| / (m*D^2)) 0

def trim (V m D : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  if 0 ≤ 1 - V * |x| / (m*D^2) then f x else 0

variable {V m D : ℝ} {μ : Measure ℝ} {f : ℝ → ℝ}

theorem measurable_trim (V m D : ℝ) (hf : Measurable f) : Measurable (trim V m D f) := by
  unfold trim
  apply Measurable.ite _ hf measurable_const
  exact measurableSet_le measurable_const
    (measurable_const.sub ((measurable_const.mul continuous_abs.measurable).div measurable_const))

theorem trim_range (V m D : ℝ) {x : ℝ} (hf : 0 ≤ f x) :
    0 ≤ trim V m D f x ∧ trim V m D f x ≤ f x := by
  unfold trim
  split
  · exact ⟨hf,le_rfl⟩
  · exact ⟨le_rfl,hf⟩

theorem discount_eq (V m D : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    discount V m D x * f x = trim V m D f x - (|x| * trim V m D f x) * V / (m*D^2) := by
  unfold discount trim
  split
  next h => rw [max_eq_left h]; ring
  next h => simp [max_eq_right (not_le.mp h).le]

theorem discounted_integral [IsFiniteMeasure μ] {g : ℝ → ℝ} (hi : Integrable (fun x ↦ x) μ)
    (hp : ∀ᵐ x ∂μ, 0 < x) (hg : Measurable g) (ht : ∀ x, |g x| = |x|)
    (hf : Measurable f) (hf' : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (V m D : ℝ) :
    (∫ x, discount V m D (g x) * f (g x) ∂μ) =
      (∫ x, trim V m D f (g x) ∂μ) - (∫ x, x * trim V m D f (g x) ∂μ) * V / (m*D^2) := by
  have hh : Measurable (fun x ↦ trim V m D f (g x)) := (measurable_trim V m D hf).comp hg
  have hb (x : ℝ) : 0 ≤ trim V m D f (g x) ∧ trim V m D f (g x) ≤ 1 := by
    have hr := trim_range V m D (hf' (g x)).1
    exact ⟨hr.1,hr.2.trans (hf' _).2⟩
  rw [← integral_mul_const,← integral_div,← integral_sub (bounded_test hh hb)
    (((weighted_test hi hh hb).mul_const V).div_const _)]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  rw [discount_eq,ht,abs_of_pos hx]

theorem clip_integrable {ν : Measure Proposal} [IsProbabilityMeasure ν] {b : Proposal}
    (hν : ∀ᵐ p ∂ν, live p) (hb : live b)
    (hf : Measurable f) (hf' : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable (fun p ↦ quote f (clipped p b) (clipped p b)) ν := by
  have hcl : Measurable (fun p ↦ clipped p b) :=
    (measurable_fst.min measurable_const).prodMk (measurable_snd.min measurable_const)
  refine (integrable_const 1).mono' (quote_meas hf hcl hcl).aestronglyMeasurable ?_
  filter_upwards [hν] with p hp
  have hl : live (clipped p b) := ⟨lt_min hp.1 hb.1,lt_min hp.2 hb.2⟩
  have hh := quote_bounds hf' (clipped p b) hl
  exact (Real.norm_of_nonneg hh.1).le.trans hh.2

theorem Balanced.killed_discount {A B : Measure ℝ} [IsFiniteMeasure A] [IsFiniteMeasure B]
    {b : Proposal} (h : Balanced A B m)
    (ha : Integrable (fun x ↦ x^2) A) (hb : Integrable (fun x ↦ x^2) B)
    (hA : (∫ a, a^2 ∂A) ≤ V) (hB : (∫ b, b^2 ∂B) ≤ V)
    (hD : 0 < D) (hl : D ≤ b.1) (hu : D ≤ b.2)
    (hf : Measurable f) (hf' : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hleft : ∀ x, x ≤ -b.1 → f x = 0) (hright : ∀ x, b.2 ≤ x → f x = 0) :
    (∫ a, discount V m D (-a) * f (-a) ∂A) + (∫ a, discount V m D a * f a ∂B) ≤
      ∫ p, quote f (clipped p b) (clipped p b) ∂biased A B m := by
  let : IsProbabilityMeasure (biased A B m) := h.probability
  let g := trim V m D f
  have hg : Measurable g := measurable_trim V m D hf
  have hg' (x : ℝ) : 0 ≤ g x ∧ g x ≤ 1 := by
    have hr := trim_range V m D (hf' x).1
    exact ⟨hr.1,hr.2.trans (hf' x).2⟩
  have hz (x : ℝ) (hx : f x = 0) : g x = 0 := by simp [g,trim,hx]
  have hk := (h.killed_test ha hb hD hl hu hg hg'
    (fun x hx ↦ hz x (hleft x hx)) (fun x hx ↦ hz x (hright x hx))).1
  have hn : Measurable (fun a ↦ g (-a)) := hg.comp measurable_neg
  rw [h.quote_integral (bounded_test hn (fun a ↦ hg' (-a))) (bounded_test hg hg')] at hk
  refine le_trans (le_trans ?_ hk) ?_
  · rw [discounted_integral h.first h.left (g := fun a ↦ -a) measurable_neg
      abs_neg hf hf' V m D,discounted_integral h.second h.right
      (g := fun a ↦ a) measurable_id (fun _ ↦ rfl) hf hf' V m D]
    have h₁ : 0 ≤ ∫ a, a*g (-a) ∂A :=
      integral_nonneg_of_ae (h.left.mono fun a h' ↦ mul_nonneg h'.le (hg' (-a)).1)
    have h₂ : 0 ≤ ∫ a, a*g a ∂B :=
      integral_nonneg_of_ae (h.right.mono fun a h' ↦ mul_nonneg h'.le (hg' a).1)
    have hm := h.pos
    unfold g at h₁ h₂
    dsimp only [g]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hB h₁,mul_le_mul_of_nonneg_right hA h₂]
  · have hlive : live b := ⟨hD.trans_le hl,hD.trans_le hu⟩
    refine integral_mono_ae (clip_integrable h.live_biased hlive hg hg')
      (clip_integrable h.live_biased hlive hf hf') ?_
    filter_upwards [h.live_biased] with p hp
    have hh : live (clipped p b) := ⟨lt_min hp.1 hlive.1,lt_min hp.2 hlive.2⟩
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (trim_range V m D (hf' _).1).2 hh.2.le)
        (mul_le_mul_of_nonneg_left (trim_range V m D (hf' _).1).2 hh.1.le))
      (add_nonneg hh.1.le hh.2.le)

#print axioms Balanced.killed_discount
end
end KiwiLean.P5a.Crossing.Dual
