module
public import KiwiLean.P5a.ChildSupport

public import KiwiLean.P5a.Keep
public import KiwiLean.P5a.Regime
public import KiwiLean.P5a.Allocation

/-! Bound the loss from dropping failed splits. The unread centered sum
has zero mean before dropping failures. For its contribution on failure
we only need the second moment of the entire nonnegative array. -/
@[expose] public section
namespace KiwiLean.P5a.Query

open MeasureTheory ProbabilityTheory Finset Real Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Grid → Ω → ℕ} {k m a h : ℕ} {δ D u : ℝ}

theorem charge_failure {G : Set Ω} (hG : MeasurableSet G) {R : ℝ}
    (hR : 0 < R) (hD : 1 ≤ D) (hp : μ.real Gᶜ ≤ 1 / D^20)
    {Y F U S : Ω → ℝ} (hy : Integrable Y μ) (hf : Integrable F μ) (hu : Integrable U μ)
    (hs : Integrable (fun ω => (S ω)^2) μ) (he : (∫ ω, U ω ∂μ) = 0)
    (hv : (∫ ω, (S ω)^2 ∂μ) ≤ 8*R^2)
    (hgood : ∀ ω ∈ G, F ω + U ω ≤ Y ω)
    (hbad : ∀ ω ∉ G, F ω + U ω ≤ Y ω + R + S ω) :
    (∫ ω, F ω ∂μ) - 10*R/D^10 ≤ ∫ ω, Y ω ∂μ := by
  let t := D^10 * R
  have ht : R ≤ t := le_mul_of_one_le_left hR.le (one_le_pow₀ hD)
  have ht' := hR.trans_le ht
  have hall (ω : Ω) : F ω + U ω ≤ Y ω + (S ω)^2/t +
      Gᶜ.indicator (fun _ => 2*t) ω := by
    by_cases hw : ω ∈ G
    · rw [Set.indicator_of_notMem (not_not.mpr hw : ω ∉ Gᶜ), add_zero]
      exact (hgood ω hw).trans (le_add_of_nonneg_right (by positivity))
    rw [Set.indicator_of_mem (hw : ω ∈ Gᶜ)]
    have hl : S ω - t ≤ (S ω)^2/t := by
      rw [le_div_iff₀ ht']
      nlinarith only [sq_nonneg (S ω - t),sq_nonneg t,sq_nonneg (S ω)]
    linarith only [hbad ω hw,ht,hl]
  have hi := integral_mono (hf.add hu)
    ((hy.add (hs.div_const t)).add ((integrable_const (2*t)).indicator hG.compl)) hall
  rw [integral_add' hf hu,integral_add' (hy.add (hs.div_const t))
    ((integrable_const (2*t)).indicator hG.compl),integral_add' hy (hs.div_const t),
    integral_div,integral_indicator_const _ hG.compl,smul_eq_mul,he] at hi
  have hd : 0 < D := by linarith
  have h₁ : (∫ ω, (S ω)^2 ∂μ) / t ≤ 8*R/D^10 := by
    rw [div_le_iff₀ ht']
    exact hv.trans_eq (by unfold t; field_simp)
  have h₂ : μ.real Gᶜ * (2*t) ≤ 2*R/D^10 := by
    refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 2*t)).trans_eq ?_
    unfold t
    field_simp
  simp only [div_eq_mul_inv] at hi h₁ h₂ ⊢
  linarith only [hi,h₁,h₂]

theorem Regime.excess (r : Regime D k m a h δ) (hD : 1 ≤ D)
    (hz : iIndepFun Z μ) (hm : ∀ j, Measurable (Z j))
    (hl : ∀ j l, μ.real {ω | Z j ω = l} = generationMass a l) :
    (h : ℝ) * √((k : ℝ) * a * m * δ) / 192 - 10 * k * m / D ^ 10 ≤
      ∫ ω, (∑ i ∈ range k, (r.window.child (threshold k m) (array Z ω) i : ℝ)) - m ∂μ := by
  let w := r.window
  let u := threshold k m
  let G := success Z k m h δ u
  have hG : MeasurableSet G := measurable_success k h δ u (freshRows m hz hm hl)
  have hk : 1 ≤ (k : ℝ) := by exact_mod_cast w.pos
  have ha : (a : ℝ) ≤ m := by
    exact_mod_cast (Nat.le_mul_of_pos_left a w.pos).trans r.roots
  have ham : (a : ℝ) ≤ (k : ℝ)*m := ha.trans (le_mul_of_one_le_left (by positivity) hk)
  have hR : 0 < (k : ℝ) * m := lt_of_lt_of_le (by exact_mod_cast r.child) ham
  have hint (i : ℕ) (hi : i ∈ range k) :
      Integrable (fun ω => (w.child u (array Z ω) i : ℝ)) μ := by
    refine (integrable_const ((2*m : ℕ) : ℝ)).mono'
      (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (r.child_meas hm i)).aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
    intro ω
    rw [Real.norm_of_nonneg (by positivity)]
    exact_mod_cast r.child_le (array Z ω) i (mem_range.mp hi)
  have hf (i : ℕ) (hi : i ∈ range (scanLength h)) :
      Integrable (G.indicator (w.schedule.plan.reward Z i)) μ :=
    (w.schedule.plan.reward_gain (w.schedule.disjoint (w.pos.trans_le w.roots) w.amplitude)
      (mem_range.mp hi) hz hm hl r.child (w.enough r.roots (mem_range.mp hi))).1.indicator hG
  obtain ⟨hu,he⟩ := unread_noise (box k m) (w.keep u) hz hm hl
    (fun p _ => w.measurable_keep u p) (fun p _ => w.keep_congr u p)
  obtain ⟨hs,hv⟩ := grid_sum_second (box k m) hz hm hl
  rw [mul_assoc (10 : ℝ)]
  refine (sub_le_sub (r.successful_gain hz hm hl) (le_refl _)).trans (charge_failure hG hR hD
    (r.failure hz hm hl) ((integrable_finsetSum _ hint).sub (integrable_const (m : ℝ)))
    (integrable_finsetSum _ hf) hu hs he ?_ ?_ ?_)
  · rw [hv]
    simp [box]
    nlinarith only [mul_le_mul_of_nonneg_right ham hR.le]
  · intro ω hω
    have hg : w.good u (array Z ω) := by
      intro i hi
      rw [w.count_eq]
      exact w.chosen_error hω hi
    unfold G u at hω
    simp only [Set.indicator_of_mem hω]
    erw [w.sum_child hg (le_refl _)]
    change _ + _ ≤ (m : ℝ) + (∑ i ∈ range (scanLength h), w.schedule.plan.reward Z i ω) + _ - m
    exact le_of_eq (by ring_nf; rfl)
  · intro ω hω
    unfold G u at hω
    simp only [Set.indicator_of_notMem hω, sum_const_zero, zero_add]
    refine le_trans (b := ∑ p ∈ box k m, (Z p ω : ℝ)) (sum_le_sum fun p _ => ?_) ?_
    · split <;> simp
    · have hmk : (m : ℝ) ≤ (k : ℝ)*m := le_mul_of_one_le_left (by positivity) hk
      apply le_add_of_nonneg_left
      rw [sub_add]
      exact sub_nonneg.mpr ((sub_nonpos.mpr hmk).trans (by positivity))

/-- Child-density gain, averaged over the blocks. -/
theorem Regime.mean (r : Regime D k m a h δ) (hD : 1 ≤ D)
    (hz : iIndepFun Z μ) (hm : ∀ j, Measurable (Z j))
    (hl : ∀ j l, μ.real {ω | Z j ω = l} = generationMass a l) :
    ((h : ℝ) * √((k : ℝ) * a * m * δ) / 192 - 10 * k * m / D ^ 10) / (k * a) ≤
      ∫ ω, (∑ i ∈ range k, ((r.window.child (threshold k m) (array Z ω) i : ℝ) / a - D)) /
        (k : ℝ) ∂μ := by
  have ha : 0 < (a : ℝ) := by exact_mod_cast r.child
  have hk : 0 < (k : ℝ) := by exact_mod_cast r.window.pos
  refine (div_le_div_of_nonneg_right (r.excess hD hz hm hl) (by positivity)).trans_eq ?_
  rw [← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [sum_sub_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul, r.density]
  field_simp

end KiwiLean.P5a.Query
