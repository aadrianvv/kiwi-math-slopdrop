import KiwiLean.R007.ExactCompensatedKernel

/-! The local two-ordinary-partition kernel needs only one weak limit on
three real coordinates. No joint convergence assumption, terminal bridge
limit or residual tightness estimate for the weighted product is needed. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT Temperature SharedIncoming
open scoped ENNReal Topology BoundedContinuousFunction

def lowIntegral (ν : FiniteMeasure LowTriple) {K : Arrival → ℝ}
    (kc : Continuous K) (kp : ∀ q, 0 < K q) (x y : ℝ) : ℝ :=
  ∫ z, compensatedKernel kc kp x y (|2 * (x - y)| + 1) z ∂(ν.prod ν).toMeasure

theorem lowIntegral_pos {ν : FiniteMeasure LowTriple} (hn : ν ≠ 0) {K : Arrival → ℝ}
    (kc : Continuous K) (kp : ∀ q, 0 < K q) (x y : ℝ) : 0 < lowIntegral ν kc kp x y := by
  let g := compensatedKernel kc kp x y (|2 * (x - y)| + 1)
  have gp (z) : 0 < g z := compensatedKernel_pos _ _ _ _ _ z
  have int : Integrable g (ν.prod ν).toMeasure :=
    Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖ (ae_of_all _ g.norm_coe_le_norm)
  apply (integral_pos_iff_support_of_nonneg (fun z => (gp z).le) int).mpr
  rw [show Function.support g = univ by ext z; exact iff_of_true (gp z).ne' (mem_univ z)]
  apply Measure.measure_univ_pos.mpr
  have p := ν.mass_nonzero_iff.mpr hn
  have sq : ν.prod ν ≠ 0 := (ν.prod ν).mass_nonzero_iff.mp
    (by rw [FiniteMeasure.mass_prod]; exact mul_ne_zero p p)
  exact fun H => sq (FiniteMeasure.toMeasure_injective H)

theorem weighted_pair_limit {θ : ℝ} {ν : FiniteMeasure LowTriple} (hn : ν ≠ 0)
    (weak : Tendsto (weightedQuarterLaw θ) atTop (𝓝 ν)) {K : Arrival → ℝ}
    (kc : Continuous K) (kp : ∀ q, 0 < K q) (ku : UniformLatePrice K)
    {x y : ℝ} {d e : ℕ → ℕ}
    (dx : Tendsto (fun n => loc (temperature n) (d n)) atTop (𝓝 x))
    (ey : Tendsto (fun n => loc (temperature n) (e n)) atTop (𝓝 y)) :
    Tendsto (fun n => trueScaledPair θ n (d n) (e n)) atTop (𝓝 (lowIntegral ν kc kp x y)) := by
  have w : Tendsto (fun n => (weightedQuarterSquare θ n).map (quarterTriples n))
      atTop (𝓝 (ν.prod ν)) :=
    (finite_square_weak hn weak).congr fun n => (weighted_triples_product θ n).symm
  let B := |2 * (x - y)| + 1
  let g := compensatedKernel kc kp x y B
  have bound : ∀ᶠ n in atTop, ∀ z, |tiltedLate d e n z - g (quarterTriples n z)| ≤
      dampingCap B := by
    filter_upwards [compensated_typical dx ey] with n b
    intro z
    have gn : 0 ≤ g (quarterTriples n z) := (compensatedKernel_pos _ _ _ _ _ _).le
    have gu : g (quarterTriples n z) ≤ dampingCap B := compensatedKernel_le _ _ _ _ _ _
    have hi : tiltedLate d e n z ≤ dampingCap B := (b z).2
    exact abs_le.mpr ⟨by linarith only [gu, (b z).1], by linarith only [gn, hi]⟩
  have H := weak_realized_price (weightedQuarterSquare θ) quarterTriples
    (fun _ => measurable_of_countable _) (ν.prod ν) w (tiltedLate d e)
    (fun _ => measurable_of_countable _) g (dampingCap_pos B) bound
    (compensated_on_realized kc kp ku dx ey)
  apply H.congr'
  filter_upwards [typical_quarter_side d dx, typical_quarter_side e ey] with n a b
  have E := low_product_price θ n (lateWidth n (d n)) (lateWidth n (e n)) a.2.2.1
  rw [a.2.2.2, b.2.2.2] at E
  exact E.symm

theorem joint_kernel_from_weighted {θ : ℝ} (h : QuarterWeightedLimit θ) :
    ∃ f : ℝ → ℝ → ℝ, (∀ x y, 0 < f x y) ∧ JointLocalKernel θ f := by
  obtain ⟨ν, hn, weak⟩ := h
  obtain ⟨K, kc, kp, ku⟩ := exists_uniform_late_price
  refine ⟨lowIntegral ν kc kp, lowIntegral_pos hn kc kp, ?_⟩
  intro x y
  exact weighted_pair_limit hn weak kc kp ku
    (indexedSide_loc temperature temperature_pos temperature_large x)
    (indexedSide_loc temperature temperature_pos temperature_large y)

#print axioms joint_kernel_from_weighted
end KiwiLean.R007.BlockFourier.MacroBridge
