import KiwiLean.P4a.PricePairing
import KiwiLean.P4a.MovingFold
import KiwiLean.P4a.MovingFinalBlock

/-! The exact survival probability with a final piece of arbitrary
duration. Its price uses a single marginal, even when the duration is
zero or the terminal observation index type is empty. -/
namespace KiwiLean.P4a.Moving
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure S} {Z : ℝ → Ω → S} {g : S → ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

theorem terminalOne_lift {f : Lp ℝ 2 μ} (hf : 0 ≤ f) :
    (∫⁻ x, liftPos f x ∂μ).toReal = ⟪terminalOne μ,f⟫ := by
  have hn := (Lp.coeFn_nonneg _).mpr hf
  rw [L2.inner_def]
  have hi : (∫ x, inner ℝ (terminalOne μ x) (f x) ∂μ) = ∫ x, f x ∂μ := by
    apply integral_congr_ae
    filter_upwards [terminalOne_ae μ] with x hx
    rw [hx,Real.inner_apply,one_mul]
  rw [hi,integral_eq_lintegral_of_nonneg_ae hn (Lp.stronglyMeasurable f).aestronglyMeasurable]
  rfl

theorem product_nonneg {K : ℕ → S × S → ℝ}
    {T : ℕ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hK : ∀ j, KernelAction μ (K j) (T j)) (n : ℕ) {f : Lp ℝ 2 μ} (hf : 0 ≤ f) :
    0 ≤ BlockProduct.product T n f := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    rw [BlockProduct.product]
    exact ih ((hK n).pos_price hf).1

variable [Add S] [MeasurableAdd₂ S]

theorem prefix_terminal {ι : ℕ → Type} [∀ j, Countable (ι j)] {κ : Type} [Countable κ]
    (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ s, Measurable (Z s)) (hl : ∀ s, HasLaw (Z s) μ P) (hg : Measurable g)
    (q b : ∀ j, ι j → ℝ) (hq : ∀ j i, q j i ∈ Icc 0 1)
    (K : ℕ → S × S → ℝ) (T : ℕ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (hK : ∀ j, KernelAction μ (K j) (T j))
    (hp : ∀ j : ℕ, (P.restrict (block Z g (q j) (b j) j)).map
      (fun ω ↦ (Z j ω,Z ((j:ℝ)+1) ω)) =
        (μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (K j p)))
    (n : ℕ) (r d : κ → ℝ) (hr : ∀ i, 0 ≤ r i)
    {v : Lp ℝ 2 μ} (hv : 0 ≤ v)
    (hd : (P.restrict (block Z g r d n)).map (Z n) = μ.withDensity (liftPos v)) :
    P.real (prefixEvent Z g q b n ∩ block Z g r d n) =
      ⟪terminalOne μ,BlockProduct.product T n v⟫ := by
  obtain ⟨W,hW,he⟩ := prior_prefix (Z := Z) hg q b (fun j i ↦ (hq j i).2) n
  have hw := terminal_weight hm hs hZ hl hg r d hr n (liftPos_meas v) hd hW
  have hh := prefix_meas hZ hg q b n
  have ha : (∫⁻ ω in block Z g r d n, W (prior Z n ω) ∂P) =
      P (prefixEvent Z g q b n ∩ block Z g r d n) := by
    simp_rw [he]
    rw [lintegral_indicator hh,Measure.restrict_restrict hh]
    simp
  have hb : (∫⁻ ω, W (prior Z n ω) * liftPos v (Z n ω) ∂P) =
      ∫⁻ ω in prefixEvent Z g q b n, liftPos v (Z n ω) ∂P := by
    rw [← lintegral_indicator hh]
    apply lintegral_congr
    intro ω
    rw [he]
    by_cases h : ω ∈ prefixEvent Z g q b n
    · rw [indicator_of_mem h,indicator_of_mem h,one_mul]
    · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]
  rw [Measure.real,← ha,hw,hb,prefix_product hm hs hZ hl hg q b hq K T hK hp n v hv]
  exact terminalOne_lift (product_nonneg hK n hv)

#print axioms terminalOne_lift
#print axioms product_nonneg
#print axioms prefix_terminal
end
end KiwiLean.P4a.Moving
