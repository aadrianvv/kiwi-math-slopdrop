import KiwiLean.P4a.MovingTransfer
import KiwiLean.P4a.MovingDual
import KiwiLean.P4a.MovingOperator
import KiwiLean.P4a.PerronRateBlock
import KiwiLean.P4a.PerronKernel
import KiwiLean.P4a.WindowDensity

/-! Spectral comparison and integration of the final partial interval.
The rate comes from the positive eigenvalue of these very kernels. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace
noncomputable section

variable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} {Z : ℝ → Ω → E}
    {X : ℝ → Ω → ℝ} {g : E → ℝ} {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    {H ε C : ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]

theorem log_of_killed
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (hX : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hc : ∀ ω, Continuous (fun t ↦ X t ω))
    (hst : StationaryState Z P) (hz : ∀ t, Measurable (Z t))
    (hl : ∀ t, HasLaw (Z t) μ P) (hg : Measurable g)
    (he : ∀ t, X t =ᵐ[P] g ∘ Z t)
    (hs : SuperDensity (μ.prod μ) (P.map (pair Z 0 1)))
    (hε : 0 < ε) (hC : 0 ≤ C)
    {K : ℝ → E × E → ℝ}
    (hK : KilledKernel Z g P (μ.restrict (negative g)) K)
    (hFlow : Perron.Flow (fun t ↦ kernelOp (μ.restrict (negative g)) (K t)))
    (hPriced : Perron.Priced (fun t ↦ kernelOp (μ.restrict (negative g)) (K t)) H)
    (p : ℝ → ℝ) (A : ℕ → Set Ω) (V : ℕ → ℝ → Set Ω)
    (hA : ∀ n : ℕ, admissible X P ε C n 1 (A n))
    (hV : ∀ (n : ℕ) s, 0 ≤ s → s < 1 → admissible X P ε C n s (V n s))
    (hp : ∀ (n : ℕ) s, 0 < n → 0 ≤ s → s < 1 →
      p (n+s) = ⟪terminalOne μ,BlockProduct.product
        (fun j : ℕ ↦ transition P (pair Z j 1) μ (A j)) n
        (terminal (hz n) (hl n).map_eq (V n s))⟫) :
    ∃ B δ L : ℝ, 0 ≤ B ∧ 0 < δ ∧
      ∀ᶠ t in atTop, |exp ((1-H)*t) * p t - L| ≤ B*exp (-δ*t) := by
  let D := negative g
  have hd : MeasurableSet D := measurableSet_lt hg measurable_const
  have hn : ∀ᵐ ω ∂P, g (Z 0 ω) ≠ 0 := by
    filter_upwards [output_boundary hJ h₀ h₁ 0,(hX 0).trans (he 0)] with ω hw hw'
    exact hw'.symm.trans_ne hw
  obtain ⟨B,a,U,d,hB,ha,hU,hd',hbound,hterm⟩ :=
    block_estimates hJ h₀ h₁ hX hc hst hz hl hg he hs hε hC
  obtain ⟨R,b,f,w,hR,hb,hb',_,_,_,hr,hpow,hw,_⟩ :=
    hFlow.priced_block hPriced (extend_inner (μ := μ) hd) (trim_bound D)
  let T (n : ℕ) := transition P (pair Z n 1) μ (A n)
  let T₀ := inflate hd (kernelOp (μ.restrict D) (K 1))
  let L := (innerSL ℝ (extend hd w)).smulRight (extend hd f)
  let v (n : ℕ) (s : ℝ) := terminal (hz n) (hl n).map_eq (V n s)
  let u (_ : ℕ) (s : ℝ) := terminal (hz 0) (hl 0).map_eq (window Z g (grid s) 0)
  have heq : transition P (pair Z 0 1) μ (window Z g (grid 1) 0) = T₀ := by
    refine transition_restricted hd (hK.meas 1 zero_lt_one) (hK.mem 1 zero_lt_one)
      (hK.action 1 zero_lt_one).nonneg ?_
    unfold pair
    rw [zero_add]
    exact hK.law 1 zero_lt_one
  have hL (x : Lp ℝ 2 μ) : L x = ⟪extend hd w,x⟫ • extend hd f := rfl
  refine operator_log_expansion p T T₀ L (project hd) (terminalOne μ) (terminalOne μ) v u
    (θ := 1-H) (sub_nonneg.mpr h₁.le) ha hb hb' hB.le hU.le hR.le
    hr hpow ?_ ?_ (fun _ _ _ _ ↦ terminal_norm _ _ _) ?_ hd' ?_ hp
  · intro n
    rw [← heq]
    exact hbound n (Nat.cast_nonneg n) _ (hA n)
  · apply ContinuousLinearMap.ext
    intro x
    exact (left_projects hd hL x).symm
  · intro n s hsn _
    apply left_value hL
    exact terminal_dual hz (hl 0).map_eq hg hn hd rfl hK.meas hK.mem
      (fun t ht ↦ (hK.action t ht).nonneg) hK.law hw hsn
  intro n s hsn hsu
  rw [project_apply]
  exact hterm n (Nat.cast_nonneg n) s hsn hsu.le _ (hV n s hsn hsu)

#print axioms log_of_killed
end
end KiwiLean.P4a.Moving
