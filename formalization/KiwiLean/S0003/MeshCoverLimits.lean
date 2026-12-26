import KiwiLean.S0003.CoverLimits
import KiwiLean.S0003.WindowBounds

/-! Continuum cover-time limits from mesh estimates. Neither tail nor
almost sure finiteness of the continuum passage time is an input. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

variable {M Ω ι α : Type*} [PseudoMetricSpace M] [MeasurableSpace Ω] [LinearOrder α]
  {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
  {X : ι → Ω → ℝ → M} {r a : ι → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
  {d : ℕ} {A : ℝ}

theorem mesh_cover_limits (hd : 0 < d) (hr : Tendsto r l (𝓝[>] 0)) (scale : ∀ᶠ i in l, 0 < a i)
    (test : ∀ x : ℝ, Tested α P X (fun i => (center d A (r i) + x) / a i) r l (exp (-x)))
    (strict : Bool)
    {Y : ι → Ω → ℝ} (eq : ∀ i, Y i = fluctuation d A (X i) (r i) (a i) strict)
    (m : ∀ i, Measurable (Y i)) {C : ℝ} (hC : 0 ≤ C)
    (lower : ∀ q : ℝ, 0 < q → ∃ K : ℝ, ∀ᶠ i in l, ∀ t > 0, t ≤ center d A (r i) / 2 →
      Tail.Lower α (P i) (X i) d A (r i) (a i) C t (K * log (1/r i) ^ (-q)))
    (upper : ∀ᶠ i in l, Tail.Upper α (P i) (X i) d A (r i) (a i) C) :
    (∀ x, Tendsto (fun i => (P i).real {w | Y i w ≤ x}) l (𝓝 (gumbelCDF x))) ∧
    (∀ p : ℝ, 0 < p → Tendsto (fun i => ∫ w, |Y i w| ^ p ∂P i) l
      (𝓝 (∫ t, |Gumbel.value t| ^ p ∂Gumbel.law))) ∧
    Tendsto (fun i => ∫ w, Y i w ∂P i) l (𝓝 Real.eulerMascheroniConstant) ∧
    Tendsto (fun i => variance (Y i) (P i)) l (𝓝 (π^2/6)) := by
  have high := (center_large hd hr A).eventually (eventually_ge_atTop (0:ℝ))
  have ready : ∀ᶠ i in l, (∀ᵐ w ∂P i, (times (X i) (r i) strict w).Nonempty) ∧
      ∀ t > 0, (P i).real {w | t < Y i w} ≤ C * exp (-(1/2*t)) := by
    filter_upwards [upper,scale,high] with i h ha hb
    rw [eq i]
    exact h.bounds strict ha hb
  refine cover_limits hd hr scale test strict (ready.mono fun _ h => h.1)
    eq m (by norm_num : (0:ℝ) < 1/2) hC ?_ (ready.mono fun _ h => h.2)
  intro q hq
  obtain ⟨K,h⟩ := lower q hq
  refine ⟨K,?_⟩
  filter_upwards [h,scale,ready] with i hi ha hready
  intro t ht size
  rw [eq i]
  exact (hi t ht size).bound strict ha ht hready.1

#print axioms mesh_cover_limits
end KiwiLean.S0003
