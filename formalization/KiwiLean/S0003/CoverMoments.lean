import KiwiLean.S0003.Fluctuation
import KiwiLean.S0003.TailMoments

/-! Absolute moments follow from the half-window bounds at the exact centering. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology

variable {M Ω ι α : Type*} [PseudoMetricSpace M] [MeasurableSpace Ω] [LinearOrder α]
  {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
  {X : ι → Ω → ℝ → M} {r a : ι → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
  {d : ℕ} {A : ℝ}

theorem cover_moments (hd : 0 < d) (hr : Tendsto r l (𝓝[>] 0)) (scale : ∀ᶠ i in l, 0 < a i)
    (test : ∀ x : ℝ, Tested α P X (fun i => (center d A (r i) + x) / a i) r l (exp (-x)))
    (strict : Bool)
    (finite : ∀ᶠ i in l, ∀ᵐ w ∂P i, (times (X i) (r i) strict w).Nonempty)
    {Y : ι → Ω → ℝ} (eq : ∀ i, Y i = fluctuation d A (X i) (r i) (a i) strict)
    (m : ∀ i, Measurable (Y i)) {p C K c : ℝ} (hp : 0 < p) (hc : 0 < c) (hC : 0 ≤ C)
    (left : ∀ᶠ i in l, ∀ t > 0, t ≤ center d A (r i) / 2 →
      (P i).real {w | Y i w ≤ -t} ≤ C * exp (-(c*t)) + K * log (1/r i) ^ (-(p*2)))
    (right : ∀ᶠ i in l, ∀ t > 0, (P i).real {w | t < Y i w} ≤ C * exp (-(c*t))) :
    (∀ᶠ i in l, Integrable (fun w => |Y i w| ^ p) (P i)) ∧
    Tendsto (fun i => ∫ w, |Y i w| ^ p ∂P i) l (𝓝 (Tail.moment gumbelCDF p)) := by
  have H := (radius_log hr).eventually (eventually_gt_atTop 0)
  refine Tail.absolute_moment hp hc (by positivity : 0 < (d:ℝ)+1) hC m ?_ H ?_ ?_ left right
  · intro s
    simp only [eq]
    exact gumbel_limit hd hr scale test strict finite s
  · filter_upwards [H, (center_ratio hd hr A).eventually
      (gt_mem_nhds (show (d:ℝ) < d + 1 by linarith))] with i hi h
    exact (div_le_iff₀ hi).mp h.le
  · filter_upwards [scale,finite] with i hi h
    filter_upwards [h] with w hw
    have low : 0 ≤ sInf (times (X i) (r i) strict w) := le_csInf hw (fun _ hv => hv.1)
    rw [eq,fluctuation]
    linarith [mul_nonneg hi.le low]

#print axioms cover_moments

end KiwiLean.S0003
