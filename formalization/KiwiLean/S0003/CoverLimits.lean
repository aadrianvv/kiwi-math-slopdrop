import KiwiLean.S0003.GumbelVariance
import KiwiLean.S0003.CoverMoments

/-! Joint distribution, absolute moments, mean shift and variance for the centered cover time. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

variable {M Ω ι α : Type*} [PseudoMetricSpace M] [MeasurableSpace Ω] [LinearOrder α]
  {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
  {X : ι → Ω → ℝ → M} {r a : ι → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
  {d : ℕ} {A : ℝ}

theorem cover_limits (hd : 0 < d) (hr : Tendsto r l (𝓝[>] 0)) (scale : ∀ᶠ i in l, 0 < a i)
    (test : ∀ x : ℝ, Tested α P X (fun i => (center d A (r i) + x) / a i) r l (exp (-x)))
    (strict : Bool)
    (finite : ∀ᶠ i in l, ∀ᵐ w ∂P i, (times (X i) (r i) strict w).Nonempty)
    {Y : ι → Ω → ℝ} (eq : ∀ i, Y i = fluctuation d A (X i) (r i) (a i) strict)
    (m : ∀ i, Measurable (Y i)) {C c : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (left : ∀ q : ℝ, 0 < q → ∃ K : ℝ, ∀ᶠ i in l, ∀ t > 0, t ≤ center d A (r i) / 2 →
      (P i).real {w | Y i w ≤ -t} ≤ C * exp (-(c*t)) + K * log (1/r i) ^ (-q))
    (right : ∀ᶠ i in l, ∀ t > 0, (P i).real {w | t < Y i w} ≤ C * exp (-(c*t))) :
    (∀ x, Tendsto (fun i => (P i).real {w | Y i w ≤ x}) l (𝓝 (gumbelCDF x))) ∧
    (∀ p : ℝ, 0 < p → Tendsto (fun i => ∫ w, |Y i w| ^ p ∂P i) l
      (𝓝 (∫ t, |Gumbel.value t| ^ p ∂Gumbel.law))) ∧
    Tendsto (fun i => ∫ w, Y i w ∂P i) l (𝓝 Real.eulerMascheroniConstant) ∧
    Tendsto (fun i => variance (Y i) (P i)) l (𝓝 (π^2/6)) := by
  have law (x) : Tendsto (fun i => (P i).real {w | Y i w ≤ x}) l (𝓝 (gumbelCDF x)) := by
    simp only [eq]
    exact gumbel_limit hd hr scale test strict finite x
  have hL := (radius_log hr).eventually (eventually_gt_atTop 0)
  obtain ⟨_,h₂⟩ := left ((1:ℝ)*2) (by norm_num)
  have ht := Gumbel.mean_limit hc (by positivity : 0 < (d:ℝ)+1) hC m law hL
    (B := fun i => center d A (r i))
    (by
      filter_upwards [hL,(center_ratio hd hr A).eventually
        (gt_mem_nhds (show (d:ℝ) < d + 1 by linarith))] with i hi h
      exact (div_le_iff₀ hi).mp h.le)
    (by
      filter_upwards [scale,finite] with i hi h
      filter_upwards [h] with w hw
      have low : 0 ≤ sInf (times (X i) (r i) strict w) := le_csInf hw (fun _ hv => hv.1)
      rw [eq,fluctuation]
      linarith [mul_nonneg hi.le low]) h₂ right
  refine ⟨law,?_,ht,?_⟩
  · intro p hp
    obtain ⟨_,hk⟩ := left (p*2) (by positivity)
    rw [(Gumbel.absolute hp).2]
    exact (cover_moments hd hr scale test strict finite eq m hp hc hC hk right).2
  · obtain ⟨_,hk⟩ := left ((2:ℝ)*2) (by norm_num)
    have hp : (0:ℝ) < 2 := by norm_num
    obtain ⟨hi,h⟩ := cover_moments hd hr scale test strict finite eq m hp hc hC hk right
    rw [← (Gumbel.absolute hp).2] at h
    simp only [Gumbel.square] at hi h
    have H := h.sub (ht.pow 2)
    rw [Gumbel.second_moment, add_sub_cancel_left] at H
    refine H.congr' ?_
    filter_upwards [hi] with i hsq
    exact (variance_eq_sub ((memLp_two_iff_integrable_sq (m i).aestronglyMeasurable).mpr hsq)).symm

#print axioms cover_limits

end KiwiLean.S0003
