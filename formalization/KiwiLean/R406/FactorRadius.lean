import KiwiLean.R406.FactorLeft
import KiwiLean.R406.FactorPairedLog

/-! The reciprocal radii are summable and the paired remainder converges to the value at zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate

namespace Fold

namespace Paired
variable {u : ℂ} (G : Paired u)
theorem reciprocal_sum (h : MinimalType G.f) : Summable (fun n => (G.E n)⁻¹) := by
  obtain ⟨M,mp,B⟩ := G.tail_remainder h zero_lt_one
  let r := G.E 0 / 2
  have p := G.positive 0
  have rp : 0 < r := half_pos p
  let C := (4 * M / G.E 0 + 8 * 1) * r
  let L := ‖G.f 0‖ * Real.exp (-C)
  have lp : 0 < L := mul_pos (norm_pos_iff.mpr G.origin) (Real.exp_pos _)
  apply summable_of_sum_range_le (c := (‖G.f (-r)‖ / L) / (r*u.re))
    (fun n => (inv_pos.mpr (G.positive n)).le)
  intro n
  have b := G.mono (Nat.zero_le n)
  have eq : ‖(-(r:ℂ))‖ = r := by rw [norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos rp]
  obtain ⟨w,ew,hw⟩ := B n (-r) (by rw [eq]; unfold r; linarith)
  rw [eq] at hw
  have hwc : ‖w‖ ≤ C := hw.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (div_le_div_of_nonneg_left (by positivity) p b) _) rp.le)
  have low : L ≤ ‖(G.tail n).f (-r)‖ := by
    rw [ew,norm_mul,Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [neg_le_abs w.re,Complex.abs_re_le_norm w])) (norm_nonneg _)
  rw [le_div_iff₀ (mul_pos rp G.right),mul_comm,le_div_iff₀ lp,G.finite_product n (-(r:ℂ)),norm_mul,norm_prod]
  exact mul_le_mul ((le_add_of_nonneg_left zero_le_one).trans (G.sum_control n rp)) low
    lp.le (Finset.prod_nonneg (fun _ _ => norm_nonneg _))

theorem radii_tendsto (h : MinimalType G.f) : Tendsto G.E atTop atTop := by
  have t : Tendsto (fun n => (G.E n)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(G.reciprocal_sum h).tendsto_atTop_zero,
      Eventually.of_forall (fun n => inv_pos.mpr (G.positive n))⟩
  simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp t

theorem tail_limit (h : MinimalType G.f) (z : ℂ) :
    Tendsto (fun n => (G.tail n).f z) atTop (𝓝 (G.f 0)) := by
  have t : Tendsto (fun w : ℂ => G.f 0 * exp w) (𝓝 0) (𝓝 (G.f 0)) := by
    simpa using! (continuousAt_const (y := G.f 0) |>.mul (Complex.continuous_exp.continuousAt
      (x := 0))).tendsto
  intro s hs
  obtain ⟨δ,dp,bd⟩ := Metric.mem_nhds_iff.mp (t hs)
  let ε := δ / (16 * (‖z‖ + 1))
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨M,mp,B⟩ := G.tail_remainder h ep
  have lim : Tendsto (fun n => 4 * M / G.E n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (G.radii_tendsto h)
  change ∀ᶠ n in atTop, (G.tail n).f z ∈ s
  filter_upwards [(G.radii_tendsto h).eventually (eventually_ge_atTop (2 * ‖z‖)),
    lim.eventually (gt_mem_nhds ep)] with n hn small
  obtain ⟨w,ew,hw⟩ := B n z hn
  rw [ew]
  apply bd
  rw [mem_ball_zero_iff]
  have eq : ε * (16 * (‖z‖ + 1)) = δ := div_mul_cancel₀ _ (by positivity)
  change 4 * M / G.E n < ε at small
  nlinarith [norm_nonneg z]

end Paired
end Fold
end KiwiLean.R406
