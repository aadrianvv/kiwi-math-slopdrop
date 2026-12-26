import KiwiLean.R406.FactorProduct

/-! The enumeration by repeated removal escapes every disk even without an order assumption. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace PositiveRoots
variable (G : PositiveRoots)

theorem escapes : Tendsto G.roots atTop atTop := by
  by_cases u : ∀ M : ℝ, ∃ n, M ≤ G.roots n
  · exact tendsto_atTop.2 fun M => (u M).elim fun n h =>
      (eventually_ge_atTop n).mono fun _ e => h.trans (G.roots_mono e)
  push Not at u
  obtain ⟨R,H⟩ := u
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) (2*R)).exists_bound_of_continuousOn
    G.entire.continuous.continuousOn
  have gp := norm_pos_iff.mpr G.origin
  obtain ⟨M,mp,mb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (B / ‖G.f 0‖)))).exists
  have b (n : ℕ) (z : ℂ) (hz : ‖z‖ = 2*G.roots n) :
      ‖G.f z‖ ≤ ‖G.f 0‖ * Real.exp M := by
    refine (hB z (mem_closedBall_zero_iff.mpr (by linarith [H n]))).trans ?_
    rw [mul_comm]
    exact (div_le_iff₀ gp).mp mb
  let r := G.roots 0 / 2
  have p := G.roots_pos 0
  have rp : 0 < r := half_pos p
  let L := ‖G.f 0‖ * Real.exp (-(2*M))
  have lp : 0 < L := mul_pos gp (Real.exp_pos _)
  have s : Summable (fun n => (G.roots n)⁻¹) := by
    apply summable_of_sum_range_le (c := (‖G.f (-r)‖ / L) / r)
      (fun n => (inv_pos.mpr (G.roots_pos n)).le)
    intro n
    have a : 2*r ≤ G.roots n := by
      unfold r
      linarith [G.roots_mono (Nat.zero_le n)]
    have eq : ‖(-(r:ℂ))‖ = r := by rw [norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos rp]
    obtain ⟨f,h⟩ := G.tail_log n mp (b n)
    obtain ⟨e,bd⟩ := h (-r) (by rw [eq];linarith)
    rw [eq,le_div_iff₀ (by linarith : 0 < G.roots n - r)] at bd
    have w : ‖f (-r)‖ ≤ 2*M :=
      by nlinarith [norm_nonneg (f (-r))]
    have low : L ≤ ‖(G.tail n).f (-r)‖ := by
      rw [e,norm_mul,Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith [neg_le_abs (f (-r)).re,Complex.abs_re_le_norm (f (-r))])) gp.le
    rw [le_div_iff₀ rp,mul_comm,le_div_iff₀ lp,G.product_neg n rp]
    exact mul_le_mul ((le_add_of_nonneg_left zero_le_one).trans (G.sum_le_product n rp)) low
      lp.le (Finset.prod_nonneg (fun i _ =>
        add_nonneg zero_le_one (mul_nonneg rp.le (inv_pos.mpr (G.roots_pos i)).le)))
  have t : Tendsto (fun n => (G.roots n)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨s.tendsto_atTop_zero,
      Eventually.of_forall (fun n => inv_pos.mpr (G.roots_pos n))⟩
  simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp t

end PositiveRoots
end KiwiLean.R406
