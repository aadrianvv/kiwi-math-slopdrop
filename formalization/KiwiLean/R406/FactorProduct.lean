import KiwiLean.R406.FactorSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Genus-zero factorization with an ordered enumeration including repeated positive roots. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace PositiveRoots
variable (G : PositiveRoots)

theorem roots_tendsto (h : MinimalType G.f) : Tendsto G.roots atTop atTop := by
  have t : Tendsto (fun n => (G.roots n)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(G.reciprocal_sum h).tendsto_atTop_zero,
      Eventually.of_forall (fun n => inv_pos.mpr (G.roots_pos n))⟩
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
  have lim : Tendsto (fun n => 4 * M / G.roots n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (G.roots_tendsto h)
  change ∀ᶠ n in atTop, (G.tail n).f z ∈ s
  filter_upwards [(G.roots_tendsto h).eventually (eventually_ge_atTop (2 * ‖z‖)),
    lim.eventually (gt_mem_nhds ep)] with n hn small
  obtain ⟨w,ew,hw⟩ := B n z hn
  rw [ew]
  apply bd
  rw [mem_ball_zero_iff]
  have eq : ε * (16 * (‖z‖ + 1)) = δ := div_mul_cancel₀ _ (by positivity)
  change 4 * M / G.roots n < ε at small
  nlinarith [norm_nonneg z]

theorem genus_zero (h : MinimalType G.f) (z : ℂ) :
    HasProd (fun i => 1 - z / (G.roots i:ℂ)) (G.f z / G.f 0) := by
  let f := fun i => 1 - z / (G.roots i:ℂ)
  have m : Multipliable f := by
    simp only [f,sub_eq_add_neg]
    apply multipliable_one_add_of_summable
    refine ((G.reciprocal_sum h).mul_left ‖z‖).congr fun i => ?_
    rw [norm_neg,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (G.roots_pos i),div_eq_mul_inv]
  have t := m.tendsto_prod_tprod_nat.mul (G.tail_limit h z)
  have c : Tendsto (fun n => (∏ i ∈ Finset.range n, f i) * (G.tail n).f z)
      atTop (𝓝 (G.f z)) := tendsto_const_nhds.congr (fun n => G.tail_product n z)
  have e := (eq_div_iff G.origin).mpr (tendsto_nhds_unique t c)
  rw [←e]
  exact m.hasProd

end PositiveRoots

theorem positive_genus_zero {g : ℂ → ℂ} (entire : Differentiable ℂ g)
    (ray : ∀ z, g z = 0 → ∃ x : ℝ, 0 < x ∧ z = x) (many : Set.Infinite {z | g z = 0})
    (growth : MinimalType g) :
    ∃ E : ℕ → ℝ, (∀ n, 0 < E n) ∧ Monotone E ∧ Summable (fun n => (E n)⁻¹) ∧
      ∀ z : ℂ, HasProd (fun n => 1 - z / (E n : ℂ)) (g z / g 0) := by
  let G : PositiveRoots := ⟨g,entire,ray,many⟩
  exact ⟨G.roots,G.roots_pos,G.roots_mono,G.reciprocal_sum growth,G.genus_zero growth⟩

#print axioms positive_genus_zero
end KiwiLean.R406
