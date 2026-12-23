import KiwiLean.S0012.LevelMass
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! Quantitative deterministic endpoint of the strict-drop theorem. The
probabilistic spine estimates must supply the affinity decay and small-W
cone count; the actual conclusion is a full-mass Borel subset of the GW
boundary with strictly smaller Hausdorff dimension. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

private theorem summable_exp_decay (c : ℝ) (hc : 0<c) : Summable (fun n : ℕ => Real.exp (-c*(n:ℝ))) := by
  have H := summable_geometric_of_lt_one (Real.exp_nonneg (-c)) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  convert H using 1
  funext n
  rw [← Real.exp_nat_mul]
  ring_nf

private theorem sqrt_exp_half (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x/2) := by
  have e : Real.exp x = (Real.exp (x/2))^2 := by rw [pow_two,← Real.exp_add]; ring_nf
  rw [e,Real.sqrt_sq (Real.exp_nonneg _)]

private theorem sqrt_threshold_ratio (α β W : ℝ) (hW : 0<W) (n : ℕ) :
    Real.sqrt (Real.exp (-β*(n:ℝ))/(Real.exp (-α*(n:ℝ))/W)) =
      Real.sqrt W * Real.exp ((α-β)*(n:ℝ)/2) := by
  have e : (-β*(n:ℝ)) - (-α*(n:ℝ)) = (α-β)*(n:ℝ) := by ring
  have h : Real.exp (-β*(n:ℝ))/(Real.exp (-α*(n:ℝ))/W) = W*Real.exp ((α-β)*(n:ℝ)) := by
    rw [← e,Real.exp_sub]
    field_simp
  rw [h,Real.sqrt_mul hW.le,sqrt_exp_half]

private theorem radius_anti : Antitone (fun n : ℕ => ENNReal.ofReal (Real.exp (-(n:ℝ)))) := by
  intro a b hab
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hab)))

/-- The nonstationary affinity estimate and rare-small-W count imply a
strict dimension drop, with the original tree metric and full-measure notion. -/
theorem dimension_drop_of_affinity (T : Tree) (μ U : Measure BoundaryRay) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure U] (hμ : μ (treeBoundary T)ᶜ=0)
    (small : ∀ n : ℕ, Finset (LevelVertex T n))
    (α β c W : ℝ) (_hβ : 0<β) (hW : 0<W) (hc : (α-β)/2<c)
    (hU : ∀ n (v : LevelVertex T n), v∉small n → Real.exp (-α*(n:ℝ))/W≤levelMass U T n v)
    (hAff : ∀ᶠ n : ℕ in atTop, levelAffinity μ U T n ≤ Real.exp (-c*(n:ℝ)))
    (d₁ d₂ : ℝ≥0) (hd₂ : β < (d₂:ℝ))
    (hsmallcost : ∑' n : ℕ, ENNReal.ofReal (((small n).card:ℝ)*Real.exp (-(d₁:ℝ)*(n:ℝ))) ≠ ∞) :
    ∃ B : Set BoundaryRay, MeasurableSet B ∧ μ Bᶜ=0 ∧ dimH B ≤ max (d₁:ℝ≥0∞) (d₂:ℝ≥0∞) := by
  let large (n : ℕ) : Finset (LevelVertex T n) := Finset.univ.filter fun v => Real.exp (-β*(n:ℝ))≤levelMass μ T n v
  let bad (n : ℕ) : Finset (LevelVertex T n) := Finset.univ.filter fun v => v∉small n ∧ levelMass μ T n v < Real.exp (-β*(n:ℝ))
  let C (n : ℕ) (v : small n) := addressCone v.val.val
  let D (n : ℕ) (v : bad n) := addressCone v.val.val
  let L (n : ℕ) (v : large n) := addressCone v.val.val
  have cover : ∀ n, treeBoundary T ⊆ (⋃ i, C n i) ∪ (⋃ i, D n i) ∪ ⋃ i, L n i := by
    intro n x hx
    obtain ⟨v,hv⟩ := mem_iUnion.mp (treeBoundary_level T n hx)
    by_cases h : v∈small n
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨v,h⟩,hv⟩))
    by_cases h' : Real.exp (-β*(n:ℝ))≤levelMass μ T n v
    · exact Or.inr (mem_iUnion.mpr ⟨⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩⟩,hv⟩)
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,lt_of_not_ge h'⟩⟩,hv⟩))
  have bad_bound : ∀ᶠ n : ℕ in atTop, μ.real (⋃ i, D n i) ≤ Real.sqrt W * Real.exp (- (c-(α-β)/2)*(n:ℝ)) := by
    filter_upwards [hAff] with n hn
    have E : (⋃ i, D n i) = ⋃ v ∈ bad n, addressCone v.val := by ext x; simp [D]
    rw [E]
    have hb : 0<Real.exp (-α*(n:ℝ))/W := div_pos (Real.exp_pos _) hW
    have H := levelAffinity_bad_bound μ U T n (bad n) (Real.exp (-β*(n:ℝ))) _ (Real.exp_nonneg _) hb
      (fun v hv => (Finset.mem_filter.mp hv).2.2.le)
      (fun v hv => hU n v (Finset.mem_filter.mp hv).2.1)
    rw [sqrt_threshold_ratio α β W hW n] at H
    calc
      _ ≤ Real.sqrt W * Real.exp ((α-β)*(n:ℝ)/2) * levelAffinity μ U T n := H
      _ ≤ Real.sqrt W * Real.exp ((α-β)*(n:ℝ)/2) * Real.exp (-c*(n:ℝ)) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have badSumReal : Summable (fun n : ℕ => μ.real (⋃ i, D n i)) := by
    apply ((summable_exp_decay _ (sub_pos.mpr hc)).mul_left (Real.sqrt W)).of_norm_bounded_eventually_nat
    filter_upwards [bad_bound] with n hn
    rwa [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  have badSum : ∑' n : ℕ, μ (⋃ i, D n i) ≠ ∞ := by
    have e : (fun n : ℕ => μ (⋃ i, D n i)) = fun n => ENNReal.ofReal (μ.real (⋃ i, D n i)) := by
      funext n; symm; exact ENNReal.ofReal_toReal (measure_ne_top μ _)
    rw [e,← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) badSumReal]
    exact ENNReal.ofReal_ne_top
  let r (n : ℕ) := ENNReal.ofReal (Real.exp (-(n:ℝ)))
  have hdiamC (n : ℕ) (v : small n) : Metric.ediam (C n v) ≤ r n := by
    simpa [C,r,((mem_level T n v.val.val).mp v.val.property).1] using addressCone_ediam v.val.val
  have hdiamL (n : ℕ) (v : large n) : Metric.ediam (L n v) ≤ r n := by
    simpa [L,r,((mem_level T n v.val.val).mp v.val.property).1] using addressCone_ediam v.val.val
  have hc₁ : ∑' n : ℕ, ∑' i, Metric.ediam (C n i)^(d₁:ℝ) ≠ ∞ :=
    ne_top_of_le_ne_top hsmallcost (ENNReal.tsum_le_tsum fun n => level_cover_cost_bound T n (small n) d₁ d₁.coe_nonneg)
  have hlargeCost (n : ℕ) : ∑' i, Metric.ediam (L n i)^(d₂:ℝ) ≤ ENNReal.ofReal (Real.exp ((β-(d₂:ℝ))*(n:ℝ))) := by
    have hcard := heavy_level_card μ T n (large n) (Real.exp (-β*(n:ℝ))) (Real.exp_pos _) (fun v hv => (Finset.mem_filter.mp hv).2)
    rw [← Real.exp_neg] at hcard
    calc
      _ ≤ ENNReal.ofReal (((large n).card:ℝ)*Real.exp (-(d₂:ℝ)*(n:ℝ))) := level_cover_cost_bound T n (large n) d₂ d₂.coe_nonneg
      _ ≤ ENNReal.ofReal (Real.exp (-(-β*(n:ℝ)))*Real.exp (-(d₂:ℝ)*(n:ℝ))) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _))
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hreal : Summable (fun n : ℕ => Real.exp ((β-(d₂:ℝ))*(n:ℝ))) := by
    convert summable_exp_decay ((d₂:ℝ)-β) (sub_pos.mpr hd₂) using 1
    funext n; ring_nf
  have hsum : ∑' n : ℕ, ENNReal.ofReal (Real.exp ((β-(d₂:ℝ))*(n:ℝ))) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _) hreal]
    exact ENNReal.ofReal_ne_top
  have hc₂ : Tendsto (fun n => ∑' i, Metric.ediam (L n i)^(d₂:ℝ)) atTop (𝓝 0) :=
    tendsto_nhds_bot_mono' (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum) hlargeCost
  exact full_mass_dim_upper μ (treeBoundary T) hμ C D L (fun _ _ => measurable_addressCone _)
    (fun _ _ => measurable_addressCone _) badSum cover d₁ d₂ r cylinderRadius_tendsto radius_anti hdiamC hdiamL hc₁ hc₂

#print axioms dimension_drop_of_affinity
end
end KiwiLean.S0012
