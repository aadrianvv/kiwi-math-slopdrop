import KiwiLean.S0012.Generation
import KiwiLean.S0012.LevelMass
import KiwiLean.S0012.GaltonWatson
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! Ambient Hausdorff dimension from finite generation growth. The first
moment is the only probabilistic input, and the metric is the exact LPP
exponential metric on actual rays. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

private theorem measurable_generationENN (n : ℕ) : Measurable (fun T : Tree => (generation T n:ℝ≥0∞)) :=
  (measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp (measurable_generation n)

/-- A deterministic bound on the actual entire boundary from finite total
cover cost. Each depth family consists of the literal legal addresses. -/
theorem dim_boundary_of_totalCost (T : Tree) (d : ℝ≥0)
    (h : ∑' n : ℕ, (generation T n:ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(d:ℝ)*(n:ℝ))) ≠ ∞) :
    dimH (treeBoundary T) ≤ d := by
  let C (n : ℕ) (v : LevelVertex T n) := addressCone v.val
  let r (n : ℕ) := ENNReal.ofReal (Real.exp (-(n:ℝ)))
  have cost (n : ℕ) : ∑' v : LevelVertex T n, Metric.ediam (C n v)^(d:ℝ) ≤
      (generation T n:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(d:ℝ)*(n:ℝ))) := by
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _v : LevelVertex T n, ENNReal.ofReal (Real.exp (-(d:ℝ)*(n:ℝ))) := by
        apply Finset.sum_le_sum
        intro v _
        have H := addressCone_ediam v.val
        rw [((mem_level T n v.val).mp v.property).1] at H
        calc
          _ ≤ (r n)^(d:ℝ) := ENNReal.rpow_le_rpow H d.coe_nonneg
          _ = _ := by
            unfold r
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) d.coe_nonneg,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
            ring_nf
      _ = _ := by simp [generation]
  have sumFin : ∑' n : ℕ, ∑' v : LevelVertex T n, Metric.ediam (C n v)^(d:ℝ) ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum cost)
  have diam (n : ℕ) (v : LevelVertex T n) : Metric.ediam (C n v)≤r n := by
    simpa [C,r,((mem_level T n v.val).mp v.property).1] using addressCone_ediam v.val
  have sub : treeBoundary T⊆eventualCover C := by
    intro x hx
    refine mem_iUnion.mpr ⟨0,mem_iInter.mpr fun k => ?_⟩
    exact treeBoundary_level T (k+0) hx
  exact (dimH_mono sub).trans (dim_eventualCover_le C d r cylinderRadius_tendsto diam (ENNReal.tendsto_atTop_zero_of_tsum_ne_top sumFin))

/-- Under a genuine first-moment bound `E Z_n ≤ m^n`, the Hausdorff
cover costs sum almost surely at every fixed exponent above log m. -/
theorem ae_dim_boundary_of_mean (P : Measure Tree) (m : ℝ≥0∞) (d : ℝ≥0)
    (hd : m*ENNReal.ofReal (Real.exp (-(d:ℝ)))<1)
    (hm : ∀ n : ℕ, ∫⁻ T, (generation T n:ℝ≥0∞) ∂P ≤ m^n) :
    ∀ᵐ T ∂P, dimH (treeBoundary T) ≤ d := by
  let f (n : ℕ) (T : Tree) := (generation T n:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(d:ℝ)*(n:ℝ)))
  have hf (n : ℕ) : Measurable (f n) := (measurable_generationENN n).mul measurable_const
  have hbound (n : ℕ) : ∫⁻ T, f n T ∂P ≤ (m*ENNReal.ofReal (Real.exp (-(d:ℝ))))^n := by
    unfold f
    rw [lintegral_mul_const _ (measurable_generationENN n),mul_pow]
    have e : ENNReal.ofReal (Real.exp (-(d:ℝ)*(n:ℝ))) = (ENNReal.ofReal (Real.exp (-(d:ℝ))))^n := by
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      ring_nf
    rw [e]
    gcongr
    exact hm n
  have hfin : ∫⁻ T, ∑' n, f n T ∂P ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hbound)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hd).ne'
  filter_upwards [ae_lt_top (Measurable.tsum hf) hfin] with T ht
  exact dim_boundary_of_totalCost T d ht.ne

#print axioms dim_boundary_of_totalCost
#print axioms ae_dim_boundary_of_mean
end
end KiwiLean.S0012
