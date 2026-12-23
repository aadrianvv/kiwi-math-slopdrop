import KiwiLean.S0012.TreeBoundary
import KiwiLean.S0012.AffinityFinite
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Finite partition affinity and cardinality bounds for the actual legal
cylinders at every depth of a fixed GW tree. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

abbrev LevelVertex (T : Tree) (n : ℕ) := {v : Address // v∈level T n}

def levelMass (μ : Measure BoundaryRay) (T : Tree) (n : ℕ) (v : LevelVertex T n) : ℝ :=
  μ.real (addressCone v.val)

def levelAffinity (μ U : Measure BoundaryRay) (T : Tree) (n : ℕ) : ℝ :=
  ∑ v : LevelVertex T n, Real.sqrt (levelMass μ T n v * levelMass U T n v)

theorem levelMass_nonneg (μ : Measure BoundaryRay) (T : Tree) (n : ℕ) (v : LevelVertex T n) :
    0≤levelMass μ T n v := measureReal_nonneg

theorem levelMass_sum_le_one (μ : Measure BoundaryRay) [IsProbabilityMeasure μ] (T : Tree) (n : ℕ) :
    ∑ v : LevelVertex T n, levelMass μ T n v ≤ 1 := by
  unfold levelMass
  rw [← measureReal_iUnion_fintype (level_cones_disjoint T n) (fun v => measurable_addressCone v.val)]
  exact measureReal_le_one

/-- The probability of the selected low-mass, large-U cylinders is controlled
by their density ratio and the total actual depth affinity. -/
theorem levelAffinity_bad_bound (μ U : Measure BoundaryRay) [IsProbabilityMeasure μ]
    (T : Tree) (n : ℕ) (I : Finset (LevelVertex T n)) (a b : ℝ) (ha : 0≤a) (hb : 0<b)
    (hsmall : ∀ v∈I, levelMass μ T n v≤a) (hlarge : ∀ v∈I, b≤levelMass U T n v) :
    μ.real (⋃ v ∈ I, addressCone v.val) ≤ Real.sqrt (a/b) * levelAffinity μ U T n := by
  have H := lowMass_le_affinity I (levelMass μ T n) (levelMass U T n)
    (levelMass_nonneg μ T n) (levelMass_nonneg U T n) a b ha hb hsmall hlarge
  calc
    μ.real (⋃ v ∈ I, addressCone v.val) ≤ ∑ v∈I, levelMass μ T n v := measureReal_biUnion_finset_le I _
    _ ≤ Real.sqrt (a/b)*∑ v∈I, Real.sqrt (levelMass μ T n v*levelMass U T n v) := H
    _ ≤ Real.sqrt (a/b)*levelAffinity μ U T n := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      unfold levelAffinity
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun _ _ _ => Real.sqrt_nonneg _)

/-- The number of cylinders above a positive mass threshold is controlled
by the exact finite probability partition (no growth assumption). -/
theorem heavy_level_card (μ : Measure BoundaryRay) [IsProbabilityMeasure μ] (T : Tree) (n : ℕ)
    (I : Finset (LevelVertex T n)) (a : ℝ) (ha : 0<a)
    (h : ∀ v∈I, a≤levelMass μ T n v) : (I.card:ℝ) ≤ a⁻¹ := by
  have H : (I.card:ℝ)*a ≤ 1 := calc
    _ = ∑ _v∈I, a := by simp
    _ ≤ ∑ v∈I, levelMass μ T n v := Finset.sum_le_sum h
    _ ≤ ∑ v : LevelVertex T n, levelMass μ T n v := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ I) (fun v _ _ => levelMass_nonneg μ T n v)
    _ ≤ 1 := levelMass_sum_le_one μ T n
  rw [← one_div]
  exact (le_div_iff₀ ha).mpr H

/-- Actual selected cylinder cover cost at real positive exponent. -/
theorem level_cover_cost_bound (T : Tree) (n : ℕ) (I : Finset (LevelVertex T n)) (s : ℝ) (hs : 0≤s) :
    ∑' v : I, Metric.ediam (addressCone v.val.val)^s ≤ ENNReal.ofReal ((I.card:ℝ) * Real.exp (-s*(n:ℝ))) := by
  classical
  rw [tsum_fintype]
  have H (v : I) : Metric.ediam (addressCone v.val.val)^s ≤ ENNReal.ofReal (Real.exp (-s*(n:ℝ))) := by
    have H := addressCone_ediam v.val.val
    rw [((mem_level T n v.val.val).mp v.val.property).1] at H
    calc
      _ ≤ (ENNReal.ofReal (Real.exp (-(n:ℝ))))^s := ENNReal.rpow_le_rpow H hs
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hs,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
        ring_nf
  calc
    _ ≤ ∑ _v : I, ENNReal.ofReal (Real.exp (-s*(n:ℝ))) := Finset.sum_le_sum fun v _ => H v
    _ = _ := by
      simp [ENNReal.ofReal_mul,ENNReal.ofReal_natCast]

#print axioms levelAffinity_bad_bound
#print axioms heavy_level_card
#print axioms level_cover_cost_bound
end
end KiwiLean.S0012
