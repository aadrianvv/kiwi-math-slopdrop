import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open scoped BigOperators
namespace KiwiLean.Wave1_1

/-- A normalized pyramid decomposition and a uniform lattice apex height
give a bound on the sum of facet volumes. -/
theorem facet_budget_of_height {F : Type*} (facets : Finset F)
    (volume height : F → ℝ) (V a : ℝ) (ha : 0 < a)
    (hvol : ∀ f ∈ facets, 0 ≤ volume f)
    (hheight : ∀ f ∈ facets, a ≤ height f)
    (hcone : V = ∑ f ∈ facets, height f * volume f) :
    ∑ f ∈ facets, volume f ≤ V / a := by
  apply (le_div_iff₀ ha).mpr
  rw [mul_comm, Finset.mul_sum, hcone]
  exact Finset.sum_le_sum (fun f hf => mul_le_mul_of_nonneg_right (hheight f hf) (hvol f hf))

/-- Sum of terminal weights over directed descending paths of a given length.
Distinct paths to the same bottom face contribute separately. -/
noncomputable def chainVolume {F : Type*} (facets : F → Finset F) (volume : F → ℝ) :
    ℕ → F → ℝ
  | 0, f => volume f
  | k+1, f => ∑ g ∈ facets f, chainVolume facets volume k g

theorem chainVolume_le_pow {F : Type*} (facets : F → Finset F)
    (volume : F → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hfacets : ∀ f, ∑ g ∈ facets f, volume g ≤ C * volume f)
    (k : ℕ) (f : F) : chainVolume facets volume k f ≤ C ^ k * volume f := by
  induction k generalizing f with
  | zero => simp [chainVolume]
  | succ k ih =>
    calc
      chainVolume facets volume (k+1) f = ∑ g ∈ facets f, chainVolume facets volume k g := rfl
      _ ≤ ∑ g ∈ facets f, C ^ k * volume g := Finset.sum_le_sum (fun g _ => ih g)
      _ = C ^ k * (∑ g ∈ facets f, volume g) := (Finset.mul_sum ..).symm
      _ ≤ C ^ k * (C * volume f) := mul_le_mul_of_nonneg_left (hfacets f) (pow_nonneg hC _)
      _ = C ^ (k+1) * volume f := by rw [pow_succ, mul_assoc]

/-- The first facet step can have a sharper coefficient (such as inverse
width) than all the subsequent intrinsic facet steps. -/
theorem chainVolume_top_step {F : Type*} (facets : F → Finset F)
    (volume : F → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hfacets : ∀ f, ∑ g ∈ facets f, volume g ≤ C * volume f)
    (k : ℕ) (top : F) (D : ℝ)
    (htop : ∑ g ∈ facets top, volume g ≤ D * volume top) :
    chainVolume facets volume (k+1) top ≤ C ^ k * D * volume top := by
  calc
    chainVolume facets volume (k+1) top = ∑ g ∈ facets top, chainVolume facets volume k g := rfl
    _ ≤ ∑ g ∈ facets top, C ^ k * volume g :=
      Finset.sum_le_sum (fun g _ => chainVolume_le_pow facets volume C hC hfacets k g)
    _ = C ^ k * (∑ g ∈ facets top, volume g) := (Finset.mul_sum ..).symm
    _ ≤ C ^ k * (D * volume top) := mul_le_mul_of_nonneg_left htop (pow_nonneg hC _)
    _ = C ^ k * D * volume top := by rw [mul_assoc]

#print axioms facet_budget_of_height
#print axioms chainVolume_top_step
end KiwiLean.Wave1_1

