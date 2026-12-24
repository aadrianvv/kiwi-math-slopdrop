module

public import KiwiLean.P1aSupport.P1aSiteAllocation
public import KiwiLean.P1aSupport.P1aSoftPartitions
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

namespace KiwiLean.P1a
open Set Filter
open scoped BigOperators Topology RealInnerProductSpace

/-- This is the remaining zero-existence question for the convex conclusion.
The hypothesis is a topological assertion about every continuous balanced
allocation equivariant for the designated generator, not a Lean axiom. -/
def CappedPointProperty {P V X C : Type*} [Fintype P] [Fintype X] [Fintype C]
    [DecidableEq C] [TopologicalSpace V] (e : P≃P) (color : X→C) (d k : ℕ) : Prop :=
  ∀ F : SiteConfiguration P V → ↥(BalancedAlloc (P := P) (X := X) k),
    Continuous F →
    (∀ v, (F (relabelSite e v)).val=(F v).val ∘ e) →
    ∃ v,∀ l,(d:ℝ)≤cappedMass (colorMass color ((F v).val l))

/-- The non-topological prime-convex implication. In particular no analytic
power-diagram or smoothing theorem is needed for this implication. -/
theorem partition_of_capped_point_property
    {V P C : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [DecidableEq V] [Fintype P] [Nonempty P] [DecidableEq P] [Fintype C] [DecidableEq C]
    (X : Finset V) (col : V→C) (hGP : InGeneralPosition X)
    (d k : ℕ) (hd : 0<d) (hdk : d≤k)
    (hcard : Fintype.card (Point X)=Fintype.card P*k)
    (e : P≃P) (htop : CappedPointProperty (V := V) e (fun x : Point X => col x.val) d k) :
    ∃ assign : Point X → P,
      (∀ l,(assignedCell assign l).card=k ∧ d≤((assignedCell assign l).image col).card) ∧
      ∀ l m : P, l≠m →
        Disjoint (convexHull ℝ (assignedCell assign l : Set V))
          (convexHull ℝ (assignedCell assign m : Set V)) := by
  classical
  let τ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hτ (n : ℕ) : 0<τ n := by unfold τ; positivity
  have hτ0 : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have H (n : ℕ) : ∃ v : SiteConfiguration P V, ∀ l,(d:ℝ)≤cappedMass
      (colorMass (fun x : Point X => col x.val)
        ((siteAllocation (fun x : Point X => x.val) k hcard (τ n) (hτ n) v).val l)) :=
    htop _ (siteAllocation_continuous _ k hcard (τ n) (hτ n))
      (fun v => siteAllocation_relabel _ k hcard (τ n) (hτ n) v e)
  choose v hv using H
  exact partition_of_balanced_objectives X col hGP d k hd hdk hcard
    (fun n => normalizedSite (v n)) τ hτ hτ0
    (fun n l m hm => normalizedSite_separated (v n) l m hm) hv

#print axioms partition_of_capped_point_property
end KiwiLean.P1a
