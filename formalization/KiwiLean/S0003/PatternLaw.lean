import KiwiLean.S0003.Guard
import KiwiLean.S0003.SampleJoint

/-! Inclusion-exclusion for the finite no-earlier-hit test.
The resulting probability is independent of the anchor and of
the particular window used for the finite experiment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

def sampleGuard (x : Coord d) (Y Z : Finset (Coord d)) (n : ℕ) :
    Set ((Fin n → Θ) × (Fin n → ℝ)) :=
  {w | Guard (fun i => F (w.1 i)) w.2 Finset.univ x Y Z}

def pattern (β : ℝ) (Y Z : Finset (Coord d)) :=
  ∑ t ∈ Z.powerset, (-1:ℝ)^t.card * sameProbability ν F β (Y ∪ t)

omit [TopologicalSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
    [CompactSpace Θ] [IsProbabilityMeasure ν] in
lemma pattern_insert (β : ℝ) (Y Z : Finset (Coord d)) {z : Coord d} (e : z ∉ Z) :
    pattern ν F β Y (insert z Z) = pattern ν F β Y Z - pattern ν F β (insert z Y) Z := by
  unfold pattern
  rw [Finset.sum_powerset_insert e,sub_eq_add_neg,←Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have E : z ∉ t := fun g => e (Finset.mem_powerset.mp ht g)
  rw [Finset.card_insert_of_notMem E,pow_succ,Finset.union_insert,Finset.insert_union]
  ring

omit [TopologicalSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
    [CompactSpace Θ] [MeasurableSpace Θ] in
lemma sampleGuard_empty (x : Coord d) (Y : Finset (Coord d)) (n : ℕ) :
    sampleGuard F x Y ∅ n = sampleJoined F x Y n := Set.ext fun _ => guard_empty _ _ _ _ _

omit [TopologicalSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
    [CompactSpace Θ] [MeasurableSpace Θ] in
lemma sampleGuard_insert (x : Coord d) (Y Z : Finset (Coord d)) (z : Coord d) (n : ℕ) :
    sampleGuard F x Y (insert z Z) n = sampleGuard F x Y Z n \ sampleGuard F x (insert z Y) Z n :=
  Set.ext fun _ => guard_insert _ _ _ _ _ _ _

variable (c : ∀ x, Continuous (fun t => F t x))
include c

omit [CompactSpace Θ] in
lemma guard_meas (x : Coord d) (Y Z : Finset (Coord d)) (n : ℕ) :
    MeasurableSet (sampleGuard F x Y Z n) := by
  induction Z using Finset.induction_on generalizing Y with
  | empty => rw [sampleGuard_empty];exact joined_meas F c x Y n
  | @insert z Z e ih =>
    rw [sampleGuard_insert]
    exact (ih Y).diff (ih _)

theorem pattern_law (β : ℝ) {T : ℝ} (p : 0 < T) {x : Coord d}
    {Y Z : Finset (Coord d)} (b : ∀ θ, ∀ y ∈ cluster (Y ∪ Z), |F θ (x+y)| ≤ T) :
    HasSum (fun n => poisson (β*T) n*(sampleLaw ν n T).real (sampleGuard F x Y Z n))
      (pattern ν F β Y Z) := by
  induction Z using Finset.induction_on generalizing Y with
  | empty =>
    simp only [Finset.union_empty] at b
    simpa [pattern,sampleGuard_empty] using finite_cell_law ν F c β p b
  | @insert z Z e ih =>
    rw [pattern_insert ν F β Y Z e]
    have K := ih (Y := Y) (fun θ y h => b θ y (Finset.insert_subset_insert 0
      (Finset.union_subset_union (Finset.Subset.refl _) (Finset.subset_insert _ _)) h))
    have L := ih (Y := insert z Y) (by rwa [Finset.insert_union,←Finset.union_insert])
    apply (K.sub L).congr_fun
    intro n
    have H : sampleGuard F x (insert z Y) Z n ⊆ sampleGuard F x Y Z n := fun _ h =>
      guard_mono _ _ _ _ (Finset.subset_insert _ _) (Finset.Subset.refl _) h
    let inst := offset_prob p
    let prob : IsProbabilityMeasure (sampleLaw ν n T) := by unfold sampleLaw;infer_instance
    rw [sampleGuard_insert,measureReal_sdiff H (guard_meas F c x _ Z n),mul_sub]

end Arrangement
end KiwiLean.S0003
