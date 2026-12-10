module

public import KiwiLean.Wave2_6Split
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-! Separate the finite traces of convex family members from excluded lattice points. -/

public section
namespace KiwiLean.Wave2_6

open Finset

/-- A point outside a convex set can be strictly separated from its trace on a finite lattice box.
The original convex set need not be closed. -/
theorem separate_convex_trace {d : ℕ} (B : Finset (Fin d → ℤ))
    (A : Set (Fin d → ℝ)) (hA : Convex ℝ A) (b : Fin d → ℤ)
    (hb : standardLattice b ∉ A) :
    ∃ (score : (Fin d → ℝ) →ₗ[ℝ] ℝ) (cut : ℝ),
      cut < score (standardLattice b) ∧
        ∀ z ∈ B, standardLattice z ∈ A → score (standardLattice z) < cut := by
  let trace : Set (Fin d → ℝ) :=
    standardLattice '' {z : Fin d → ℤ | z ∈ B ∧ standardLattice z ∈ A}
  have hfinite : trace.Finite :=
    (B.finite_toSet.subset (fun _ hz => hz.1)).image standardLattice
  have htrace : trace ⊆ A := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  let K := convexHull ℝ trace
  have hK : K ⊆ A := convexHull_min htrace hA
  have hout : standardLattice b ∉ K := fun h => hb (hK h)
  have hcompact : IsCompact K := hfinite.isCompact_convexHull ℝ
  obtain ⟨f, c, hsep, hbad⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ trace) hcompact.isClosed hout
  refine ⟨f.toLinearMap, c, hbad, ?_⟩
  intro z hz hzA
  exact hsep _ (subset_convexHull ℝ _ ⟨z, ⟨hz, hzA⟩, rfl⟩)

/-- Assign each excluded point to a family member missing it, then separate
it from that member's finite trace by a linear cut. -/
theorem finite_halfspace_separation {d : ℕ} {ι : Type*}
    (B X : Finset (Fin d → ℤ)) (S : Finset ι) (A : ι → Set (Fin d → ℝ))
    (hA : ∀ i ∈ S, Convex ℝ (A i))
    (hX : ∀ z ∈ B, z ∈ X ↔ ∀ i ∈ S, standardLattice z ∈ A i) :
    ∃ (owner : ↥(B \ X) → ↥S)
      (score : ↥(B \ X) → ((Fin d → ℝ) →ₗ[ℝ] ℝ)) (cut : ↥(B \ X) → ℝ),
      (∀ b, cut b ≤ score b (standardLattice b.val)) ∧
        ∀ b z, z ∈ B → standardLattice z ∈ A (owner b).val →
          score b (standardLattice z) < cut b := by
  classical
  have hex (b : ↥(B \ X)) :
      ∃ (i : ↥S) (score : (Fin d → ℝ) →ₗ[ℝ] ℝ) (cut : ℝ),
        cut ≤ score (standardLattice b.val) ∧
          ∀ z ∈ B, standardLattice z ∈ A i.val → score (standardLattice z) < cut := by
    obtain ⟨hb, hbX⟩ := Finset.mem_sdiff.mp b.property
    have hn : ¬ ∀ i ∈ S, standardLattice b.val ∈ A i :=
      fun hall => hbX ((hX b.val hb).mpr hall)
    push Not at hn
    obtain ⟨i, hi, hn⟩ := hn
    obtain ⟨score, cut, hbcut, hsmall⟩ :=
      separate_convex_trace B (A i) (hA i hi) b.val hn
    exact ⟨⟨i, hi⟩, score, cut, hbcut.le, hsmall⟩
  choose owner score cut hbad hkept using hex
  exact ⟨owner, score, cut, hbad, hkept⟩

#print axioms separate_convex_trace
#print axioms finite_halfspace_separation

end KiwiLean.Wave2_6
