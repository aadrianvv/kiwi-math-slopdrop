module

public import KiwiLean.P1aSupport.P1aSeparation
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

namespace KiwiLean.P1a

def InGeneralPosition {V : Type*} [AddCommGroup V] [Module ℝ V] (X : Finset V) : Prop :=
  ∀ A : Finset V, A ⊆ X → A.card ≤ Module.finrank ℝ V + 1 →
    AffineIndependent ℝ ((↑) : {v // v ∈ A} → V)

theorem slice_card_le_rank {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DecidableEq V] (X : Finset V) (hX : InGeneralPosition X)
    (φ : V →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) (c : ℝ) :
    (X.filter (fun a => φ a=c)).card ≤ Module.finrank ℝ V := by
  classical
  by_contra ht
  obtain ⟨A,hA,hCard⟩ := Finset.exists_subset_card_eq
    (show Module.finrank ℝ V+1 ≤ (X.filter (fun a => φ a=c)).card by omega)
  have HI := hX A (hA.trans (Finset.filter_subset _ _)) hCard.le
  have H := HI.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa using hCard)
  let plane : AffineSubspace ℝ V := (affineSpan ℝ ({c} : Set ℝ)).comap φ.toAffineMap
  have HP : affineSpan ℝ (Set.range ((↑) : {a // a∈A} → V)) ≤ plane := by
    apply affineSpan_le.mpr
    rintro a ⟨u,rfl⟩
    change φ u.val ∈ affineSpan ℝ ({c} : Set ℝ)
    rw [AffineSubspace.mem_affineSpan_singleton]
    exact (Finset.mem_filter.mp (hA u.property)).2
  rw [H] at HP
  have everywhere (a : V) : φ a=c := by
    have H := HP (show a ∈ (⊤ : AffineSubspace ℝ V) by simp)
    change φ a ∈ affineSpan ℝ ({c} : Set ℝ) at H
    rwa [AffineSubspace.mem_affineSpan_singleton] at H
  have hc : c = 0 := by simpa using (everywhere 0).symm
  apply hφ
  ext a
  exact (everywhere a).trans hc

theorem general_position_weakly_separated {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DecidableEq V] (X A B : Finset V)
    (hX : InGeneralPosition X) (hXA : A ⊆ X) (hXB : B ⊆ X)
    (φ : V →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) (c : ℝ)
    (hA : ∀ a ∈ A,c ≤ φ a) (hB : ∀ b ∈ B,φ b ≤ c) (hAB : Disjoint A B) :
    Disjoint (convexHull ℝ (A : Set V)) (convexHull ℝ (B : Set V)) := by
  apply weakly_separated_hulls_disjoint A B φ c hA hB hAB
  have hU : A ∪ B ⊆ X := Finset.union_subset hXA hXB
  have HS : (A∪B).filter (fun a => φ a=c) ⊆ X.filter (fun a => φ a=c) :=
    Finset.filter_subset_filter _ hU
  exact hX _ (HS.trans (Finset.filter_subset _ _))
    ((Finset.card_le_card HS).trans ((slice_card_le_rank X hX φ hφ c).trans (by omega)))

#print axioms general_position_weakly_separated
end KiwiLean.P1a
