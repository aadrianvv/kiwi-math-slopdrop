import KiwiLean.P9a.FamilyTrace

/-! The upper direction of the quantitative Helly / vertex-count comparison.
The finite trace contains every ground-set point in the bounding polytope. -/
namespace KiwiLean.P9a
open Set
noncomputable section

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {C : I → Set E} {k t : ℕ}

/-- An upper bound for vertex counts of polytopes spanned by a finite subset
of S and having at most k nonvertex points of S. -/
def VertexBound (S : Set E) (k t : ℕ) : Prop :=
  ∀ U : Set E, U.Finite → U ⊆ S →
    ((S ∩ convexHull ℝ U) \ (convexHull ℝ U).extremePoints ℝ).encard ≤ k →
    ((convexHull ℝ U).extremePoints ℝ).encard ≤ t

def common (S : Set E) (C : I → Set E) (s : Finset I) : Set E :=
  {x | x ∈ S ∧ ∀ i ∈ s, x ∈ C i}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem minimal_family [Fintype I] (S : Set E) (C : I → Set E) :
    ∃ s : Finset I, common S C s = common S C Finset.univ ∧
      ∀ i : ↥s, ∃ x ∈ S, x ∉ C i ∧ ∀ j : ↥s, j ≠ i → x ∈ C j := by
  classical
  let U := {s : Finset I | common S C s = common S C Finset.univ}
  obtain ⟨s, hs, hmin⟩ := U.toFinite.exists_minimal ⟨Finset.univ, rfl⟩
  refine ⟨s, hs, ?_⟩
  intro i
  by_contra he
  have hmem : s.erase i.val ∈ U := by
    change common S C (s.erase i.val) = common S C Finset.univ
    refine Subset.antisymm ?_ (fun _ hx ↦ ⟨hx.1, fun j _ ↦ hx.2 j (Finset.mem_univ j)⟩)
    rw [← show common S C s = common S C Finset.univ from hs]
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro j hj
    by_cases h : j = i.val
    · subst j
      by_contra hout
      apply he
      refine ⟨x, hx.1, hout, ?_⟩
      intro l hl
      exact hx.2 l (Finset.mem_erase.mpr ⟨fun h ↦ hl (Subtype.ext h), l.2⟩)
    exact hx.2 j (Finset.mem_erase.mpr ⟨h, hj⟩)
  have hle : s ⊆ s.erase i.val := hmin hmem (Finset.erase_subset _ _)
  exact Finset.notMem_erase i.val s (hle i.2)

/-- Geometric reduction for any discrete ground set locally finite on compact
sets. Even the set of common points itself is preserved. -/
theorem subfamily_of_vertex_bound [Fintype I] (hS : ∀ P : Set E, IsCompact P → (S ∩ P).Finite)
    (hv : VertexBound S k t) (hC : ∀ i, Convex ℝ (C i))
    (hk : (common S C Finset.univ).encard = k) :
    ∃ s : Finset I, s.card ≤ t ∧ common S C s = common S C Finset.univ := by
  classical
  obtain ⟨s, hs, hw⟩ := minimal_family S C
  choose y hy using hw
  let X := common S C Finset.univ
  let Y := S ∩ convexHull ℝ (X ∪ Set.range y)
  have hY : Y.Finite :=
    hS _ (((finite_of_encard_eq_coe hk).union (finite_range y)).isCompact_convexHull ℝ)
  have hcl : HullClosed S Y := hullClosed_inter S (convex_convexHull ℝ _)
  have hyY (i) : y i ∈ Y :=
    ⟨(hy i).1, subset_convexHull ℝ _ (Or.inr (mem_range_self i))⟩
  let A (i : ↥s) := Y ∩ C i
  have ha (i) : HullClosed Y (A i) := hullClosed_inter Y (hC i)
  have hw' (i) : ∃ x ∈ Y, x ∉ A i ∧ ∀ j, j ≠ i → x ∈ A j :=
    ⟨y i, hyY i, fun h ↦ (hy i).2.1 h.2, fun j h ↦ ⟨hyY i, (hy i).2.2 j h⟩⟩
  obtain ⟨W, hW, hcard, hrest⟩ := family_trace hY ha hw'
  have hin : S ∩ convexHull ℝ W ⊆ W := by
    intro x hx
    exact hW.2 ⟨hcl.2 ⟨hx.1, convexHull_mono hW.1 hx.2⟩, hx.2⟩
  have hn : (S ∩ convexHull ℝ W) \ (convexHull ℝ W).extremePoints ℝ ⊆ common S C s := by
    intro x hx
    exact ⟨hx.1.1, fun i hi ↦ (hrest x (hin hx.1) hx.2 ⟨i, hi⟩).2⟩
  rw [hs] at hn
  have hc := hcard.trans (hv W (hY.subset hW.1) (hW.1.trans hcl.1)
    ((Set.encard_le_encard hn).trans hk.le))
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe] at hc
  exact ⟨s, by exact_mod_cast hc, hs⟩

#print axioms subfamily_of_vertex_bound
end
end KiwiLean.P9a
