import KiwiLean.P9a.ExtremeTrace

/-! Simultaneous saturation of indispensable constraints on a finite ground set. -/
namespace KiwiLean.P9a
open Set
noncomputable section

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I]
  {Y : Set E} {A : I → Set E}

/-- A one-point enlargement of a saturated constraint must introduce a new common
point. This supplies a separate boundary point for each index. -/
private theorem saturate (hY : Y.Finite) (hA : ∀ i, HullClosed Y (A i))
    (hw : ∀ i, ∃ x ∈ Y, x ∉ A i ∧ ∀ j, j ≠ i → x ∈ A j) :
    ∃ (F : I → Set E) (p : I → E),
      (∀ x ∈ Y, (∀ i, x ∈ F i) → ∀ i, x ∈ A i) ∧
      (∀ i, p i ∈ Y ∧ p i ∉ F i ∧ HullClosed Y (insert (p i) (F i)) ∧
        p i ∈ (convexHull ℝ (insert (p i) (F i))).extremePoints ℝ) ∧
      ∀ i j, j ≠ i → p i ∈ F j := by
  classical
  let U := {F : I → Set E | A ≤ F ∧ (∀ i, HullClosed Y (F i)) ∧
    ∀ x ∈ Y, (∀ i, x ∈ F i) → ∀ i, x ∈ A i}
  have hf : U.Finite := (Set.Finite.pi' (t := fun _ : I ↦ 𝒫 Y)
    (fun _ ↦ hY.powerset)).subset (fun _ h i ↦ (h.2.1 i).1)
  obtain ⟨F, hF, hmax⟩ := hf.exists_maximal ⟨A, le_rfl, hA, fun _ _ h ↦ h⟩
  have hn (i : I) : ¬ Y ⊆ F i := by
    obtain ⟨x, hx, hout, hall⟩ := hw i
    intro hi
    apply hout
    refine hF.2.2 x hx ?_ i
    intro j
    by_cases h : j = i
    · exact h.symm ▸ hi hx
    exact hF.1 j (hall j h)
  choose p hp using fun i ↦ (hF.2.1 i).extend hY (hn i)
  refine ⟨F, p, hF.2.2, hp, ?_⟩
  intro i j hji
  by_contra hu
  let G := fun l ↦ if l = i then insert (p i) (F i) else F l
  have hgi : G i = insert (p i) (F i) := by simp [G]
  have hg (l) (hl : l ≠ i) : G l = F l := by simp [G, hl]
  have hfg : F ≤ G := by
    intro l
    by_cases h : l = i
    · subst l
      rw [hgi]
      exact subset_insert _ _
    rw [hg l h]
  have hgood : G ∈ U := by
    refine ⟨hF.1.trans hfg, ?_, ?_⟩
    · intro l
      by_cases h : l = i
      · subst l
        rw [hgi]
        exact (hp i).2.2.1
      rw [hg l h]
      exact hF.2.1 l
    intro x hx h
    apply hF.2.2 x hx
    intro l
    have hc := h l
    by_cases hl : l = i
    · subst l
      rw [hgi] at hc
      rcases hc with hxi | hxi
      · have hj := h j
        rw [hg j hji] at hj
        exact (hu (hxi ▸ hj)).elim
      exact hxi
    rwa [hg l hl] at hc
  apply (hp i).2.1
  apply hmax hgood hfg i
  rw [hgi]
  exact mem_insert _ _

/-- On a finite convex trace, an irredundant family forces at least as many
extreme points as there are constraints. All nonvertices belong to the initial
common intersection. -/
theorem family_trace (hY : Y.Finite) (hA : ∀ i, HullClosed Y (A i))
    (hw : ∀ i, ∃ x ∈ Y, x ∉ A i ∧ ∀ j, j ≠ i → x ∈ A j) :
    ∃ W : Set E, HullClosed Y W ∧ ENat.card I ≤ ((convexHull ℝ W).extremePoints ℝ).encard ∧
      ∀ x ∈ W, x ∉ (convexHull ℝ W).extremePoints ℝ → ∀ i, x ∈ A i := by
  obtain ⟨F, p, hF, hp, hcross⟩ := saturate hY hA hw
  let W := {x | x ∈ Y ∧ ∀ i, x ∈ insert (p i) (F i)}
  have hwsub (i) : W ⊆ insert (p i) (F i) := fun _ h ↦ h.2 i
  have hcl : HullClosed Y W := by
    refine ⟨fun _ h ↦ h.1, fun _ h ↦ ⟨h.1, ?_⟩⟩
    exact fun i ↦ (hp i).2.2.1.2 ⟨h.1, convexHull_mono (hwsub i) h.2⟩
  have hpw (i) : p i ∈ W := by
    refine ⟨(hp i).1, ?_⟩
    intro j
    by_cases h : j = i
    · subst j
      exact mem_insert _ _
    exact Or.inr (hcross i j h)
  have he (i) : p i ∈ (convexHull ℝ W).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono (hwsub i))
      ⟨subset_convexHull ℝ W (hpw i), (hp i).2.2.2⟩
  have inj : Function.Injective p := by
    intro i j hij
    by_contra h
    apply (hp i).2.1
    rw [hij]
    exact hcross j i h
  refine ⟨W, hcl, inj.encard_range.symm.trans_le
    (Set.encard_le_encard (range_subset_iff.mpr he)), ?_⟩
  intro x hx hne
  apply hF x hx.1
  intro i
  rcases hx.2 i with h | h
  · exact (hne (h.symm ▸ he i)).elim
  exact h

#print axioms family_trace
end
end KiwiLean.P9a
