import KiwiLean.P6c.CoreToLayer
import KiwiLean.P6c.StructureMaximal
import KiwiLean.P6c.DegreeFeasibility
import KiwiLean.P6c.StrictCompression

/-! No defect: actual extensions, exact edge count and required nesting.
No isomorphism-class or candidate-family assumption enters maximality. -/
namespace KiwiLean.P6c.Structure
open Finset
noncomputable section

private theorem clean_bottom_count {A B V : Type} [Fintype A] [Fintype B] [Fintype V]
    [DecidableEq A] [DecidableEq B] [DecidableEq V] [PartialOrder V]
    (e : (A ⊕ B) ≃ V) (N : B → Finset A)
    (hl : ∀ b, ∀ a ∈ N b, e (.inl a) ≤ e (.inr b))
    (hc : ∀ b a, e (.inl a) < e (.inr b) ∨ e (.inr b) < e (.inl a) → a ∈ N b)
    (ha : ∀ x y, ¬e (.inl x) < e (.inl y))
    (hb : ∀ x y, ¬e (.inr x) < e (.inr y)) :
    KiwiLean.P6a.extensions V = layerExtensionCount N := by
  let d : (B ⊕ A) ≃ V := (Equiv.sumComm B A).trans e
  let J : RankOrder V ≃ RankOrder (B ⊕ A) :=
    Equiv.equivCongr d.symm (finCongr (Fintype.card_congr d.symm))
  have good (g : RankOrder V) :
      StrictMono g ↔ ∀ b a, a ∈ N b → (J g) (.inr a) ≤ (J g) (.inl b) := by
    constructor
    · intro hg b a h
      change (g (e (.inl a))).val ≤ (g (e (.inr b))).val
      exact hg.monotone (hl b a h)
    · intro h x y hxy
      obtain ⟨a | b,rfl⟩ := e.surjective x <;> obtain ⟨a' | b',rfl⟩ := e.surjective y
      · exact False.elim (ha a a' hxy)
      · refine lt_of_le_of_ne ?_ (fun he ↦ hxy.ne (g.injective he))
        exact h b' a (hc b' a (Or.inl hxy))
      · exact False.elim (hxy.not_ge (hl b a' (hc b a' (Or.inr hxy))))
      · exact False.elim (hb b b' hxy)
  let E : {g : RankOrder V // StrictMono g} ≃ incidentRanks N := J.subtypeEquiv good
  rw [← rankExtension_card (V := V),← incidentRanks_eq_layerExtensionCount N]
  exact Nat.card_congr E

private theorem count_zero_of_independent (W : Type) [Fintype W] [PartialOrder W]
    (h : ¬∃ x y : W, x < y) : comparisonCount W = 0 := by
  rw [← edges_univ]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ hxy
  exact h ⟨x,y,(mem_edges.mp hxy).2.2⟩

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
  {C : Finset V} {r q K : ℕ}

theorem core_clean_excess (C : Finset V) (hclean : ¬coreDefect C) : coreExcess C = 0 := by
  rw [coreExcess,count_zero_of_independent ↥C (fun h ↦ hclean (Or.inr (Or.inl h))),
    count_zero_of_independent ↥(Cᶜ) (fun h ↦ hclean (Or.inr (Or.inr h))),add_zero]

theorem core_clean_total (C : Finset V) (hclean : ¬coreDefect C) :
    (∑ a, layerDegree (coreIncidence C) a) = comparisonCount V := by
  simpa only [core_clean_excess C hclean,add_zero] using core_total C

theorem Core.clean_sign (H : Core r q K C) (hclean : ¬coreDefect C) :
    (∀ b, ∀ a ∈ coreIncidence C b, a.val ≤ b.val) ∨
    (∀ b, ∀ a ∈ coreIncidence C b, b.val ≤ a.val) := by
  by_cases hd : (coreLower C).Nonempty
  · exact Or.inl (fun b a ha ↦ core_lower_le b a ha (by
      by_contra hb
      exact hclean (Or.inl ⟨hd,a,hb⟩)))
  · exact Or.inr (fun b a ha ↦ H.upper_le b a ha (fun h ↦ hd ⟨a,h⟩))

/-- The extension count of the actual order agrees with its all-bottom
relaxation when the bad-case disjunction is false. -/
theorem Core.clean_count (H : Core r q K C) (hclean : ¬coreDefect C) :
    KiwiLean.P6a.extensions V = layerExtensionCount (coreIncidence C) := by
  have ha (x y : ↥C) : ¬x < y := fun h ↦ hclean (Or.inr (Or.inl ⟨x,y,h⟩))
  have hb (x y : ↥(Cᶜ)) : ¬x < y := fun h ↦ hclean (Or.inr (Or.inr ⟨x,y,h⟩))
  rcases H.clean_sign hclean with hl | hu
  · exact clean_bottom_count (coreSplit C) (coreIncidence C) hl
      (fun _ _ h ↦ mem_coreIncidence.mpr h) ha hb
  · rw [← orientation_dual_count V]
    exact clean_bottom_count (V := Vᵒᵈ) ((coreSplit C).trans OrderDual.toDual)
      (coreIncidence C) hu (fun _ _ h ↦ mem_coreIncidence.mpr (Or.symm h))
      (fun x y ↦ ha y x) (fun x y ↦ hb y x)

/-- A clean maximizer is nested. Every fixed-degree competitor is
transported by transposition to a poset of the prescribed exact size. -/
theorem Core.clean_nested (H : Core r q K C) (hclean : ¬coreDefect C)
    (hmax : MaximalAtCount V) :
    ∀ b c, coreIncidence C b ⊆ coreIncidence C c ∨ coreIncidence C c ⊆ coreIncidence C b := by
  apply optimal_neighborhoods_nested
  intro G hG
  have hcard : Fintype.card (↥(Cᶜ) ⊕ ↥C) = Fintype.card V :=
    Fintype.card_congr ((Equiv.sumComm ↥(Cᶜ) ↥C).trans (coreSplit C))
  have hm : @comparisonCount (↥(Cᶜ) ⊕ ↥C) _ (layerOrder (transposeLayer G)) =
      comparisonCount V := by
    rw [layer_comparisons_eq_sum_degrees]
    simpa only [transposeLayer_card,hG] using core_clean_total C hclean
  have he := @hmax (↥(Cᶜ) ⊕ ↥C) _ _ (layerOrder (transposeLayer G)) hcard hm
  change layerExtensionCount (transposeLayer G) ≤ KiwiLean.P6a.extensions V at he
  rwa [layerExtensionCount_transpose,H.clean_count hclean] at he

#print axioms Core.clean_count
#print axioms Core.clean_nested
end
end KiwiLean.P6c.Structure
