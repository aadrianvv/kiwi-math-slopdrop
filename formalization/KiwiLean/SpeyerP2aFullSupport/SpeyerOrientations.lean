module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerBasisCone

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped Classical BigOperators MonoidAlgebra
variable {n : ℕ} {K : Type*} [Field K]

abbrev EdgeIndex (n : ℕ) := {ij : Fin (n+1) × Fin (n+1) // ij.1 < ij.2}

def edgeRoot (p : EdgeIndex n) : RootLattice n :=
  latticeRoot p.val.1 p.val.2

def orientation (B : Finset (EdgeIndex n)) (i j : Fin (n+1)) : Prop :=
  (∃ h : i < j, (⟨(i,j),h⟩ : EdgeIndex n) ∈ B) ∨
    (∃ h : j < i, (⟨(j,i),h⟩ : EdgeIndex n) ∉ B)

theorem orientation_irrefl (B : Finset (EdgeIndex n)) (i : Fin (n+1)) : ¬ orientation B i i := by
  rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h.false

theorem orientation_asymm (B : Finset (EdgeIndex n)) {i j : Fin (n+1)}
    (h : orientation B i j) : ¬orientation B j i := by
  rcases h with ⟨h,hB⟩ | ⟨h,hB⟩
  · rintro (⟨h',_⟩ | ⟨_,h'⟩)
    · exact h.asymm h'
    · exact h' hB
  · rintro (⟨_,h'⟩ | ⟨h',_⟩)
    · exact hB h'
    · exact h.asymm h'

theorem orientation_total (B : Finset (EdgeIndex n)) {i j : Fin (n+1)}
    (h : i ≠ j) : orientation B i j ∨ orientation B j i := by
  rcases lt_or_gt_of_ne h with h | h
  · by_cases H : (⟨(i,j),h⟩ : EdgeIndex n) ∈ B
    · exact Or.inl (Or.inl ⟨h,H⟩)
    · exact Or.inr (Or.inr ⟨h,H⟩)
  · by_cases H : (⟨(j,i),h⟩ : EdgeIndex n) ∈ B
    · exact Or.inr (Or.inl ⟨h,H⟩)
    · exact Or.inl (Or.inr ⟨h,H⟩)

theorem rootEmbed_root (i j : Fin (n+1)) :
    rootEmbed n (Additive.ofMul (latticeRoot i j)) = rootVector i j :=
  intRealEmbed_root i j

theorem realRootVector_reverse (i j : Fin (n+1)) :
    -(rootVector i j : RealZeroSum n) = (rootVector j i : RealZeroSum n) :=
  rootVector_reverse (K:=ℝ) i j

theorem signedRays_orientation (B : Finset (EdgeIndex n)) :
    signedRays (rootEmbed n) edgeRoot Finset.univ B =
      {v : RealZeroSum n | ∃ i j, orientation B i j ∧ v = rootVector i j} := by
  ext v
  constructor
  · rintro ⟨⟨⟨i,j⟩,h⟩,_,hr⟩
    by_cases H : (⟨(i,j),h⟩ : EdgeIndex n) ∈ B
    · refine ⟨i,j,Or.inl ⟨h,H⟩,?_⟩
      simpa [H,edgeRoot,rootEmbed_root] using hr
    · refine ⟨j,i,Or.inr ⟨h,H⟩,?_⟩
      rw [ite_eq_right H] at hr
      change v = -rootEmbed n (Additive.ofMul (latticeRoot i j)) at hr
      rw [rootEmbed_root] at hr
      exact hr.trans (realRootVector_reverse i j)
  · rintro ⟨i,j,⟨h,H⟩ | ⟨h,H⟩,rfl⟩
    · refine ⟨⟨(i,j),h⟩,Finset.mem_univ _,?_⟩
      simp [H,edgeRoot,rootEmbed_root]
      rfl
    · refine ⟨⟨(j,i),h⟩,Finset.mem_univ _,?_⟩
      simp [H,edgeRoot,rootEmbed_root]
      exact (realRootVector_reverse j i).symm

theorem tournament_triangle_or_order {E : Type*} [Fintype E] {m : ℕ} (hm : Fintype.card E = m)
    (R : E → E → Prop) (irrefl : ∀ i, ¬ R i i) (asymm : ∀ {i j}, R i j → ¬ R j i)
    (total : ∀ {i j}, i ≠ j → R i j ∨ R j i) :
    (∃ i j k, R i j ∧ R j k ∧ R k i) ∨
    ∃ s : E ≃ Fin m, ∀ i j, R i j ↔ s i < s j := by
  by_cases hc : ∃ i j k, R i j ∧ R j k ∧ R k i
  · exact Or.inl hc
  right
  have tr : ∀ {i j k}, R i j → R j k → R i k := by
    intro i j k h h'
    have hne : i ≠ k := fun he => asymm h (he ▸ h')
    exact (total hne).resolve_right (fun hs => hc ⟨i,j,k,h,h',hs⟩)
  let _ : LinearOrder E :=
    { le := fun i j => i = j ∨ R i j
      lt := R
      le_refl := fun i => Or.inl rfl
      le_trans := by
        intro a b c h h'
        rcases h with rfl | h
        · exact h'
        rcases h' with rfl | h'
        · exact Or.inr h
        exact Or.inr (tr h h')
      le_antisymm := by
        intro a b h h'
        rcases h with h | h
        · exact h
        rcases h' with h' | h'
        · exact h'.symm
        exact False.elim (asymm h h')
      le_total := by
        intro a b
        by_cases hab : a=b
        · exact Or.inl (Or.inl hab)
        exact (total hab).imp Or.inr Or.inr
      lt_iff_le_not_ge := by
        intro a b
        constructor
        · intro h
          refine ⟨Or.inr h,?_⟩
          rintro (rfl | H)
          · exact irrefl _ h
          · exact asymm h H
        · rintro ⟨(rfl | H), h⟩
          · exact False.elim (h (Or.inl rfl))
          · exact H
      toDecidableLE := Classical.decRel _ }
  let s := (Fintype.orderIsoFinOfCardEq E hm).symm
  exact ⟨s.toEquiv, fun i j => s.lt_iff_lt.symm⟩

theorem orientation_triangle_or_order (B : Finset (EdgeIndex n)) :
    (∃ i j k, orientation B i j ∧ orientation B j k ∧ orientation B k i) ∨
    ∃ s : FinOrder (n+1), ∀ i j, orientation B i j ↔ atPos s i < atPos s j := by
  rcases tournament_triangle_or_order (Fintype.card_fin _) (orientation B)
      (orientation_irrefl B) (orientation_asymm B) (orientation_total B) with h | ⟨s,hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨s.symm,hs⟩

#print axioms orientation_triangle_or_order
#print axioms signedRays_orientation
end KiwiLean.Speyer.Structure
