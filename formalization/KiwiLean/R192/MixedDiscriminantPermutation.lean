module

public import KiwiLean.R192.MixedDiscriminantExpansion

@[expose] public section

/-! # The squarefree coefficient uses exactly the bijective row selections. -/

namespace KiwiLean.R192.MixedDiscriminantPermutation

open Matrix RankOneMixedDiscriminant MixedDiscriminantExpansion
open scoped BigOperators
noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

theorem occupancy_apply (g : Fin n → Fin n) (i : Fin n) :
    occupancy g i = (Finset.univ.filter (fun j => g j = i)).card := by
  classical
  simp only [occupancy, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.card_filter]

theorem squarefree_eq_occupancy_iff (g : Fin n → Fin n) :
    squarefreeDegree n = occupancy g ↔ Function.Bijective g := by
  classical
  have hpoint (i : Fin n) : squarefreeDegree n i = 1 := by
    simp [squarefreeDegree]
  have hcard (i : Fin n) :
      (Finset.univ.filter (fun j => g j = i)).card = 1 ↔ ∃! j, g j = i := by
    rw [Finset.card_eq_one_iff_existsUnique]
    simp
  constructor
  · intro h
    have hunique (i : Fin n) : ∃! j, g j = i := (hcard i).mp (by
      rw [← occupancy_apply, ← h, hpoint])
    refine ⟨?_, fun i => (hunique i).exists⟩
    intro a b hab
    obtain ⟨c, _, hc⟩ := hunique (g a)
    exact (hc a rfl).trans (hc b hab.symm).symm
  · intro h
    ext i
    rw [hpoint, occupancy_apply]
    symm
    apply (hcard i).mpr
    obtain ⟨j, hj⟩ := h.surjective i
    exact ⟨j, hj, fun k hk => h.injective (hk.trans hj.symm)⟩


theorem unnormalizedMixed_eq_perm_sum (A : Fin n → Matrix (Fin n) (Fin n) R) :
    unnormalizedMixed A = ∑ g : Equiv.Perm (Fin n), (selectedRows A g).det := by
  classical
  let e : {g : Fin n → Fin n // Function.Bijective g} ≃ Equiv.Perm (Fin n) :=
    { toFun := fun g => Equiv.ofBijective g.1 g.2
      invFun := fun g => ⟨g, g.bijective⟩
      left_inv := by intro g; apply Subtype.ext; rfl
      right_inv := by intro g; ext j; rfl }
  rw [unnormalizedMixed_eq_selected_sum]
  simp_rw [squarefree_eq_occupancy_iff]
  rw [← Finset.sum_filter]
  calc
    _ = ∑ g : {g : Fin n → Fin n // Function.Bijective g}, (selectedRows A g.1).det := by
      exact Finset.sum_subtype _ (fun g => by simp) (fun g => (selectedRows A g).det)
    _ = _ := Fintype.sum_equiv e _ _ (fun _ => rfl)

omit [CommRing R] in
theorem selectedRows_update_slot (A : Fin n → Matrix (Fin n) (Fin n) R)
    (g : Equiv.Perm (Fin n)) (k : Fin n) (B : Matrix (Fin n) (Fin n) R) :
    selectedRows (Function.update A k B) g =
      (selectedRows A g).updateRow (g.symm k) (B (g.symm k)) := by
  ext i j
  by_cases h : i = g.symm k
  · subst i
    simp [selectedRows]
  · have h' : g i ≠ k := fun he => h (g.eq_symm_apply.mpr he)
    simp [selectedRows, Function.update_of_ne h', Matrix.updateRow_ne h]

theorem unnormalizedMixed_update_add (A : Fin n → Matrix (Fin n) (Fin n) R)
    (k : Fin n) (B C : Matrix (Fin n) (Fin n) R) :
    unnormalizedMixed (Function.update A k (B + C)) =
      unnormalizedMixed (Function.update A k B) + unnormalizedMixed (Function.update A k C) := by
  simp_rw [unnormalizedMixed_eq_perm_sum, selectedRows_update_slot, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  exact Matrix.det_updateRow_add _ _ _ _

theorem unnormalizedMixed_update_smul (A : Fin n → Matrix (Fin n) (Fin n) R)
    (k : Fin n) (t : R) (B : Matrix (Fin n) (Fin n) R) :
    unnormalizedMixed (Function.update A k (t • B)) =
      t * unnormalizedMixed (Function.update A k B) := by
  simp_rw [unnormalizedMixed_eq_perm_sum, selectedRows_update_slot, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  exact Matrix.det_updateRow_smul _ _ _ _

end

end KiwiLean.R192.MixedDiscriminantPermutation
