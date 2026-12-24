module

public import KiwiLean.P26a.LinkIdeal

public section

/-!
# Comparing reduced stars and reduced links

Substitution sends the full parameter ideal to the ideal of the
remaining forms on the link. Lifting back gives the original polynomial
modulo the parameter at the apex. Hence membership in the two reduced
ideals agrees.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Stars

open MvPolynomial

variable {V F : Type*} [DecidableEq V] [Fintype V] [Field F] {n : ℕ} (Δ : Complex V) (v : V)
    [Fintype (Δ.Neighbors v)] (s : Finset (Δ.Neighbors v))

@[expose] def remaining (θ : Fin (n+1) → V → F) (i : Fin n) : Δ.Neighbors v → F :=
  row Δ v (θ (Fin.last n)) (θ i.castSucc)

theorem form_mem {m : ℕ} (θ : Fin m → V → F) (t : Finset V) (i : Fin m) :
    form (θ i) ∈ reduced Δ t θ :=
  Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self i))

variable (θ : Fin (n+1) → V → F) (ne : θ (Fin.last n) v ≠ 0)

include ne in
theorem round_trip (p : MvPolynomial V F) :
    p - liftLink Δ v (substitute Δ v (θ (Fin.last n)) p) ∈ reduced Δ (join Δ v s) θ := by
  let I := reduced Δ (join Δ v s) θ
  let x := θ (Fin.last n)
  let f := (liftLink Δ v).comp (substitute Δ v x)
  let q := Ideal.Quotient.mkₐ F I
  have other (i : V) (hi : i ≠ v) : q (X i) = q (f (X i)) := by
    by_cases edge : Δ.Edge v i
    · let z : Δ.Neighbors v := ⟨i,edge⟩
      change q (X z.val) = q (liftLink Δ v (substitute Δ v x (X z.val)))
      rw [substitute_neighbor,liftLink,rename_X]
    · rw [AlgHom.comp_apply,substitute_other Δ v x hi edge,map_zero,map_zero]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Submodule.mem_sup_left
      have bad : ¬ Δ.face (join Δ v s ∪ {i}) := by
        intro face
        apply edge
        exact ⟨hi.symm,Δ.down (Finset.insert_subset_iff.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _),Finset.subset_union_right⟩) face⟩
      simpa [mon] using (mon_mem (F := F) bad)
  have both : q (form x) = q (f (form x)) := by
    rw [AlgHom.comp_apply, substitute_zero Δ v x ne, map_zero, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (form_mem Δ θ _ _)
  rw [form, map_sum, map_sum, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase Finset.univ (fun i => q (f (x i • X i))) (Finset.mem_univ v)] at both
  have rest : (∑ i ∈ Finset.univ.erase v, q (x i • X i)) =
      ∑ i ∈ Finset.univ.erase v, q (f (x i • X i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul,map_smul,map_smul,other i (Finset.mem_erase.mp hi).1]
  rw [rest,add_left_inj,map_smul,map_smul,map_smul] at both
  have eq : q = q.comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i = v
    · subst i; exact smul_right_injective _ ne both
    · exact other i hi
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (p - f p) = 0
  rw [map_sub,sub_eq_zero]
  exact DFunLike.congr_fun eq p

include ne in
theorem elimination (p : MvPolynomial V F) :
    p ∈ reduced Δ (join Δ v s) θ ↔
      substitute Δ v (θ (Fin.last n)) p ∈ reduced (Δ.link v) s (remaining Δ v θ) := by
  let f := substitute Δ v (θ (Fin.last n))
  let I := reduced Δ (join Δ v s) θ
  let J := reduced (Δ.link v) s (remaining Δ v θ)
  have forward : I ≤ Ideal.comap f J := by
    apply sup_le
    · intro a ha
      exact Submodule.mem_sup_left (substitute_ideal Δ v s _ ha)
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change substitute Δ v (θ (Fin.last n)) (form (θ i)) ∈ J
      cases i using Fin.lastCases with
      | last => rw [substitute_zero Δ v _ ne]; exact J.zero_mem
      | cast i =>
        rw [substitute_form]
        exact form_mem (Δ.link v) (remaining Δ v θ) s i
  have back : J ≤ Ideal.comap (liftLink Δ v) I := by
    apply sup_le
    · intro a ha
      exact Submodule.mem_sup_left (lift_ideal Δ v s ha)
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change liftLink Δ v (form (row Δ v (θ (Fin.last n)) (θ i.castSucc))) ∈ I
      rw [← substitute_form]
      exact I.sub_mem_iff_right (form_mem Δ θ _ i.castSucc) |>.mp
        (round_trip Δ v s θ ne _)
  constructor
  · exact fun hp => forward hp
  · intro hp
    have H := I.add_mem (round_trip Δ v s θ ne p) (back hp)
    rwa [sub_add_cancel] at H

#print axioms elimination

end KiwiLean.P26a.FaceRing.Stars
