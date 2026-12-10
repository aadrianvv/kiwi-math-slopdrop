import KiwiLean.Nill.Wave1_1Pulling
import KiwiLean.Nill.Wave1_1IntrinsicSimplexNumerator
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

open Set
open scoped Pointwise
namespace KiwiLean.Wave1_1

theorem ncard_union_inclusion_exclusion {I X : Type*} (T : Finset I)
    (P : I → Set X) (hP : ∀ i, (P i).Finite) :
    ((⋃ i ∈ T, P i).ncard : ℝ) =
      ∑ t : T.powerset.filter (·.Nonempty),
        (-1 : ℝ) ^ (t.val.card + 1) * ((⋂ i ∈ t.val, P i).ncard : ℝ) := by
  classical
  let F (i : I) := (hP i).toFinset
  have hU : (↑(T.biUnion F) : Set X) = ⋃ i ∈ T, P i := by
    ext x
    simp [F]
  have hI (t : T.powerset.filter (·.Nonempty)) :
      (↑(t.val.inf' (Finset.mem_filter.mp t.property).2 F) : Set X) = ⋂ i ∈ t.val, P i := by
    ext x
    simp [F]
  have H := Finset.inclusion_exclusion_card_biUnion T F
  have H' := congrArg (fun z : ℤ => (z:ℝ)) H
  push_cast at H'
  simp_rw [← hU, ← hI, Set.ncard_coe_finset]
  exact H'

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder I]

set_option backward.isDefEq.respectTransparency false in
/-- For a face-to-face family, every nonempty subfamily intersects in the
simplex on the common vertex set. -/
theorem hull_intersection_nonempty_family (v : I → E) (hv : Function.Injective v)
    (T t : Finset (Finset I)) (ht : t.Nonempty) (htT : t ⊆ T)
    (hi : ∀ S ∈ T, AffineIndependent ℝ (fun i : S => v i))
    (he : ∀ S ∈ T, ∀ U ∈ T, vertexHull v S ∩ vertexHull v U = vertexHull v (S ∩ U)) :
    (⋂ S ∈ t, vertexHull v S) = vertexHull v (t.inf' ht id) := by
  obtain ⟨S,hS⟩ := ht
  let r := t.erase S
  by_cases hr : r.Nonempty
  · have htR : r ⊆ T := (Finset.erase_subset _ _).trans htT
    have ih := hull_intersection_nonempty_family v hv T r hr htR hi he
    have hset : (⋂ U ∈ t, vertexHull v U) =
        (⋂ U ∈ r, vertexHull v U) ∩ vertexHull v S := by
      ext x
      simp only [mem_iInter,mem_inter_iff,r,Finset.mem_erase]
      exact ⟨fun H => ⟨fun i h => H i h.2,H S hS⟩,fun ⟨H,h⟩ i hi =>
        by by_cases hh : i = S
           · exact hh.symm ▸ h
           · exact H i ⟨hh,hi⟩⟩
    have hidx : t.inf' ⟨S,hS⟩ id = (r.inf' hr id) ∩ S := by
      ext x
      rw [Finset.mem_inf' _,Finset.mem_inter,Finset.mem_inf' _]
      simp only [id,r,Finset.mem_erase]
      exact ⟨fun H => ⟨fun i h => H i h.2,H S hS⟩,fun ⟨H,h⟩ i hi =>
        by by_cases hh : i = S
           · exact hh.symm ▸ h
           · exact H i ⟨hh,hi⟩⟩
    obtain ⟨U,hU⟩ := hr
    have hsub : r.inf' ⟨U,hU⟩ id ⊆ U := fun _ hx => ((Finset.mem_inf' _).mp hx) U hU
    rw [hset,ih,hidx]
    exact shrink_glued_simplices v hv hsub (Finset.Subset.refl _) (hi _ (htR hU))
      (hi _ (htT hS)) (he _ (htR hU) _ (htT hS))
  · have hem : r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hr
    have hsing : t = {S} := by
      ext x
      rw [Finset.mem_singleton]
      exact ⟨fun h => by
        by_contra hne
        have H : x ∈ t.erase S := Finset.mem_erase.mpr ⟨hne,h⟩
        change x ∈ r at H
        rw [hem] at H
        exact Finset.notMem_empty _ H,fun h => h ▸ hS⟩
    subst t
    simp
termination_by t.card
decreasing_by exact Finset.card_erase_lt_of_mem hS

/-- A common vertex makes dilation commute with the intersection even at zero. -/
theorem dilate_hull_intersection_family (v : I → E) (hv : Function.Injective v)
    (T t : Finset (Finset I)) (ht : t.Nonempty) (htT : t ⊆ T)
    (hi : ∀ S ∈ T, AffineIndependent ℝ (fun i : S => v i))
    (he : ∀ S ∈ T, ∀ U ∈ T, vertexHull v S ∩ vertexHull v U = vertexHull v (S ∩ U))
    {a : I} (ha : ∀ S ∈ T, a ∈ S) (n : ℕ) :
    (⋂ S ∈ t, (n:ℝ) • vertexHull v S) = (n:ℝ) • vertexHull v (t.inf' ht id) := by
  classical
  obtain ⟨S,hS⟩ := ht
  have hH := hull_intersection_nonempty_family v hv T t ⟨S,hS⟩ htT hi he
  rw [← hH]
  ext x
  simp only [mem_iInter]
  constructor
  · intro hx
    obtain ⟨y,hy,hxy⟩ := hx S hS
    by_cases hz : n = 0
    · subst n
      refine ⟨v a,mem_iInter.mpr (fun i => mem_iInter.mpr (fun h =>
        subset_convexHull ℝ _ ⟨a,ha i (htT h),rfl⟩)),?_⟩
      simpa using hxy
    · have hz' : (n:ℝ) ≠ 0 := by exact_mod_cast hz
      refine ⟨y,mem_iInter.mpr (fun i => mem_iInter.mpr (fun h => ?_)),hxy⟩
      obtain ⟨z,hzi,hxz⟩ := hx i h
      have H : y = z := (smul_right_injective E hz') (hxy.trans hxz.symm)
      exact H ▸ hzi
  · rintro ⟨y,hy,rfl⟩ i hi
    exact ⟨y,(mem_iInter.mp (mem_iInter.mp hy i) hi),rfl⟩

#print axioms hull_intersection_nonempty_family
#print axioms dilate_hull_intersection_family
end KiwiLean.Wave1_1
