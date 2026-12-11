import KiwiLean.Wave5_7.Crossings
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Sum

namespace KiwiLean.Wave5_7

open Relation Finset
open scoped Classical

variable {T V E : Type*} [Fintype T] [Fintype V] {D : RootedIndex T}

noncomputable def RootedCore.corePieces (C : RootedCore D) : Finset C.Colour :=
  Finset.univ.image Sum.inl

omit [Fintype T] in
theorem RootedCore.corePieces_card (C : RootedCore D) : C.corePieces.card = C.core.card := by
  simp [RootedCore.corePieces,Finset.card_image_of_injective,Sum.inl_injective]

omit [Fintype T] in
theorem RootedCore.otherPieces_card (C : RootedCore D) : Fintype.card C.Colour - C.corePieces.card =
    2*C.core.card := by
  rw [C.corePieces_card]
  simp only [RootedCore.Colour,Fintype.card_sum,Fintype.card_coe]
  omega

omit [Fintype T] [Fintype V] in
theorem core_part_card (C : RootedCore D) (ends : E → V × V) (bag : T → Finset V)
    (home : E → T) (S : Finset E) (w : ℕ)
    (hbag : ∀ t, (bag t).card ≤ w)
    (hhome : ∀ e ∈ S, (ends e).1 ∈ bag (home e) ∧ (ends e).2 ∈ bag (home e))
    (hloop : ∀ e ∈ S, (ends e).1 ≠ (ends e).2)
    (hsimple : Set.InjOn (fun e => ({(ends e).1,(ends e).2} : Finset V)) ↑S)
    (i : C.Colour) (hi : i ∈ C.corePieces) :
    (partEdges (edgePart C.colour home) S i).card ≤ w.choose 2 := by
  classical
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  let P := partEdges (edgePart C.colour home) S (Sum.inl j)
  let f (e : E) : Finset V := {(ends e).1, (ends e).2}
  have HH (e : E) (he : e ∈ P) : f e ∈ (bag j.val).powersetCard 2 := by
    obtain ⟨hS,hc⟩ := Finset.mem_filter.mp (show e ∈ _ from he)
    have hJ : home e = j.val := by
      change C.colour (home e) = Sum.inl j at hc
      by_cases h : home e ∈ C.core
      · rw [C.core_coloured _ h] at hc
        exact congrArg Subtype.val (Sum.inl.inj hc)
      · simp [RootedCore.colour,h] at hc
        split at hc <;> simp at hc
    have hB := hhome e hS
    rw [hJ] at hB
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨hB.1, Finset.singleton_subset_iff.mpr hB.2⟩
    · simp [f,hloop e hS]
  calc
    P.card = (P.image f).card := (Finset.card_image_of_injOn (hsimple.mono (partEdges_subset _ _ _))).symm
    _ ≤ ((bag j.val).powersetCard 2).card := Finset.card_le_card (by
      intro A hA
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hA
      exact HH e he)
    _ = _ := Finset.card_powersetCard _ _
    _ ≤ _ := Nat.choose_le_choose 2 (hbag j.val)

omit [Fintype T] in
theorem exact_sparsifier_of_rooted_core
    (C : RootedCore D) (ends : E → V × V) (bag : T → Finset V) (home : E → T)
    (S : Finset E) (X : Finset V) (w L : ℕ) {F : Finset E}
    (hConn : connects ends F X) (hF : F ⊆ S) (hL : F.card ≤ L)
    (hbag : ∀ t, (bag t).card ≤ w+1)
    (hhome : ∀ e ∈ S, (ends e).1 ∈ bag (home e) ∧ (ends e).2 ∈ bag (home e))
    (hloop : ∀ e ∈ S, (ends e).1 ≠ (ends e).2)
    (hsimple : Set.InjOn (fun e => ({(ends e).1,(ends e).2} : Finset V)) ↑S)
    (hpath : ∀ x {u v}, x ∈ bag u → x ∈ bag v →
      ReflTransGen (fun a b => RootedCore.rootedAdj D a b ∧ x ∈ bag a ∧ x ∈ bag b) u v)
    (hX : ∀ x ∈ X, ∃ t ∈ C.core, x ∈ bag t)
    (hcore : C.core.card ≤ 2*X.card) :
    ∃ K, Preserves ends S K X ∧
      K.card ≤ 2*X.card*((w+1).choose 2) + 4*X.card*(2^(2*w+2)*L) := by
  classical
  let A := bagInter bag C.boundary
  have hc : C.corePieces.card ≤ 2*X.card := C.corePieces_card.trans_le hcore
  have ho : Fintype.card C.Colour - C.corePieces.card ≤ 4*X.card := by
    rw [C.otherPieces_card]
    omega
  apply exact_sparsifier_of_partition ends (edgePart C.colour home) S C.corePieces A X
    L ((w+1).choose 2) (2*w+2) _ _ hF hL hConn ?_ ?_ ?_ ?_ hc ho
  · intro i j x y z hij hxy hyz
    exact bagInter_shared _ ends bag C.colour C.boundary home S hhome C.rooted_boundary_cross
      hpath hij hxy hyz
  · intro i a b hab
    obtain ⟨t,ht,ha,hb⟩ := vertex_touches_bag ends bag C.colour home S hhome hab
    have HH (v : V) (hv : v ∈ X) (h : v ∈ bag t) : v ∈ A i := by
      obtain ⟨j,hj,hvj⟩ := hX v hv
      exact ht ▸ bagInter_terminal _ bag C.colour C.boundary C.rooted_boundary_cross hpath
        h hvj (C.home_in_boundary hj)
    exact ⟨fun h => HH a h ha,fun h => HH b h hb⟩
  · exact core_part_card C ends bag home S (w+1) hbag hhome hloop hsimple
  · intro i _
    have H := bagInter_card bag C.boundary i (w+1) 2 hbag (C.boundary_card i)
    omega

#print axioms exact_sparsifier_of_rooted_core
end KiwiLean.Wave5_7
