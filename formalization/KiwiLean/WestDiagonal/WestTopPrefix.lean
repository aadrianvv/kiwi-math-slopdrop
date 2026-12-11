import KiwiLean.WestDiagonal.WestFiniteShapes
import Mathlib.Data.List.Sort

namespace KiwiLean.Wave56_7

/-- A strictly decreasing initial segment by value, independent of the
locations of the keys in the original word. -/
def TopPrefix (w T : List Nat) : Prop :=
  T.Pairwise (· > ·) ∧ ∃ R, w.Perm (T++R) ∧ ∀ x ∈ R, ∀ t ∈ T, x < t

theorem TopPrefix.perm {w w' T : List Nat} (h : TopPrefix w T) (p : w'.Perm w) :
    TopPrefix w' T := by
  obtain ⟨hS,R,hP,hC⟩ := h
  exact ⟨hS,R,p.trans hP,hC⟩

theorem TopPrefix.mem {w T : List Nat} (h : TopPrefix w T) {t : Nat} (ht : t ∈ T) :
    t ∈ w := by
  obtain ⟨_,R,hP,_⟩ := h
  exact hP.mem_iff.mpr (List.mem_append_left _ ht)

theorem TopPrefix.lt_of_not_mem {w T : List Nat} (h : TopPrefix w T)
    {x t : Nat} (hx : x ∈ w) (hN : x ∉ T) (ht : t ∈ T) : x < t := by
  obtain ⟨_,R,hP,hC⟩ := h
  exact hC _ ((List.mem_append.mp (hP.mem_iff.mp hx)).resolve_left hN) _ ht

theorem TopPrefix.caps {w T : List Nat} {t : Nat} (h : TopPrefix w (t::T)) :
    Caps w t := by
  obtain ⟨hS,R,hP,hC⟩ := h
  intro x hx
  obtain hx | hx := List.mem_append.mp (hP.mem_iff.mp hx)
  · obtain rfl | hx := List.mem_cons.mp hx
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hS).1 _ hx).le
  · exact (hC _ hx _ (by simp)).le

theorem TopPrefix.unique {w T U : List Nat} (hT : TopPrefix w T) (hU : TopPrefix w U)
    (hL : T.length = U.length) : T = U := by
  induction T generalizing w U with
  | nil => exact (List.eq_nil_of_length_eq_zero hL.symm).symm
  | cons a T ih =>
    cases U with
    | nil => simp at hL
    | cons b U =>
      have e : a = b :=
        le_antisymm (hU.caps _ (hT.mem (by simp))) (hT.caps _ (hU.mem (by simp)))
      subst b
      obtain ⟨hT',R,hP,hTR⟩ := hT
      obtain ⟨hU',S,hQ,hUS⟩ := hU
      have hh : (T++R).Perm (U++S) := by
        apply List.Perm.cons_inv (a:=a)
        exact hP.symm.trans hQ
      have hT'' : TopPrefix (T++R) T :=
        ⟨(List.pairwise_cons.mp hT').2,R,List.Perm.refl _,fun x hx t ht => hTR x hx t (by simp [ht])⟩
      have hU'' : TopPrefix (T++R) U :=
        ⟨(List.pairwise_cons.mp hU').2,S,hh,fun x hx t ht => hUS x hx t (by simp [ht])⟩
      exact congrArg (a::·) (ih hT'' hU'' (by simpa using hL))

theorem TopPrefix.of_dominant {w T : List Nat} (hN : w.Nodup)
    (hs : T.Pairwise (· > ·)) (hM : ∀ t ∈ T, t ∈ w)
    (hLT : ∀ x ∈ w, x ∉ T → ∀ t ∈ T, x < t) : TopPrefix w T := by
  let R := w.filter (· ∉ T)
  have hTN : T.Nodup := hs.imp fun h => ne_of_gt h
  refine ⟨hs,R,?_,?_⟩
  · apply (List.perm_ext_iff_of_nodup hN _).mpr
    · intro a
      simp only [R,List.mem_append,List.mem_filter,decide_eq_true_eq]
      constructor
      · intro h
        by_cases H : a ∈ T
        · exact Or.inl H
        · exact Or.inr ⟨h,H⟩
      · rintro (h | ⟨h,_⟩)
        · exact hM _ h
        · exact h
    · exact List.nodup_append'.mpr ⟨hTN, hN.filter _, fun a ha hr =>
        (of_decide_eq_true (List.mem_filter.mp hr).2) ha⟩
  · intro x hx t ht
    obtain ⟨hx',hxT⟩ := List.mem_filter.mp hx
    exact hLT x hx' (by simpa using hxT) t ht

#print axioms TopPrefix.unique
#print axioms TopPrefix.of_dominant
end KiwiLean.Wave56_7
