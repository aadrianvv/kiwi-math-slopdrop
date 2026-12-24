import KiwiLean.R412.PathCertificate
import Mathlib.Data.Finset.Card

/-!
# R412: the path-length bound in the separation oracle

A walk records arbitrary edge-variable choices, not just its vertices.
Erase cycles without increasing cost. The induction parameter is the
set of possible sources of a traversed edge: after the last visit to
the initial point that set shrinks.
-/

set_option autoImplicit false

namespace KiwiLean.R412.Adaptive

variable {V : Type*} {m : ℕ}

inductive LabelWalk (links : V → V → List (Fin m)) (S : Finset V) :
    V → V → List (Fin m) → Prop
  | nil (u) : LabelWalk links S u u []
  | cons {u z v i p} (hu : u ∈ S) (hi : i ∈ links u z)
      (tail : LabelWalk links S z v p) : LabelWalk links S u v (i :: p)

namespace LabelWalk

variable {links : V → V → List (Fin m)} {S T : Finset V} {u v : V}
  {p : List (Fin m)} {y : Point m}

theorem mono (hp : LabelWalk links S u v p) (h : S ⊆ T) : LabelWalk links T u v p := by
  induction hp with
  | nil => exact .nil _
  | cons hu hi _ ih => exact .cons (h hu) hi ih

theorem avoid [DecidableEq V] (hp : LabelWalk links S u v p)
    (hy : ∀ a b i, i ∈ links a b → 0 ≤ y i) (x : V) :
    LabelWalk links (S.erase x) u v p ∨
    ∃ z i q, i ∈ links x z ∧ LabelWalk links (S.erase x) z v q ∧
      cost y (i :: q) ≤ cost y p := by
  induction hp with
  | nil => exact Or.inl (.nil _)
  | @cons u z v i p hu hi _ ih =>
    rcases ih with h|⟨a,j,q,hj,hq,hl⟩
    · by_cases he : u = x
      · subst x
        exact Or.inr ⟨z,i,p,hi,h,le_rfl⟩
      · exact Or.inl (.cons (Finset.mem_erase.mpr ⟨he,hu⟩) hi h)
    · exact Or.inr ⟨a,j,q,hj,hq,hl.trans (le_add_of_nonneg_left (hy _ _ _ hi))⟩

theorem shorten (hp : LabelWalk links S u v p)
    (hy : ∀ a b i, i ∈ links a b → 0 ≤ y i) :
    ∃ q, LabelWalk links S u v q ∧ q.length ≤ S.card ∧ cost y q ≤ cost y p := by
  classical
  induction S using Finset.strongInductionOn generalizing u v p with
  | _ S ih =>
    cases hp with
    | nil => exact ⟨[],.nil _,Nat.zero_le _,le_rfl⟩
    | @cons u z v i p hu hi ht =>
      have he := (LabelWalk.cons hu hi ht).avoid hy u
      rcases he with h|⟨a,j,q,hj,hq,hl⟩
      · cases h with
        | cons h => exact (Finset.notMem_erase _ _ h).elim
      obtain ⟨r,hr,hc,hw⟩ := ih (S.erase u) (Finset.erase_ssubset hu) hq
      refine ⟨j::r,.cons hu hj (hr.mono (Finset.erase_subset _ _)),?_,?_⟩
      · rw [List.length_cons]
        exact Nat.succ_le_of_lt (hc.trans_lt (Finset.card_erase_lt_of_mem hu))
      · exact (add_le_add_right hw (y j)).trans hl

end LabelWalk

end KiwiLean.R412.Adaptive
