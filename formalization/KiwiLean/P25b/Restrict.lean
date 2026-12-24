import KiwiLean.P25b.Context

/-! R408 §6. Erasing leaves preserves every selected position in
the original rendering. No deletion of a node is needed in this lemma. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize
set_option autoImplicit false

universe u
variable {α : Type u} [DecidableEq α] {P : Base α} {A : State P}
    {V : Finset α} {d : α → α} {t : Display P}

theorem Render.labels (h : Render t A V d) : t.labels = V := by
  induction h with
  | empty => rfl
  | atom => rfl
  | fork _ _ part _ _ _ _ _ l r => rw [Display.labels,l,r,← part]

theorem Render.restrict (h : Render t A V d) (U : Finset α) :
    Render (t.restrict U) A (V ∩ U) d := by
  induction h with
  | empty => rw [empty_inter,Display.restrict]; exact .empty _ _
  | atom A d z hz =>
    rw [Display.restrict]
    by_cases inU : z ∈ U
    · rw [ite_eq_left inU,inter_eq_left.mpr (singleton_subset_iff.mpr inU)]
      exact .atom A d z hz
    rw [ite_eq_right inU,disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr inU)]
    exact .empty _ _
  | fork p mv part dis _ _ l r il ir =>
    rw [Display.restrict]
    exact .fork p mv (by rw [part,union_inter_distrib_right])
      (dis.mono inter_subset_left inter_subset_left) il ir
      (fun z hz => l z (mem_inter.mp hz).1) (fun z hz => r z (mem_inter.mp hz).1)

theorem Display.labels_restrict (t : Display P) (V : Finset α) :
    (t.restrict V).labels = t.labels ∩ V := by
  induction t with
  | leaf a =>
    rcases a with _|⟨c,z⟩
    · simp [Display.restrict,Display.labels]
    by_cases hz : z ∈ V
    · simp [Display.restrict,Display.labels,hz,inter_eq_left.mpr (singleton_subset_iff.mpr hz)]
    simp [Display.restrict,Display.labels,hz,disjoint_iff_inter_eq_empty.mp
      (disjoint_singleton_left.mpr hz)]
  | fork _ _ ih => rw [Display.restrict,Display.labels,Display.labels,ih,ih,union_inter_distrib_right]

theorem Layer.labels_fill (l : Layer P) (t : Display P) :
    (l.fill t).labels = l.side.labels ∪ t.labels := by
  cases l with
  | mk o b s =>
    cases b <;> simp [Layer.fill,Display.labels,union_comm]

namespace Context

theorem labels_fill (L : Context P) (t : Display P) :
    (L.fill t).labels = L.labels ∪ t.labels := by
  induction L with
  | nil => simp [Context.labels]
  | cons l L ih =>
    rw [fill_cons,Layer.labels_fill,ih]
    exact (union_assoc ..).symm

theorem labels_append (L M : Context P) :
    Context.labels (L ++ M) = L.labels ∪ M.labels := by
  induction L with
  | nil => simp [Context.labels]
  | cons l L ih =>
    change l.side.labels ∪ Context.labels (L ++ M) = (l.side.labels ∪ Context.labels L) ∪ M.labels
    rw [ih,union_assoc]

theorem labels_restrict (L : Context P) (V : Finset α) :
    (L.restrict V).labels = L.labels ∩ V := by
  induction L with
  | nil => simp [Context.labels,Context.restrict]
  | cons l L ih =>
    change (l.side.restrict V).labels ∪ Context.labels (Context.restrict V L) = (l.side.labels ∪ Context.labels L) ∩ V
    rw [ih,Display.labels_restrict,union_inter_distrib_right]

end Context
#print axioms Render.restrict
end KiwiLean.P25b
