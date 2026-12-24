import KiwiLean.P25b.Document

/-! R408 §7. Turn the bounded displayed tree into a finite-priority
diagram with a sound reading of every selected tuple. The second
unary node of a gate supplies the unique elastic edge. -/

namespace KiwiLean.P25b.Surgery
open Decode Normalize Finset
set_option autoImplicit false

universe u v
variable {α : Type u} [DecidableEq α] {P : Base α} {Q : Finset (Products P)}
    {ops : Finset (Branch (Colours P))} {X : Type v} {N T : ℕ}
    {t : Picture Q N} {b : Bool} {w : List Event}

theorem Picture.Live.document (l : α → X) (v : t.Live ops)
    (h : t.Every (Limited T N) b w) :
    Document ops l t.raw t.top (tagged t.top.level b w h.here) := by
  induction v generalizing b w with
  | tip => exact Document.point rfl
  | @pass a L t empty step _ ih =>
    exact Document.pass empty step (ih h.2) (tagged_edge _ _ _ _ _ _ _) (by simp [tagged])
  | @gate a L t empty same step _ ih =>
    subst a
    have low := Document.pass (ok := h.2.1) empty step (ih h.2.2)
      (tagged_edge _ _ _ _ _ _ _) (fun _ => rfl)
    exact Document.pass empty step low (tagged_edge _ _ _ _ _ _ _) (by simp [tagged])
  | @fork a o x y mem left right _ _ first second =>
    exact Document.fork mem rfl left right (first h.2.1) (second h.2.2)
      (tagged_edge _ _ _ _ _ _ _) (tagged_edge _ _ _ _ _ _ _) rfl rfl

theorem Picture.Live.diagram (l : α → X) (v : t.Live ops) (h : t.Capped T) :
    ∃ x : Diagram N (bound T N+1) (Key ops Q) X, Proper (book ops Q) x ∧
      (tag x).head = false ∧ (tag x).depth.val = 0 ∧ Semantics (book ops Q) l x t.raw := by
  obtain ⟨x,eq,proper,_,sound⟩ := v.document l (show t.Every _ false [] from h)
  exact ⟨x,proper,by rw [eq]; rfl,by rw [eq]; exact tagged_root ..,sound⟩

#print axioms Picture.Live.diagram
end KiwiLean.P25b.Surgery
