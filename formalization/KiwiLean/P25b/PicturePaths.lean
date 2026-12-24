import KiwiLean.P25b.Picture
import KiwiLean.P25b.StageTag

/-! R408 §6. Displayed paths including the guard nodes and the
incoming elastic edge of every head. -/
namespace KiwiLean.P25b.Surgery.Picture
set_option autoImplicit false

universe u
variable {α : Type u} {P : Base α} {Q : Finset (Products P)} {N : ℕ}

/-- The root of t has incoming flag b, and w contains exactly its
ancestors and their incoming flags, nearest first. -/
def Every (R : List Event → Prop) : Picture Q N → Bool → List Event → Prop
  | tip a _ _, b, w => R (visit a.level b w)
  | pass a _ t, b, w =>
    let v := visit a.level b w
    R v ∧ Every R t false v
  | gate a _ t, b, w =>
    let v := visit a.level b w
    let u := visit a.level false v
    R v ∧ R u ∧ Every R t true u
  | fork a _ x y, b, w =>
    let v := visit a.level b w
    R v ∧ Every R x false v ∧ Every R y false v

def Capped (T : ℕ) (t : Picture Q N) := Every (Limited T N) t false []

variable {R S : List Event → Prop} {t : Picture Q N} {b : Bool} {w : List Event}

theorem Every.here (h : Every R t b w) : R (visit t.top.level b w) := by
  cases t with
  | tip => exact h
  | _ => exact h.1

theorem Every.mono (h : Every R t b w) (f : ∀ w, R w → S w) : Every S t b w := by
  induction t generalizing b w with
  | tip => exact f _ h
  | pass _ _ _ ih => exact ⟨f _ h.1,ih h.2⟩
  | gate _ _ _ ih => exact ⟨f _ h.1,f _ h.2.1,ih h.2.2⟩
  | fork _ _ _ _ l r => exact ⟨f _ h.1,l h.2.1,r h.2.2⟩

theorem Every.both (h : Every R t b w) (g : Every S t b w) :
    Every (fun v => R v ∧ S v) t b w := by
  induction t generalizing b w with
  | tip => exact ⟨h,g⟩
  | pass _ _ _ ih => exact ⟨⟨h.1,g.1⟩,ih h.2 g.2⟩
  | gate _ _ _ ih => exact ⟨⟨h.1,g.1⟩,⟨h.2.1,g.2.1⟩,ih h.2.2 g.2.2⟩
  | fork _ _ _ _ l r => exact ⟨⟨h.1,g.1⟩,l h.2.1 g.2.1,r h.2.2 g.2.2⟩

theorem every_of (f : ∀ w, R w) (t : Picture Q N) (b : Bool) (w : List Event) :
    Every R t b w := by
  induction t generalizing b w with
  | tip => exact f _
  | pass _ _ _ ih => exact ⟨f _,ih _ _⟩
  | gate _ _ _ ih => exact ⟨f _,f _,ih _ _⟩
  | fork _ _ _ _ l r => exact ⟨f _,l _ _,r _ _⟩

theorem Every.advance {k T : ℕ} (h : Every (Limited T k) t b w)
    (g : Every (Stopped k T) t b w) : Every (Limited T (k+1)) t b w :=
  (h.both g).mono (fun _ z => z.1.next z.2)

#print axioms Every.advance
end KiwiLean.P25b.Surgery.Picture
