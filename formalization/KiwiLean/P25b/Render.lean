import KiwiLean.P25b.Fork

/-! R408. Semantic interpretation of a tree of operators. Nonempty
leaves carry distinct original points. The ambient position of each
point is recorded at its current state, independently of leaf order. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize
set_option autoImplicit false

universe u
variable {α : Type u} {P : Base α} {A B C : State P}

abbrev Point (P : Base α) := Option (Colours P 1 × α)
abbrev Display (P : Base α) := Normalize.Tree Bool (Branch (Colours P)) (Point P)
abbrev Source (P : Base α) := Normalize.Raw (Gauges P) Bool (Branch (Colours P)) (Point P)

def Arrow.Real (a : Arrow A B) := Agree P.G A.S id a.f
def Fork.Real (p : Fork A B C) := p.l.Real ∧ p.r.Real

variable [DecidableEq α]

inductive Render : Display P → State P → Finset α → (α → α) → Prop
  | empty (A : State P) (d : α → α) : Render (.leaf none) A ∅ d
  | atom (A : State P) (d : α → α) (x : α) (hx : d x ∈ A.S) :
      Render (.leaf (some (paint A (fun _ => ⟨d x,hx⟩),x))) A {x} d
  | fork {A B C : State P} {U V W : Finset α} {e f d : α → α} {kids : Bool → Display P}
      (p : Fork A B C) (moves : p.Real)
      (partition : V = U ∪ W) (disjoint : Disjoint U W)
      (l : Render (kids true) A U e) (r : Render (kids false) B W f)
      (left : ∀ z ∈ U, d z = p.l.f (e z)) (right : ∀ z ∈ W, d z = p.r.f (f z)) :
      Render (.fork p.code kids) C V d

variable {V : Finset α} {d : α → α} {t : Display P}

theorem Render.into (h : Render t A V d) : Set.MapsTo d (↑V : Set α) A.S := by
  induction h with
  | empty => simp [Set.MapsTo]
  | atom A d x hx =>
    intro z hz
    rwa [mem_singleton.mp hz]
  | fork p _ eq _ _ _ l r il ir =>
    intro z hz
    rw [eq] at hz
    rcases mem_union.mp hz with k|k
    · rw [l z k]
      exact p.l.into (il k)
    rw [r z k]
    exact p.r.into (ir k)

theorem Render.congr (h : Render t A V d) {f : α → α} (e : ∀ z ∈ V, f z = d z) :
    Render t A V f := by
  cases h with
  | empty => exact .empty _ _
  | atom A d x hx =>
    have eq := e x (mem_singleton_self _)
    have h := Render.atom A f x (eq.symm ▸ hx)
    simpa only [eq] using h
  | fork p h eq dis l r a b =>
    subst V
    exact .fork p h rfl dis l r (fun z hz => (e z (mem_union_left _ hz)).trans (a z hz))
      (fun z hz => (e z (mem_union_right _ hz)).trans (b z hz))

/-- The extra injection condition can be checked at the root and
then passed down to either child by composition. -/
def Faithful (t : Display P) (A : State P) (V : Finset α) (d : α → α) :=
  Render t A V d ∧ Set.InjOn d (↑V : Set α)

#print axioms Render.into
#print axioms Render.congr
end KiwiLean.P25b
