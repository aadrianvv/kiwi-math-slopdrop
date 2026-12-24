import KiwiLean.P25b.Render

/-! R408 §§5–6. Unmarked contexts in outermost-to-innermost order.
Restriction erases leaf data while leaving every operation in place. -/

namespace KiwiLean.P25b
open Finset Normalize
set_option autoImplicit false

universe u

structure Layer {α : Type u} (P : Base α) where
  op : Branch (Colours P)
  dir : Bool
  side : Display P

abbrev Context {α : Type u} (P : Base α) := List (Layer P)

variable {α : Type u} {P : Base α}

def Layer.fill (l : Layer P) (t : Display P) : Display P :=
  .fork l.op (fun b => if b = l.dir then t else l.side)

def Layer.edge (l : Layer P) : Products P := l.op.edge l.dir

def Context.fill (L : Context P) (t : Display P) : Display P :=
  L.foldr Layer.fill t

def Context.prod (L : Context P) : Products P :=
  (L.map Layer.edge).prod

@[simp] theorem Context.fill_nil (t : Display P) : Context.fill [] t = t := rfl
@[simp] theorem Context.fill_cons (l : Layer P) (L : Context P) (t : Display P) :
    Context.fill (l :: L) t = l.fill (L.fill t) := rfl

theorem Context.fill_append (L M : Context P) (t : Display P) :
    Context.fill (L ++ M) t = L.fill (M.fill t) := by
  simp [Context.fill]

@[simp] theorem Context.prod_nil : Context.prod (P := P) [] = 1 := rfl
@[simp] theorem Context.prod_cons (l : Layer P) (L : Context P) :
    Context.prod (l :: L) = l.edge * Context.prod L := rfl

theorem Context.prod_append (L M : Context P) :
    Context.prod (L ++ M) = Context.prod L * Context.prod M := by
  simp [Context.prod]

variable [DecidableEq α]

def Display.labels : Display P → Finset α
  | .leaf none => ∅
  | .leaf (some (_,x)) => {x}
  | .fork _ kids => labels (kids true) ∪ labels (kids false)

def Display.restrict (V : Finset α) : Display P → Display P
  | .leaf none => .leaf none
  | .leaf (some (c,x)) => .leaf (if x ∈ V then some (c,x) else none)
  | .fork o kids => .fork o (fun b => restrict V (kids b))

def Context.labels (L : Context P) : Finset α :=
  L.foldr (fun l V => l.side.labels ∪ V) ∅

def Context.restrict (V : Finset α) (L : Context P) : Context P :=
  L.map (fun l => {l with side := l.side.restrict V})

@[simp] theorem Context.prod_restrict (V : Finset α) (L : Context P) :
    Context.prod (L.restrict V) = Context.prod L := by
  simp only [Context.restrict,Context.prod,List.map_map]
  rfl

#print axioms Context.prod_append
end KiwiLean.P25b
