import KiwiLean.P25b.DecodePlan
import KiwiLean.P25b.Branch

/-! R408 §7. A matched rigid child is adjacent. On a matched elastic
edge, the target starts with the same elastic edge because the
protected role is an equality label. Its endpoints already have the
required level. The remaining gap has no lower levels, so the first
edge absorbs the skipped product. -/
namespace KiwiLean.P25b.Decode
open Normalize
set_option autoImplicit false

structure Alphabet (A : Type*) (C : ℕ → Type*) where
  node : A → Branch C
  elastic : A → Bool → Bool
  atom : A → Option (C 1)

variable {A Q : Type*} {C : ℕ → Type*} {N D : ℕ} (B : Alphabet A C)

def Alphabet.edge (a : A) (b : Bool) := (B.node a).edge b

/-- The last field is the absorption identity on the expanded path
from the middle guard node along the elastic edge. -/
structure Link (parent : Tag N D) (a : A) (b : Bool) (x : Diagram N D A Q) : Prop where
  step : Edge parent (tag x)
  flag : (tag x).head = B.elastic a b
  sync : B.elastic a b = true → (tag x).level = parent.level
  absorb : B.elastic a b = true → ∀ z g, Band B.edge parent.level x z g →
    z.level = parent.level → B.edge a b * g = B.edge a b

inductive Proper : Diagram N D A Q → Prop
  | leaf {a} : Proper (.leaf a.1.1.priority a)
  | fork {a x y} (links : ∀ b, Link B a.1.1 a.1.2 b (side b x y))
      (kids : ∀ b, Proper (side b x y)) : Proper (.fork a.1.1.priority a x y)

variable {B} {a : A} {b : Bool} {v : Tag N D} {x y : Diagram N D A Q} {g : Transfers C}

theorem Proper.legal (h : Proper B x) : Legal x := by
  induction h with
  | leaf => exact .leaf
  | fork links _ ih => exact .fork (fun b => (links b).step) ih

theorem Link.high (l : Link B v a b x) (h : B.elastic a b = false) :
    N ≤ (tag x).priority := by
  simp [Tag.priority,l.flag,h]

theorem Link.rigid (l : Link B v a b x) (m : Link B v a b y)
    (j : Jump B.edge y (tag x) g) (p : Proper B y) (h : B.elastic a b = false) :
    g = 1 := by
  rcases j.depth p.legal (l.high h) with lt|ok
  · rw [m.step.depth (m.high h),l.step.depth (l.high h)] at lt
    exact (lt_irrefl _ lt).elim
  exact ok.2

theorem Link.preserve (l : Link B v a b x) (m : Link B v a b y)
    (j : Jump B.edge y (tag x) g) (p : Proper B y) :
    B.edge a b * g = B.edge a b := by
  cases h : B.elastic a b with
  | false => rw [l.rigid m j p h,mul_one]
  | true =>
    have base {u : Diagram N D A Q} (s : Link B v a b u) :
        v.level.val ≤ (tag u).priority ∧ (tag u).count v.level = v.count v.level := by
      have hi : v.level.val ≤ (tag u).priority := by simp [Tag.priority,s.flag,h,s.sync h]
      refine ⟨hi,Fin.ext ?_⟩
      rw [s.step.count _ hi,s.sync h,ite_eq_right (lt_irrefl _),Nat.add_zero]
    have band := j.band p.legal _ (base l).1 (m.sync h).ge ((base m).2.trans (base l).2.symm)
    exact m.absorb h _ _ band (l.sync h)

#print axioms Link.preserve
end KiwiLean.P25b.Decode
