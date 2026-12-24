import KiwiLean.P25b.DecodeGap
import KiwiLean.P25b.GapTree

/-! R408 §7. Finite equality data and optional leaf labels on the
priority trees. A gap match is allowed to omit an initial segment.
We record its product and the true levels it traverses. -/
namespace KiwiLean.P25b.Decode
set_option autoImplicit false

variable {N D : ℕ} {A Q M : Type*} [Monoid M] {r : Q → Q → Prop}

abbrev Mark (N D : ℕ) (A Q : Type*) := (Tag N D × A) × Option Q
abbrev Diagram (N D : ℕ) (A Q : Type*) := Plan (Mark N D A Q)

def opt (r : Q → Q → Prop) : Option Q → Option Q → Prop
  | none, _ => True
  | some a, some b => r a b
  | some _, none => False

instance [IsPreorder Q r] : IsPreorder (Option Q) (opt r) where
  refl := by rintro (_|a); exact trivial; exact refl_of r a
  trans := by
    rintro (_|a) (_|b) (_|c) <;> simp only [opt] <;> try tauto
    exact trans_of r

theorem opt_wqo (h : WellQuasiOrdered r) : WellQuasiOrdered (opt r) := by
  intro f
  by_cases e : ∃ i, f i = none
  · obtain ⟨i,hi⟩ := e
    exact ⟨i,i+1,by omega,by rw [hi]; exact trivial⟩
  have ex (i) : ∃ a, f i = some a := by
    cases t : f i with
    | none => exact (e ⟨i,t⟩).elim
    | some a => exact ⟨_,rfl⟩
  choose g hg using ex
  obtain ⟨i,j,lt,hg'⟩ := h g
  exact ⟨i,j,lt,by rw [hg,hg]; exact hg'⟩

def same (r : Q → Q → Prop) (a b : Mark N D A Q) := a.1 = b.1 ∧ opt r a.2 b.2

instance [IsPreorder Q r] : IsPreorder (Mark N D A Q) (same r) where
  refl _ := ⟨rfl,refl_of (opt r) _⟩
  trans _ _ _ a b := ⟨a.1.trans b.1,trans_of (opt r) a.2 b.2⟩

theorem comparable [Finite A] [IsPreorder Q r] (h : WellQuasiOrdered r)
    (f : ℕ → Diagram N D A Q) (b : ∀ i, (f i).Bounded (N+D)) :
    ∃ i j, i < j ∧ Plan.Gap (same r) (f i) (f j) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite (Tag N D)
  have w : WellQuasiOrdered (same (N := N) (D := D) (A := A) r) :=
    (Finite.wellQuasiOrdered Eq).prod (opt_wqo h)
  exact Plan.gap_wqo w (N+D) f b

def tag : Diagram N D A Q → Tag N D
  | .leaf _ a | .fork _ a _ _ => a.1.1

def side (b : Bool) (x y : Diagram N D A Q) := if b then x else y

/-- An actual downward path whose skipped nodes all have priority at
least the priority of its final node. -/
inductive Jump (edge : A → Bool → M) : Diagram N D A Q → Tag N D → M → Prop
  | here {x} : Jump edge x (tag x) 1
  | down {p a x y z g} (b : Bool) (bound : z.priority ≤ p)
      (rest : Jump edge (side b x y) z g) :
      Jump edge (.fork p a x y) z (edge a.1.2 b * g)

/-- A physical path staying at or above k. -/
inductive Band (edge : A → Bool → M) (k : Fin N) : Diagram N D A Q → Tag N D → M → Prop
  | here {x} (high : k ≤ (tag x).level) : Band edge k x (tag x) 1
  | down {p a x y z g} (b : Bool) (high : k ≤ a.1.1.level)
      (rest : Band edge k (side b x y) z g) :
      Band edge k (.fork p a x y) z (edge a.1.2 b * g)

inductive Legal : Diagram N D A Q → Prop
  | leaf {a} : Legal (.leaf a.1.1.priority a)
  | fork {a x y} (step : ∀ b, Edge a.1.1 (tag (side b x y)))
      (kids : ∀ b, Legal (side b x y)) : Legal (.fork a.1.1.priority a x y)

variable {x : Diagram N D A Q} {z : Tag N D} {edge : A → Bool → M} {g : M}

theorem Legal.prio (l : Legal x) : x.priority = (tag x).priority := by
  cases l <;> rfl

theorem Legal.bound (l : Legal x) : x.Bounded (N+D) := by
  induction l with
  | @leaf a => exact a.1.1.bound
  | @fork a _ _ _ _ ih => exact ⟨a.1.1.bound,ih true,ih false⟩

theorem Jump.priority (j : Jump edge x z g) (l : Legal x) : z.priority ≤ (tag x).priority := by
  rw [← l.prio]
  cases j with
  | here => exact l.prio.ge
  | down _ h => exact h


theorem Jump.depth (j : Jump edge x z g) (l : Legal x) (hi : N ≤ z.priority) :
    (tag x).depth.val < z.depth.val ∨ (tag x = z ∧ g = 1) := by
  induction j with
  | here => exact .inr ⟨rfl,rfl⟩
  | @down p a y w z g b _ rest ih =>
    cases l with
    | fork step kids =>
      have next := (step b).depth (hi.trans (rest.priority (kids b)))
      have m := ih (kids b) hi
      change a.1.1.depth.val < z.depth.val ∨ _
      rcases m with lt|⟨eq,_⟩
      · exact .inl (by omega)
      rw [eq] at next
      exact .inl (by omega)

theorem Jump.count (j : Jump edge x z g) (l : Legal x) (k : Fin N) (hi : k.val ≤ z.priority) :
    ((tag x).count k).val ≤ (z.count k).val := by
  induction j with
  | here => exact le_rfl
  | @down p a y w z g b _ rest ih =>
    cases l with
    | fork step kids =>
      have next := (step b).count k (hi.trans (rest.priority (kids b)))
      have m := ih (kids b) hi
      exact (Nat.le_add_right ..).trans (next.ge.trans m)

theorem Jump.band (j : Jump edge x z g) (l : Legal x) (k : Fin N) (hi : k.val ≤ z.priority)
    (start : k ≤ (tag x).level) (same : (tag x).count k = z.count k) :
    Band edge k x z g := by
  induction j with
  | here => exact .here start
  | @down p a y w z g b _ rest ih =>
    cases l with
    | fork step kids =>
      have next := (step b).count k (hi.trans (rest.priority (kids b)))
      have m := rest.count (kids b) k hi
      change a.1.1.count k = z.count k at same
      rw [same] at next
      have up : k ≤ (tag (side b y w)).level := by
        by_contra! h
        rw [ite_eq_left h] at next
        omega
      rw [ite_eq_right (not_lt.mpr up),Nat.add_zero] at next
      exact .down b start (ih (kids b) hi up (Fin.ext next))

#print axioms comparable
#print axioms Jump.band
end KiwiLean.P25b.Decode
