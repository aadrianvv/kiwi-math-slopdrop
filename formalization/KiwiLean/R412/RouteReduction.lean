import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# R412 §4: common reduction of directed link routes

In a chart of at least two links the first and last links determine the
end-star contributions. Each internal node contributes the cost of the
turn from its incoming to its outgoing link. Strictly interior links also
contribute their full endpoint distance.

We delete a subwalk only between repeated *directed* interior links.
No transition at either end star changes. The word reduction is independent
of the cost arrays and preserves every relation on consecutive links.
Thus it works simultaneously for the clocks and the radial term, even
when the maximum must come before minimization over routes.
-/

set_option autoImplicit false

namespace KiwiLean.R412

variable {L B X : Type*}

namespace Interior

/-- Legality of the transitions of a route with fixed first and last
links. An empty interior still allows one transition. -/
def legal (next : L → L → Prop) : L → List L → L → Prop
  | e, [], f => next e f
  | e, a :: tail, f => next e a ∧ legal next a tail f

/-- Internal short-tree costs and strictly interior long-link costs. -/
def charge (turn : L → L → ℝ) (link : L → ℝ) : L → List L → L → ℝ
  | e, [], f => turn e f
  | e, a :: tail, f => turn e a + link a + charge turn link a tail f

theorem legal_suffix {next : L → L → Prop} (e a f : L) (p s : List L)
    (h : legal next e (p ++ a :: s) f) : legal next a s f := by
  induction p generalizing e with
  | nil => exact h.2
  | cons c p ih => exact ih c h.2

theorem charge_suffix {turn : L → L → ℝ} {link : L → ℝ}
    (ht : ∀ a b, 0 ≤ turn a b) (hl : ∀ a, 0 ≤ link a)
    (e a f : L) (p s : List L) :
    charge turn link a s f ≤ charge turn link e (p ++ a :: s) f := by
  induction p generalizing e with
  | nil =>
    simp only [List.nil_append,charge]
    exact le_add_of_nonneg_left (add_nonneg (ht _ _) (hl _))
  | cons c p ih =>
    rw [List.cons_append,charge]
    exact (ih c).trans (le_add_of_nonneg_left (add_nonneg (ht _ _) (hl _)))

variable [DecidableEq L]

/-- Retain the suffix beginning at the first occurrence of a. -/
def fromLink (a : L) : List L → List L
  | [] => []
  | b :: s => if a = b then b :: s else fromLink a s

theorem fromLink_spec (a : L) (p : List L) (h : a ∈ p) :
    ∃ r s, p = r ++ a :: s ∧ fromLink a p = a :: s := by
  induction p with
  | nil => simp at h
  | cons b p ih =>
    by_cases hab : a = b
    · subst b
      exact ⟨[],p,rfl,by simp [fromLink]⟩
    obtain ⟨r,s,he,hf⟩ := ih ((List.mem_cons.mp h).resolve_left hab)
    exact ⟨b :: r,s,by rw [List.cons_append,he],by rw [fromLink,ite_eq_right hab,hf]⟩

/-- Retain an occurrence of each repeated link and erase the loop before it. -/
def reduce : List L → List L
  | [] => []
  | a :: tail => if a ∈ reduce tail then fromLink a (reduce tail) else a :: reduce tail

theorem nodup_reduce (p : List L) : (reduce p).Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons a p ih =>
    rw [reduce]
    split
    · rename_i h
      obtain ⟨r,s,he,hf⟩ := fromLink_spec _ _ h
      rw [hf]
      rw [he] at ih
      exact ih.of_append_right
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem legal_reduce {next : L → L → Prop} {e f : L} {p : List L}
    (h : legal next e p f) : legal next e (reduce p) f := by
  induction p generalizing e with
  | nil => exact h
  | cons a p ih =>
    obtain ⟨h₁,h₂⟩ := h
    have hh := ih h₂
    rw [reduce]
    split
    · rename_i h'
      obtain ⟨r,s,he,hf⟩ := fromLink_spec _ _ h'
      rw [he] at hh
      rw [hf]
      exact ⟨h₁,legal_suffix a a f r s hh⟩
    · exact ⟨h₁,hh⟩

theorem charge_reduce {turn : L → L → ℝ} {link : L → ℝ}
    (ht : ∀ a b, 0 ≤ turn a b) (hl : ∀ a, 0 ≤ link a) (e f : L) (p : List L) :
    charge turn link e (reduce p) f ≤ charge turn link e p f := by
  induction p generalizing e with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [reduce]
    split
    · rename_i h
      obtain ⟨r,s,he,hf⟩ := fromLink_spec _ _ h
      have hh := charge_suffix ht hl a a f r s
      rw [← he] at hh
      rw [hf,charge,charge]
      exact add_le_add_right (hh.trans (ih a)) _
    · rw [charge,charge]
      exact add_le_add_right (ih a) _

end Interior

/-- The two small cases avoid counting a common edge twice. -/
inductive Route (L : Type*) where
  | stay
  | single (e : L)
  | many (first : L) (interior : List L) (last : L)
  deriving DecidableEq

/-- Directed links of the cluster graph; reversing immediately is forbidden. -/
structure Links (B L : Type*) where
  src : L → B
  dst : L → B

def Links.next (G : Links B L) (e f : L) : Prop :=
  G.dst e = G.src f ∧ G.src e ≠ G.dst f

def Route.valid (G : Links B L) (s t : B) : Route L → Prop
  | .stay => s = t
  | .single e => G.src e = s ∧ G.dst e = t
  | .many e p f => G.src e = s ∧ G.dst f = t ∧ Interior.legal G.next e p f

/-- One coordinate sum on connecting charts, in its local additive form. -/
structure ChartCost (X L : Type*) where
  stay : X → X → ℝ
  single : L → X → X → ℝ
  start : L → X → ℝ
  stop : L → X → ℝ
  turn : L → L → ℝ
  link : L → ℝ
  turn_nonneg : ∀ a b, 0 ≤ turn a b
  link_nonneg : ∀ a, 0 ≤ link a

def ChartCost.cost (C : ChartCost X L) (x y : X) : Route L → ℝ
  | .stay => C.stay x y
  | .single e => C.single e x y
  | .many e p f => C.start e x + Interior.charge C.turn C.link e p f + C.stop f y

namespace Route

def length : Route L → ℕ
  | .stay => 0
  | .single _ => 1
  | .many _ p _ => p.length + 2

variable [DecidableEq L]

def shorten : Route L → Route L
  | .stay => .stay
  | .single e => .single e
  | .many e p f => .many e (Interior.reduce p) f

theorem valid_shorten {G : Links B L} {s t : B} {p : Route L} (h : valid G s t p) :
    valid G s t (shorten p) := by
  cases p with
  | stay | single => exact h
  | many e p f => exact ⟨h.1,h.2.1,Interior.legal_reduce h.2.2⟩

theorem shorten_length [Fintype L] (p : Route L) :
    p.shorten.length ≤ Fintype.card L + 2 := by
  cases p with
  | stay => exact Nat.zero_le _
  | single => exact Nat.le_add_left _ _
  | many e p f => exact Nat.add_le_add_right (Interior.nodup_reduce p).length_le_card _

theorem shorten_cost (C : ChartCost X L) (x y : X) (p : Route L) :
    C.cost x y p.shorten ≤ C.cost x y p := by
  cases p with
  | stay | single => exact le_rfl
  | many e p f =>
    simp only [shorten,ChartCost.cost]
    exact add_le_add_left (add_le_add_right
      (Interior.charge_reduce C.turn_nonneg C.link_nonneg e f p) _) _

end Route

end KiwiLean.R412
