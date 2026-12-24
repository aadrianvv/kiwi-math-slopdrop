import KiwiLean.R412.CourseSort

/-!
# R412: occupied interval bins and endpoint singletons

Keep a designated left or right endpoint in its own group outside
all grid bins. Either endpoint, or both, can be absent. Interior
positions with equal keys are within one bin width even on a
zero-length temporary edge.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Course

variable {X : Type*} (S : Finset X) (p : X → ℝ)

structure Ends where
  left : X → Prop
  right : X → Prop
  first : ∀ x ∈ S, left x → ∀ y ∈ S, p x ≤ p y
  last : ∀ x ∈ S, right x → ∀ y ∈ S, p y ≤ p x
  unique_left : ∀ x ∈ S, left x → ∀ y ∈ S, left y → x = y
  unique_right : ∀ x ∈ S, right x → ∀ y ∈ S, right y → x = y
  disjoint : ∀ x ∈ S, left x → ¬right x

variable {S p} (P : Ends S p) (U : ℝ)

namespace Ends

def index (x : X) := ⌊p x/(4*U)⌋₊

def top (S : Finset X) (p : X → ℝ) (U : ℝ) := S.sup (index (p := p) U)+2

def key (x : X) := if P.left x then 0 else
  if P.right x then top S p U else index (p := p) U x + 1

variable {x y : X}

theorem middle (hx : x ∈ S) : index (p := p) U x + 1 < top S p U :=
  Nat.succ_lt_succ (Nat.lt_succ_of_le (le_sup (f := index (p := p) U) hx))

theorem lower : P.key U x = 0 ↔ P.left x := by
  by_cases h : P.left x
  · simp [key,h]
  rw [key,ite_eq_right h]
  split <;> simp [top,h]

theorem upper (hx : x ∈ S) : P.key U x = top S p U ↔ P.right x := by
  by_cases h : P.left x
  · simp [key,h,top,P.disjoint x hx h]
  simp [key,h,(middle U hx).ne]

theorem max_key (hx : x ∈ S) : P.key U x ≤ top S p U := by
  unfold key
  split
  · exact Nat.zero_le _
  split
  · exact le_rfl
  · exact (middle U hx).le

theorem interior (hx : 0 < P.key U x) (hu : P.key U x < top S p U) :
    P.key U x = index (p := p) U x + 1 := by
  have hh : ¬ P.left x := fun h => hx.ne' ((P.lower U).mpr h)
  rw [key,ite_eq_right hh] at hu ⊢
  split
  · next h => rw [ite_eq_left h] at hu; exact hu.false.elim
  · exact rfl

variable {U} (hU : 0 < U) (hn : ∀ x ∈ S, 0 ≤ p x)

include hU hn

theorem interval (hx : x ∈ S) :
    let k := index (p := p) U x
    (k:ℝ)*(4*U) ≤ p x ∧ p x < (k+1:ℝ)*(4*U) := by
  have hh : 0 < 4*U := by positivity
  exact ⟨(le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (hn x hx) hh.le)),
    (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)⟩

theorem monotone (hx : x ∈ S) (hy : y ∈ S) (h : P.key U x < P.key U y) :
    p x ≤ p y := by
  by_cases hl : P.key U x = 0
  · exact P.first _ hx ((P.lower U).mp hl) _ hy
  by_cases hr : P.key U y = top S p U
  · exact P.last _ hy ((P.upper U hy).mp hr) _ hx
  have ha := Nat.pos_of_ne_zero hl
  have hb := lt_of_le_of_ne (P.max_key U hy) hr
  have hc := ha.trans h
  rw [P.interior U ha (h.trans hb),P.interior U hc hb] at h
  have hh : (index (p := p) U x:ℝ) + 1 ≤ index (p := p) U y := by
    exact_mod_cast (show index (p := p) U x + 1 ≤ index (p := p) U y by omega)
  exact (interval hU hn hx).2.le.trans ((mul_le_mul_of_nonneg_right hh (by positivity)).trans
    (interval hU hn hy).1)

theorem width (hx : x ∈ S) (hy : y ∈ S) (h : P.key U x = P.key U y) :
    p y ≤ p x + 4*U := by
  by_cases hl : P.key U x = 0
  · rw [P.unique_left _ hx ((P.lower U).mp hl) _ hy ((P.lower U).mp (h.symm.trans hl))]
    linarith
  by_cases hr : P.key U x = top S p U
  · rw [P.unique_right _ hx ((P.upper U hx).mp hr) _ hy ((P.upper U hy).mp (h.symm.trans hr))]
    linarith
  have ha := Nat.pos_of_ne_zero hl
  have hb := lt_of_le_of_ne (P.max_key U hx) hr
  have he := (P.interior U ha hb).symm.trans (h.trans
    (P.interior U (ha.trans_eq h) (h.symm.trans_lt hb)))
  have hh := (interval hU hn hy).2
  rw [← Nat.succ.inj he] at hh
  linarith [(interval hU hn hx).1]

end Ends
end KiwiLean.R412.Routing.Course
