import KiwiLean.R399.OnlineSeparation
import KiwiLean.R399.Probes

/-!
# R399 §5: recording ordered probes

All previous tests are retained in S. Therefore the next pair agreeing
on S satisfies exactly the suffix condition of the online bound. The
ambient X may grow between any two steps.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399

variable {V : Type*} {row : V → V → Prop} {X X' S S' : Finset V} {n k w : ℕ}

def ProbeHistory (row : V → V → Prop) (X S : Finset V) (k w n : ℕ) : Prop :=
  ∃ (u v : ℕ → V) (Z W : ℕ → Finset V),
    (∀ i < n, Z i ⊆ X ∧ (Z i).card = 8*k^2 ∧
      (∀ x ∈ Z i, row (u i) x ≠ row (v i) x) ∧ (W i).card ≤ w ∧
      Probe row (4*k^2) (Z i) (W i) ∧ W i ⊆ S) ∧
    ∀ i < n, ∀ j < n, i < j → Agree row (W i) (u j) (v j)

namespace ProbeHistory

theorem empty [Nonempty V] : ProbeHistory row X S k w 0 :=
  ⟨fun _ => Classical.arbitrary V,fun _ => Classical.arbitrary V,
    fun _ => ∅,fun _ => ∅,by simp⟩

theorem mono (h : ProbeHistory row X S k w n) (hx : X ⊆ X') (hs : S ⊆ S') :
    ProbeHistory row X' S' k w n := by
  obtain ⟨u,v,Z,W,hh,hl⟩ := h
  refine ⟨u,v,Z,W,?_,hl⟩
  intro i hi
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hh i hi
  exact ⟨h₁.trans hx,h₂,h₃,h₄,h₅,h₆.trans hs⟩

theorem snoc (h : ProbeHistory row X S k w n) (hs : S ⊆ S')
    {x y : V} {A B : Finset V} (ha : A ⊆ X) (hc : A.card = 8*k^2)
    (hd : ∀ z ∈ A, row x z ≠ row y z) (hw : B.card ≤ w)
    (hp : Probe row (4*k^2) A B) (hb : B ⊆ S') (he : Agree row S x y) :
    ProbeHistory row X S' k w (n+1) := by
  obtain ⟨u,v,Z,W,hh,hl⟩ := h
  refine ⟨fun i => if i < n then u i else x, fun i => if i < n then v i else y,
    fun i => if i < n then Z i else A, fun i => if i < n then W i else B,?_,?_⟩
  · intro i hi
    by_cases h' : i < n
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hh i h'
      simp only [ite_eq_left h']
      exact ⟨h₁,h₂,h₃,h₄,h₅,h₆.trans hs⟩
    · simp only [ite_eq_right h']
      exact ⟨ha,hc,hd,hw,hp,hb⟩
  · intro i _ j hj hij
    have hi : i < n := by omega
    by_cases h' : j < n
    · simp only [ite_eq_left hi,ite_eq_left h']
      exact hl i hi j h' hij
    · simp only [ite_eq_left hi,ite_eq_right h']
      exact fun z hz => he z ((hh i hi).2.2.2.2.2 hz)

/-- Charge w per event; actual expenditure can be strictly smaller. -/
theorem bound {C : Type*} {part : V → C} {parts : Finset C} {a q : ℕ}
    (h : ProbeHistory row X S k w n) (hc : StaticClusters row X part parts a k q) :
    n*w*q ≤ 4*(2*a*w+2)*a*w*X.card := by
  obtain ⟨u,v,Z,W,hh,hl⟩ := h
  have hn := (online_bound (u := u) (v := v) (Z := Z) (W := W) (E := range n) hc
    (fun i hi => (hh i (mem_range.mp hi)).1)
    (fun i hi => (hh i (mem_range.mp hi)).2.1)
    (fun i hi => (hh i (mem_range.mp hi)).2.2.1)
    (fun i hi => (hh i (mem_range.mp hi)).2.2.2.1)
    (fun i hi => (hh i (mem_range.mp hi)).2.2.2.2.1)
    (fun i hi j hj => hl i (mem_range.mp hi) j (mem_range.mp hj))).1
  rw [card_range] at hn
  calc
    _ = n*q*w := by ac_rfl
    _ ≤ 4*(2*a*w+2)*a*X.card*w := Nat.mul_le_mul_right w hn
    _ = _ := by ac_rfl

end ProbeHistory

end KiwiLean.R399
