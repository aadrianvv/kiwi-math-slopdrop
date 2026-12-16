import KiwiLean.R399.Representatives
import KiwiLean.R399.ProbeHistory

/-!
# R399 §5: local certificates and the own-cost bound

A certificate records a number of crossing charges, pairwise separated
rows, and a time-ordered probe history. The size it pays for is only the
difference between two consecutive levels. This is the reason it can
survive arbitrary propagations from coarser levels.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399

variable {V C : Type*} {row : V → V → Prop} {A A' S S' T T' X F : Finset V}
  {a b k H q w : ℕ}

def Separated (row : V → V → Prop) (X : Finset V) (k : ℕ) (F : Finset V) : Prop :=
  ∀ u ∈ F, ∀ v ∈ F, u ≠ v → 2*k^2 < (disagree row X u v).card

namespace Separated

theorem mono (h : Separated row A k F) (ha : A ⊆ A') :
    Separated row A' k F := fun u hu v hv hne =>
  (h u hu v hv hne).trans_le (card_le_card (disagree_mono ha u v))

theorem insert_row [DecidableEq V] (h : Separated row X k F) {u : V}
    (hu : ∀ v ∈ F, 2*k^2 < (disagree row X u v).card) :
    Separated row X k (insert u F) := by
  intro x hx y hy hne
  rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
  · exact (hne rfl).elim
  · exact hu _ hy'
  · have he : disagree row X x y = disagree row X y x := by
      ext z
      simp only [mem_disagree,ne_comm]
    rw [he]
    exact hu _ hx'
  · exact h x hx' y hy' hne

theorem bound {part : V → C} {parts : Finset C} (h : Separated row X k F)
    (hc : StaticClusters row X part parts a k q) :
    F.card*q ≤ 2*a*X.card := by
  refine le_trans (Nat.mul_le_mul_right q (card_le_card_of_injOn part ?_ ?_)) hc.size
  · exact fun u _ => hc.inside u
  · intro u hu v hv he
    by_contra hne
    exact (h u hu v hv hne).not_ge (hc.diameter u v he)

end Separated

variable [Fintype V] [LinearOrder V] {P : Finset V → V → C}

/-- A certificate at S relative to its finer neighbour A and coarser
neighbour T. By design, costs incurred at coarser levels need not be
charged a second time. -/
def Certificate (row : V → V → Prop) (P : Finset V → V → C)
    (q k H w : ℕ) (A S T : Finset V) : Prop :=
  (A.card < 4*q → S.card ≤ T.card) ∧
  ∃ (c : ℕ) (F : Finset V) (n : ℕ),
    c*H ≤ (labels (P A)).card ∧ F ⊆ S ∧ Separated row (reps (P A)) k F ∧
    ProbeHistory row (reps (P A)) S k w n ∧ S.card ≤ T.card + c + F.card + n*w

namespace Certificate

theorem empty [Nonempty V] : Certificate row P q k H w A ∅ ∅ := by
  refine ⟨fun _ => le_rfl,0,∅,0,by simp,Subset.rfl,?_,ProbeHistory.empty,by simp⟩
  simp [Separated]

/-- A propagated insertion need only preserve the size difference. -/
theorem grow (h : Certificate row P q k H w A S T) (hr : Refiner row P b)
    (ha : A ⊆ A') (hs : S ⊆ S') (hd : S'.card + T.card ≤ S.card + T'.card) :
    Certificate row P q k H w A' S' T' := by
  obtain ⟨hsmall,c,F,n,hc,hF,hsep,hp,hcost⟩ := h
  have hx := reps_mono (hr.refine ha)
  refine ⟨?_,c,F,n,hc.trans (labels_le_of_refines (hr.refine ha)),hF.trans hs,
    hsep.mono hx,hp.mono hx hs,by omega⟩
  intro hl
  have := hsmall ((card_le_card ha).trans_lt hl)
  omega

/-- All three kinds of expenditure are bounded on the *final*
representative set, even if the earlier stages used smaller sets. -/
theorem cost_bound (h : Certificate row P q k (32*b) w A S T)
    (hr : Refiner row P b) (hb : 1 ≤ b) (hq : 2 ≤ q)
    (hbudget : 8*(2*a*b + 4*(2*a*w+2)*a*b*w) ≤ q)
    (hstat : ∀ X : Finset V, 4*q ≤ X.card → ∃ U : Finset V, U ⊆ X ∧
      StaticClusters row X (trace row U) (univ.image (trace row U)) a k q) :
    4*S.card ≤ A.card + 4*T.card := by
  obtain ⟨hsmall,c,F,n,hc,hF,hsep,hp,hcost⟩ := h
  by_cases ha : A.card < 4*q
  · have := hsmall ha
    omega
  have hu := hr.upper A (card_pos.mp (by omega))
  have hX : (reps (P A)).card ≤ b*A.card := by rw [reps_card]; exact hu
  obtain ⟨U,_,hs⟩ := hstat (reps (P A)) (by rw [reps_card]; exact (not_lt.mp ha).trans (hr.lower A))
  have hcross : 32*c ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [show b*(32*c) = c*(32*b) by ac_rfl]
    exact hc.trans hu
  have hfar := (hsep.bound hs).trans (Nat.mul_le_mul_left _ hX)
  have hevents := (hp.bound hs).trans (Nat.mul_le_mul_left _ hX)
  have haux : 8*(F.card + n*w) ≤ A.card := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < q)
    calc
      _ = 8*(F.card*q + n*w*q) := by ring
      _ ≤ 8*(2*a*(b*A.card) + 4*(2*a*w+2)*a*w*(b*A.card)) :=
        Nat.mul_le_mul_left 8 (Nat.add_le_add hfar hevents)
      _ = 8*(2*a*b + 4*(2*a*w+2)*a*b*w)*A.card := by ring
      _ ≤ A.card*q := by rw [Nat.mul_comm A.card]; exact Nat.mul_le_mul_right _ hbudget
  omega

end Certificate

end KiwiLean.R399
