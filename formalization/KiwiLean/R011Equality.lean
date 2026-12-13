import KiwiLean.R011Induction
import KiwiLean.R011Box
import KiwiLean.R011Normal
import KiwiLean.R011Wide

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α] {s I : Finset α} {A B : Finset (Finset α)}
    {t : ℕ}

private theorem of_core (h : Core s A B t) : Form s A B t := by
  refine ⟨s,∅,∅,A,B,by simp,by simp,by simp,h,?_,?_⟩ <;>
    ext x <;> simp [Extend]

private theorem full_chart {w b} (ch : Chart s A I w b) (ha : OnGround s A) (hb : OnGround s B)
    (h : Cross A B t) (ht : 0 < t) (hn : 2*t ≤ s.card+1)
    (eq : (A.card : ℚ)*B.card = opt s.card t) (aa : Active s A) (ab : Active s B)
    (full : A.card = 2^(rk s A)) : Form s A B t ∨ Form s B A t := by
  rw [ch.rank] at full
  obtain ⟨K,P,N,box⟩ := box_of_chart ch ha hb h aa ab full
  have upper {u : Finset α} {C D : Finset (Finset α)} {r : ℕ}
      (hc : OnGround u C) (hd : OnGround u D) (cr : Cross C D r) :=
    (acz_bound hc hd cr).1
  by_cases wide : ∃ i ∈ I, 2 ≤ (P i).card ∨ 2 ≤ (N i).card
  · obtain ⟨i,hi,wi⟩ := wide
    exact .inr (of_core (wide_box box ha hb h aa ab ht hn eq upper i hi wi
      (box.wide_one ha hb h hn eq upper hi wi)))
  left
  apply of_core
  apply normal_box box hb h ht hn eq
  intro i hi
  have := card_pos.mpr (box.sides i hi).1
  have := card_pos.mpr (box.sides i hi).2.1
  have notWide : ¬ (2 ≤ (P i).card ∨ 2 ≤ (N i).card) := fun h => wide ⟨i,hi,h⟩
  omega

private theorem extremal_form (ha : OnGround s A) (hb : OnGround s B)
    (h : Cross A B t) (ht : 0 < t) (hn : 2*t ≤ s.card+1)
    (eq : (A.card : ℚ)*B.card = opt s.card t) : Form s A B t ∨ Form s B A t := by
  induction s using (measure (fun u : Finset α => u.card)).wf.induction generalizing A B with
  | h s ih =>
    have step {u : Finset α} {C D : Finset (Finset α)} (size : u.card+1 = s.card)
        (hc : OnGround u C) (hd : OnGround u D) (cr : Cross C D t) :
        (C.card : ℚ)*D.card ≤ opt u.card t ∧
        ((C.card : ℚ)*D.card = opt u.card t → 2*t ≤ u.card+1 → Form u C D t ∨ Form u D C t) :=
      ⟨(acz_bound hc hd cr).1,fun e n => ih u (show u.card < s.card by omega) hc hd cr n e⟩
    by_cases aa : Active s A
    · by_cases ab : Active s B
      · have sat := ((acz_bound ha hb h).2 eq ht).2 hn
        have pos : 0 < A.card*B.card := by
          have hp := opt_pos (show t ≤ s.card by omega)
          rw [← eq] at hp
          exact_mod_cast hp
        obtain ⟨I,J,w,d,v,e,L,R,_⟩ := exists_disjoint_charts s A B t ht
          (card_pos.mp (pos_of_mul_pos_left pos (Nat.zero_le _)))
          (card_pos.mp (pos_of_mul_pos_right pos (Nat.zero_le _))) ha hb h
        rcases sat.2 with full|full
        · exact full_chart L ha hb h ht hn eq aa ab full
        · exact (full_chart R hb ha h.symm ht hn (by rwa [mul_comm]) ab aa full).symm
      unfold Active at ab
      push Not at ab
      obtain ⟨x,hx,miss⟩ := ab
      exact (add_free hx hb ha h.symm ht hn (by rwa [mul_comm]) miss step).symm
    unfold Active at aa
    push Not at aa
    obtain ⟨x,hx,miss⟩ := aa
    exact add_free hx ha hb h ht hn eq miss step

/-- All extremizers on the large ground sets, including the boundary 2t-1. -/
theorem acz_equality (ha : OnGround s A) (hb : OnGround s B)
    (h : Cross A B t) (ht : 0 < t) (hn : 2*t ≤ s.card+1) :
    (A.card : ℚ)*B.card = opt s.card t ↔ Form s A B t ∨ Form s B A t := by
  refine ⟨extremal_form ha hb h ht hn,?_⟩
  rintro (e|e)
  · exact (form_opt e ht).2.2.2
  rw [mul_comm]
  exact (form_opt e ht).2.2.2

theorem acz_small_equality (ha : OnGround s A) (hb : OnGround s B)
    (h : Cross A B t) (ht : t ≤ s.card) (hn : s.card+1 ≤ 2*t) :
    (A.card : ℚ)*B.card = opt s.card t ↔
      (A = {s} ∧ B = s.powersetCard t) ∨ (B = {s} ∧ A = s.powersetCard t) := by
  refine ⟨fun eq => ((acz_bound ha hb h).2 eq (by omega)).1 hn ht,?_⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [card_powersetCard,opt_low hn]

#print axioms acz_bound
#print axioms acz_equality
#print axioms acz_small_equality
#print axioms zero_equality
end KiwiLean.R011
