import KiwiLean.S0047.NarrowGatedColumns
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped Classical BigOperators

private theorem incidence {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (T:Finset I) (P:J→Finset I):
    (∑i∈T,(univ.filter (fun j=>i∈P j)).card)=∑j:J,(T∩P j).card:=by
  simp_rw [card_filter];rw [sum_comm]
  apply sum_congr rfl;intro j _
  rw [←card_filter];congr 1

/-- Characterization, not merely a sufficient flow hypothesis, of all
two-level staircase column load schedules. -/
theorem fill_gates_iff {A B J:Type*} [Fintype A] [Fintype B] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq J]
    (a:A→ℕ) (b:B→ℕ) (z g:J→ℕ) (balance:(∑i,a i)+(∑i,b i)=∑j,z j):
    (∃U:J→Finset A,∃V:J→Finset B,
      (∀i:A,(univ.filter (fun j=>i∈U j)).card=a i) ∧ (∀i:B,(univ.filter (fun j=>i∈V j)).card=b i) ∧
        (∀j,(U j).card≤g j) ∧ (∀j,(U j).card+(V j).card=z j)) ↔
    (∀P:Finset A,∀Q:Finset B,(∑i∈P,a i)+(∑i∈Q,b i)≤∑j:J,min (z j) (min (g j) P.card+Q.card)):=by
  refine ⟨?_, fill_gates a b z g balance⟩
  rintro ⟨U,V,rows,cols,bound,tot⟩ P Q
  have E:(∑i∈P,a i)=∑j:J,(P∩U j).card:=by simp_rw [←rows];exact incidence P U
  have F:(∑i∈Q,b i)=∑j:J,(Q∩V j).card:=by simp_rw [←cols];exact incidence Q V
  rw [E,F,←sum_add_distrib];apply sum_le_sum;intro j _
  have la: (P∩U j).card≤(U j).card:=card_le_card inter_subset_right
  have lb: (Q∩V j).card≤(V j).card:=card_le_card inter_subset_right
  exact le_min ((Nat.add_le_add la lb).trans_eq (tot j)) (Nat.add_le_add
    (le_min (la.trans (bound j)) (card_le_card inter_subset_left)) (card_le_card inter_subset_left))
#print axioms fill_gates_iff
end
end KiwiLean.S0047.NarrowGate
