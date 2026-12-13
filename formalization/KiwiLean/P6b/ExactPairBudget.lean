import KiwiLean.P6b.ExactNonstarLabels

/-! Disjoint omitted pairs are exactly the loss in the two-edge
ordered star budget. -/
namespace KiwiLean.P6b.Exact

open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]

def incidentPairs (D : Finset (α × α)) :
    Finset ((α × α) × (α × α)) :=
  D.offDiag.filter (fun z ↦ ¬ EdgeDisjoint z.1 z.2)

theorem orderedPairs_offDiag (D : Finset (α × α)) :
    orderedPairs D = D.offDiag.filter (fun z ↦ EdgeDisjoint z.1 z.2) := by
  ext z
  simp only [orderedPairs,mem_filter,mem_product,mem_offDiag]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,hd⟩
    exact ⟨⟨h₁,h₂,fun h ↦ hd.1 (congrArg Prod.fst h)⟩,hd⟩
  · rintro ⟨⟨h₁,h₂,_⟩,hd⟩
    exact ⟨⟨h₁,h₂⟩,hd⟩

theorem ordered_incident_budget (D : Finset (α × α)) :
    (orderedPairs D).card + (incidentPairs D).card = D.card.descFactorial 2 := by
  rw [orderedPairs_offDiag,incidentPairs,card_filter_add_card_filter_not,offDiag_card,
    Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero]
  rw [mul_one, Nat.sub_one_mul]

theorem star_assignment_mass {S T q : ℕ} (hS : 0 < S) (hq : q ≤ T) :
    (((S-1).factorial:ℝ)/S.factorial) * (((T-q).factorial:ℝ)/T.factorial) =
      1/((S:ℝ)*T.descFactorial q) := by
  have H := Nat.factorial_mul_descFactorial (Nat.succ_le_of_lt hS)
  rw [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one] at H
  have J := Nat.factorial_mul_descFactorial hq
  have H' : ((S-1).factorial:ℝ)*S = S.factorial := by exact_mod_cast H
  have J' : ((T-q).factorial:ℝ)*T.descFactorial q = T.factorial := by exact_mod_cast J
  have hP : (0:ℝ) < T.descFactorial q := Nat.cast_pos.mpr (Nat.descFactorial_pos.2 (by omega))
  apply (eq_div_iff (mul_pos (Nat.cast_pos.mpr hS) hP).ne').2
  calc
    _ = ((((S-1).factorial:ℝ)*S)/S.factorial) *
          ((((T-q).factorial:ℝ)*T.descFactorial q)/T.factorial) := by ring
    _ = _ := by rw [H',J',div_self (by positivity : ((S.factorial:ℕ):ℝ) ≠ 0),
      div_self (by positivity : ((T.factorial:ℕ):ℝ) ≠ 0),one_mul]

#print axioms ordered_incident_budget
#print axioms star_assignment_mass

end
end KiwiLean.P6b.Exact
