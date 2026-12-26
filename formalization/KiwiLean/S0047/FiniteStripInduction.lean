import KiwiLean.S0047.FiniteStripPrefix

/-! Any remaining degrees in the finite atlas reduce to the explicit
strip gaps and targets of height at least three. In particular there
are no further choices of donor or sign in this induction. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl

def Solved (i : Fin 55) : Prop :=
  ∀ a : Tableau (i.val+10) (finiteSource i), OptimalSplitSource a

theorem donor_min : ∀ s : Fin 49, 1 ≤ s.val → 5 ≤ (stripDonor s).val := by decide +kernel

theorem strip_induction_subset {k : ℕ} (P : Fin 55 → Prop)
    (closed : ∀ s, P (stripIndex s) → P (stripDonor s)) (kl : 6 ≤ k)
    (base : ∀ i : Fin 55, 5 ≤ i.val → i.val ≤ k → P i → Solved i)
    (next : ∀ s : Fin 49, k < (stripIndex s).val → P (stripIndex s) → Narrow (stripIndex s) (stripGap s)) :
    ∀ i : Fin 55, 5 ≤ i.val → P i → Solved i := by
  suffices H : ∀ n : ℕ, ∀ i : Fin 55, i.val = n → 5 ≤ i.val → P i → Solved i from
    fun i => H i.val i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i eq lo active
    by_cases small : i.val ≤ k
    · exact base i lo small active
    let s : Fin 49 := ⟨i.val-6,by omega⟩
    have I : stripIndex s = i := Fin.ext (Nat.sub_add_cancel (by omega : 6 ≤ i.val))
    have low := donor_min s (by dsimp only [s];omega)
    have early := (strip_data_ok s).1
    have useP : P (stripIndex s) := I.symm ▸ active
    have prior := ih (stripDonor s).val (by omega) _ rfl low (closed s useP)
    rw [←I]
    exact strip_step s (prior _) (next s (by omega) useP)

theorem strip_induction {k : ℕ} (kl : 6 ≤ k)
    (base : ∀ i : Fin 55, 5 ≤ i.val → i.val ≤ k → Solved i)
    (next : ∀ s : Fin 49, k < (stripIndex s).val → Narrow (stripIndex s) (stripGap s)) :
    ∀ i : Fin 55, 5 ≤ i.val → Solved i := by
  exact fun i hi => strip_induction_subset (fun _ => True) (by simp) kl
    (fun j lo up _ => base j lo up) (fun s h _ => next s h) i hi trivial

#print axioms strip_induction
end
end KiwiLean.S0047.FiniteCore
