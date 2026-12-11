module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedPairLocalize

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {V A B K : Type*} [Fintype A] [Fintype B] [CommRing K]

theorem regroup_pair_points (S : A → B → Finset V) (P : Finset V)
    (Q : A → V → Prop) (R : B → V → Prop) (f : A → V → K) (g : B → V → K)
    (H : ∀ a b x, x∈S a b ↔ x∈P ∧ Q a x ∧ R b x) :
    (∑ a, ∑ b, ∑ x∈S a b, f a x * g b x) =
      ∑ x∈P, (∑ a, if Q a x then f a x else 0) * (∑ b, if R b x then g b x else 0) := by
  have E (a : A) (b : B) : S a b = P.filter (fun x => Q a x ∧ R b x) := by
    ext x
    simp only [Finset.mem_filter,H]
  simp only [E,Finset.sum_filter]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases q : Q a x <;> by_cases r : R b x <;> simp [q,r]

#print axioms regroup_pair_points
end KiwiLean.Speyer.Structure.Cells
