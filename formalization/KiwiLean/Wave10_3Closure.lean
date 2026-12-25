import KiwiLean.Wave10_3Finish

namespace KiwiLean.Wave10_3Finish

noncomputable def workshopWeight (x : ZMod 3) : ℝ :=
  if x = 0 ∨ x = 1 then 1/2 else 0

theorem workshopWeight_nonneg (x : ZMod 3) : 0 ≤ workshopWeight x := by
  unfold workshopWeight
  split <;> norm_num

theorem workshopWeight_le (x : ZMod 3) : workshopWeight x ≤ 1/2 := by
  unfold workshopWeight
  split <;> norm_num

theorem workshopWeight_sum : ∑ x, workshopWeight x = 1 := by
  change (∑ x : Fin 3, (if x = 0 ∨ x = 1 then (1/2:ℝ) else 0)) = 1
  norm_num [Fin.sum_univ_three]

theorem wave10_3_ranked_closure :
    (∀ (p : ℕ) [Fact p.Prime] [NeZero p], 2 < p →
      ∀ η : ℝ, 0 < η → η < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ B, ∀ n ≥ B, ∀ w : Fin n → Fin n → ZMod p → ℝ,
        (∀ j i x, 0 ≤ w j i x) → (∀ j i, ∑ x, w j i x = 1) →
        (∀ j i x, w j i x ≤ η) →
        ∀ z, |permanentMass p n w z - (p:ℝ)⁻¹| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ B, ∀ n ≥ B, ∀ z : ZMod 3,
      |permanentMass 3 n (fun _ _ => workshopWeight) z - (3:ℝ)⁻¹| < ε) := by
  constructor
  · intro p _ _ hp η η0 η1 ε hε
    exact permanent_mass_uniform p hp η η0 η1 ε hε
  · intro ε hε
    obtain ⟨B,hB⟩ := permanent_mass_uniform 3 (by norm_num) (1/2)
      (by norm_num) (by norm_num) ε hε
    refine ⟨B, ?_⟩
    intro n hn z
    exact hB n hn (fun _ _ => workshopWeight)
      (fun _ _ x => workshopWeight_nonneg x)
      (fun _ _ => workshopWeight_sum)
      (fun _ _ x => workshopWeight_le x) z

#print axioms permanent_mass_uniform
#print axioms workshopWeight_sum
#print axioms wave10_3_ranked_closure

end KiwiLean.Wave10_3Finish
