import KiwiLean.R552.UniformThreshold
import KiwiLean.R552.InitialSmall

/-!
# The absolute order threshold reduced only to growing-defect transfer

All regular degrees occur inside the scope of one numerical threshold.
The lower-size equality qualifications are stated on their exact range.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552

theorem upper_matching_of_growing_transfer (hT : GrowingTransfer) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {q d k : ℕ}, 0 < d → Fintype.card V = 2*q*d → N ≤ Fintype.card V →
      G.IsRegularOfDegree d → k ≤ q*d →
      matchingCount G k ≤ matchingCount (blockGraph q d) k ∧
        (k ≤ 2 → matchingCount G k = matchingCount (blockGraph q d) k) ∧
        (k = 3 → (matchingCount G k = matchingCount (blockGraph q d) k ↔
          ¬ KiwiLean.R549.TriangleWitness G)) ∧
        (4 ≤ k → (matchingCount G k = matchingCount (blockGraph q d) k ↔
          IsBlockUnion G q d)) := by
  obtain ⟨N,hN⟩ := upper_matching_of_inputs initial_range hT
  refine ⟨N,?_⟩
  intro V _ G _ q d k hd hn hsize hr hk
  obtain ⟨hu,he⟩ := hN G hd hn hsize hr hk
  obtain ⟨h₂,h₃⟩ := upper_matching_small G hd hn hr
  exact ⟨hu,h₂ k,fun h => by subst k; exact h₃ hk,he⟩

#print axioms upper_matching_of_growing_transfer
end KiwiLean.R552
