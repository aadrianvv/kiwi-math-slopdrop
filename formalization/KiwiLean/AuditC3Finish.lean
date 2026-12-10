module

public import KiwiLean.AuditC3CycleValue
public import KiwiLean.AuditC3Iso

/-! Global sharpness and the equality classification from the local vertex budgets. -/

@[expose] public section
namespace KiwiLean.AuditC3

open SimpleGraph

/-- The local probability bounds give the global sharp constant. Equality in all
local budgets forces the degree-five, three-leaf profile. The exact cycle
calculation then rules out core lengths three and four. -/
theorem expectedDistinct_sharp_of_local {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (eta : ℕ → ℕ → ℝ) (heta : ∀ a b, eta a b = -eta b a)
    (hlocal : ∀ v ∈ coreVertices G,
      groupMass G (chosenProbability G) v ≤ localBudget G sharp eta v ∧
      (groupMass G (chosenProbability G) v = localBudget G sharp eta v →
        G.degree v = 5 ∧ (leafNeighbors G v).card = 3)) :
    expectedDistinct G ≤ sharp*(Fintype.card V:ℝ) ∧
      (expectedDistinct G = sharp*(Fintype.card V:ℝ) ↔
        ∃ n : ℕ, 5 ≤ n ∧ Nonempty (threeLeafCycle n ≃g G)) := by
  have cycle_eq_iff {n : ℕ} (hn : 3 ≤ n) (e : threeLeafCycle n ≃g G) :
      expectedDistinct G = sharp*(Fintype.card V:ℝ) ↔ 5 ≤ n := by
    rw [← expectedDistinct_iso e, ← Fintype.card_congr e.toEquiv]
    exact expectedDistinct_threeLeafCycle_eq_iff hn
  have hback : (∃ n : ℕ, 5 ≤ n ∧ Nonempty (threeLeafCycle n ≃g G)) →
      expectedDistinct G = sharp*(Fintype.card V:ℝ) := by
    rintro ⟨n, hn, ⟨e⟩⟩
    exact (cycle_eq_iff (by omega) e).mpr hn
  by_cases ht : Fintype.card V = 2
  · have hstrict := expectedDistinct_two G hG ht
    exact ⟨hstrict.le, ⟨fun he => (hstrict.ne he).elim, hback⟩⟩
  have hthree : 3 ≤ Fintype.card V := by omega
  have hleaf (v : V) (hv : G.degree v = 1) : chosenProbability G v = 1/2 :=
    chosenProbability_leaf G hv
  have hbound (v : V) (hv : v ∈ coreVertices G) :
      groupMass G (chosenProbability G) v ≤ localBudget G sharp eta v :=
    (hlocal v hv).1
  refine ⟨?_, ⟨?_, hback⟩⟩
  · rw [expectedDistinct_eq]
    exact sum_probability_le_of_local G hG hthree (chosenProbability G) sharp eta heta hleaf hbound
  · intro he
    rw [expectedDistinct_eq] at he
    have hall := (sum_probability_eq_iff_local_eq G hG hthree (chosenProbability G)
      sharp eta heta hleaf hbound).mp he
    have hp (v : V) (hv : v ∈ coreVertices G) :
        G.degree v = 5 ∧ (leafNeighbors G v).card = 3 := (hlocal v hv).2 (hall v hv)
    obtain ⟨hk, ⟨e⟩⟩ := three_leaf_cycle_of_profile G hG hthree hp
    exact ⟨(coreVertices G).card, (cycle_eq_iff hk e).mp (by rwa [expectedDistinct_eq]), ⟨e⟩⟩

/-- The global result in the original normalization by graph order. -/
theorem expectedDistinct_ratio_sharp_of_local {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (eta : ℕ → ℕ → ℝ) (heta : ∀ a b, eta a b = -eta b a)
    (hlocal : ∀ v ∈ coreVertices G,
      groupMass G (chosenProbability G) v ≤ localBudget G sharp eta v ∧
      (groupMass G (chosenProbability G) v = localBudget G sharp eta v →
        G.degree v = 5 ∧ (leafNeighbors G v).card = 3)) :
    expectedDistinct G / (Fintype.card V:ℝ) ≤ sharp ∧
      (expectedDistinct G / (Fintype.card V:ℝ) = sharp ↔
        ∃ n : ℕ, 5 ≤ n ∧ Nonempty (threeLeafCycle n ≃g G)) := by
  have hpos : (0:ℝ) < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hb, he⟩ := expectedDistinct_sharp_of_local G hG hn eta heta hlocal
  exact ⟨(div_le_iff₀ hpos).mpr hb, (div_eq_iff hpos.ne').trans he⟩

/-- An actual twenty-vertex connected graph attains the constant. -/
theorem sharp_attained :
    (threeLeafCycle 5).Connected ∧ expectedDistinct (threeLeafCycle 5) / 20 = sharp := by
  refine ⟨cycle_connected 2, (div_eq_iff (by norm_num : (20:ℝ) ≠ 0)).mpr ?_⟩
  have h := (expectedDistinct_threeLeafCycle_eq_iff (n := 5) (by decide)).mpr (by decide)
  have hcard : Fintype.card (Fin 5 ⊕ (Fin 5 × Fin 3)) = 20 := by
    norm_num [Fintype.card_sum, Fintype.card_prod]
  simpa only [hcard, Nat.cast_ofNat] using h

#print axioms expectedDistinct_sharp_of_local
#print axioms expectedDistinct_ratio_sharp_of_local
#print axioms sharp_attained

end KiwiLean.AuditC3
