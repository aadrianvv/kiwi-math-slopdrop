import KiwiLean.S0333.General

@[expose] public section

namespace KiwiLean.S0333

open scoped BigOperators Real

noncomputable section

open FinPath

noncomputable def expectedAbsorption (T K : ℕ) [NeZero K] (p : ℝ) (s : State T K) : ℝ :=
  expectedHitAge (stepMass p) (fun s => s = none) s T

noncomputable def maxExpectedAbsorption (T K : ℕ) [NeZero K] (p : ℝ) : ℝ :=
  Finset.univ.sup' ⟨none, Finset.mem_univ none⟩ (expectedAbsorption T K p)

lemma expectedAbsorption_le_max (T K : ℕ) [NeZero K] (p : ℝ) (s : State T K) :
    expectedAbsorption T K p s ≤ maxExpectedAbsorption T K p := by
  exact Finset.le_sup' (expectedAbsorption T K p) (Finset.mem_univ s)

lemma hits_expectedAbsorption {T K : ℕ} [NeZero K] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : State T K)
    (xs : FinPath (State T K) s T) (hmass : 0 < mass (stepMass p) xs) :
    Hits (fun s => s = none) xs := by
  apply hits_of_mass_pos_of_stateLabel_le hp0 hp1 xs hmass
  cases s with
  | none => simp [stateLabel]
  | some x =>
      simp only [stateLabel]
      have := x.1.isLt
      omega

theorem s0333_one_third_max_family (K : ℕ) [NeZero K] (hK : 3 ≤ K) :
    cutKappa (halfT K) K (1 / 3) ≤ 6 ∧
      (1 / 16 : ℝ) * Real.sqrt (Fintype.card (State (halfT K) K) : ℝ) ≤
        maxExpectedAbsorption (halfT K) K (1 / 3) := by
  refine ⟨(s0333_one_third_counterexample_family K hK).1, ?_⟩
  exact (s0333_one_third_counterexample_family K hK).2.trans
    (expectedAbsorption_le_max (halfT K) K (1 / 3) _)

theorem s0333_general_max_family (k K : ℕ) [NeZero K]
    (hk : 1 ≤ k) (hK : 3 ≤ K) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : ((k : ℝ) + 1) * η ≤ k) :
    cutKappa (generalT k K) K (generalP k) ≤ 2 * (generalR k + 1) ∧
      generalC k η * (Fintype.card (State (generalT k K) K) : ℝ) ^ η ≤
        maxExpectedAbsorption (generalT k K) K (generalP k) := by
  refine ⟨(s0333_general_counterexample_family k K hk hK η hη0 hη).1, ?_⟩
  exact (s0333_general_counterexample_family k K hk hK η hη0 hη).2.trans
    (expectedAbsorption_le_max (generalT k K) K (generalP k) _)

theorem s0333_ranked_closure :
    (∀ (K : ℕ) [NeZero K], 3 ≤ K →
      cutKappa (halfT K) K (1 / 3) ≤ 6 ∧
        (1 / 16 : ℝ) * Real.sqrt (Fintype.card (State (halfT K) K) : ℝ) ≤
          maxExpectedAbsorption (halfT K) K (1 / 3)) ∧
    (∀ {η : ℝ}, 0 ≤ η → η < 1 → ∀ (K : ℕ) [NeZero K], 3 ≤ K →
      ∃ k : ℕ, 1 ≤ k ∧ ((k : ℝ) + 1) * η ≤ k ∧
        cutKappa (generalT k K) K (generalP k) ≤ 2 * (generalR k + 1) ∧
        generalC k η * (Fintype.card (State (generalT k K) K) : ℝ) ^ η ≤
          maxExpectedAbsorption (generalT k K) K (generalP k)) := by
  constructor
  · intro K _ hK
    exact s0333_one_third_max_family K hK
  · intro η hη0 hη1 K _ hK
    obtain ⟨k, hk, hη⟩ := exists_general_exponent hη0 hη1
    exact ⟨k, hk, hη, s0333_general_max_family k K hk hK η hη0 hη⟩

def layerZero (T K : ℕ) [NeZero T] [NeZero K] : State T K :=
  some ⟨⟨0, NeZero.pos T⟩, Word.empty K⟩

lemma expectedAbsorption_layerZero (T K : ℕ) [NeZero T] [NeZero K] (p : ℝ) :
    expectedAbsorption T K p (layerZero T K) = 1 := by
  cases T with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      rw [expectedAbsorption, expectedHitAge_succ (stepMass_total p)]
      simp [layerZero, stepMass,
        expectedHitAge_eq_zero_of_self (stepMass_total p)]

lemma one_le_maxExpectedAbsorption (T K : ℕ) [NeZero T] [NeZero K] (p : ℝ) :
    1 ≤ maxExpectedAbsorption T K p := by
  rw [← expectedAbsorption_layerZero T K p]
  exact expectedAbsorption_le_max T K p (layerZero T K)

theorem s0333_ranked_closure_all_eta :
    (∀ (K : ℕ) [NeZero K], 3 ≤ K →
      cutKappa (halfT K) K (1 / 3) ≤ 6 ∧
        (1 / 16 : ℝ) * Real.sqrt (Fintype.card (State (halfT K) K) : ℝ) ≤
          maxExpectedAbsorption (halfT K) K (1 / 3)) ∧
    (∀ {η : ℝ}, η < 1 → ∀ (K : ℕ) [NeZero K], 3 ≤ K →
      ∃ (k : ℕ) (c : ℝ), 1 ≤ k ∧ 0 < c ∧
        cutKappa (generalT k K) K (generalP k) ≤ 2 * (generalR k + 1) ∧
        c * (Fintype.card (State (generalT k K) K) : ℝ) ^ η ≤
          maxExpectedAbsorption (generalT k K) K (generalP k)) := by
  constructor
  · intro K _ hK
    exact s0333_one_third_max_family K hK
  · intro η hη1 K _ hK
    by_cases hη0 : 0 ≤ η
    · obtain ⟨k, hk, hη⟩ := exists_general_exponent hη0 hη1
      refine ⟨k, generalC k η, hk, by dsimp [generalC]; positivity, ?_⟩
      exact s0333_general_max_family k K hk hK η hη0 hη
    · have hηneg : η ≤ 0 := le_of_not_ge hη0
      let k : ℕ := 1
      have hk : 1 ≤ k := by omega
      have hcut : cutKappa (generalT k K) K (generalP k) ≤ 2 * (generalR k + 1) := by
        have h := cutKappa_le_two_div (generalT k K) K
          (generalP_pos hk) (generalP_le_one hk)
        convert h using 1
        dsimp [generalP]
        field_simp [show generalR k + 1 ≠ 0 by positivity]
      refine ⟨k, 1, hk, by norm_num, hcut, ?_⟩
      have hN : 1 ≤ (Fintype.card (State (generalT k K) K) : ℝ) := by
        exact_mod_cast (Fintype.card_pos_iff.mpr ⟨none⟩)
      have hpow : (Fintype.card (State (generalT k K) K) : ℝ) ^ η ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN hηneg
      have hmax : 1 ≤ maxExpectedAbsorption (generalT k K) K (generalP k) :=
        one_le_maxExpectedAbsorption _ _ _
      simpa using hpow.trans hmax

end

end KiwiLean.S0333
