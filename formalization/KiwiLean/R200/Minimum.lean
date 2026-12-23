import KiwiLean.R200.Prime

namespace KiwiLean.R200

open KiwiLean.R209

noncomputable def wordLCS {n : ℕ} (σ τ : Order n) : ℕ :=
  commonOrderLength σ.symm τ.symm

theorem pairExpectation_map_inv_common {n : ℕ} (μ : FinLaw (Order n)) :
    pairExpectation (mapLaw μ (fun σ => σ.symm)) (fun a b => (commonOrderLength a b : ℝ)) =
      pairExpectation μ (fun a b => (wordLCS a b : ℝ)) := by
  rw [pairExpectation_mapLaw]
  rfl

theorem pairExpectation_map_inv_word {n : ℕ} (μ : FinLaw (Order n)) :
    pairExpectation (mapLaw μ (fun σ => σ.symm)) (fun a b => (wordLCS a b : ℝ)) =
      pairExpectation μ (fun a b => (commonOrderLength a b : ℝ)) := by
  rw [pairExpectation_mapLaw]
  rfl

noncomputable def minimumExpectedLCS (n : ℕ) : ℝ :=
  sInf (Set.range fun μ : FinLaw (Order n) =>
    pairExpectation μ (fun a b => (wordLCS a b : ℝ)))

theorem pairExpectation_wordLCS_nonneg {n : ℕ} (μ : FinLaw (Order n)) :
    0 ≤ pairExpectation μ (fun a b => (wordLCS a b : ℝ)) :=
  pairExpectation_nonneg μ fun _ _ => by positivity

theorem bddBelow_wordExpectations (n : ℕ) :
    BddBelow (Set.range fun μ : FinLaw (Order n) =>
      pairExpectation μ (fun a b => (wordLCS a b : ℝ))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨μ, rfl⟩
  exact pairExpectation_wordLCS_nonneg μ

theorem minimumExpectedLCS_lower {n : ℕ} (_hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 3 : ℝ) ≤ minimumExpectedLCS n := by
  let _ : Nonempty (FinLaw (Order n)) := ⟨uniformLaw (Order n)⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨μ, rfl⟩
  have h := cubeRoot_card_le_pairExpectation (mapLaw μ (fun σ => σ.symm))
  rw [pairExpectation_map_inv_common] at h
  exact h

theorem minimumExpectedLCS_upper {n : ℕ} (hn : 1 ≤ n) :
    minimumExpectedLCS n ≤ 272 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  obtain ⟨μ, _, hupper⟩ := exists_law_bounds hn
  let μw : FinLaw (Order n) := mapLaw μ (fun σ => σ.symm)
  have hmem : pairExpectation μw (fun a b => (wordLCS a b : ℝ)) ∈
      Set.range (fun ν : FinLaw (Order n) => pairExpectation ν (fun a b => (wordLCS a b : ℝ))) :=
    ⟨μw, rfl⟩
  have h := csInf_le (bddBelow_wordExpectations n) hmem
  dsimp only [μw] at h
  rw [pairExpectation_map_inv_word] at h
  exact h.trans hupper

theorem minimumExpectedLCS_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 3 : ℝ) ≤ minimumExpectedLCS n ∧
      minimumExpectedLCS n ≤ 272 * (n : ℝ) ^ (1 / 3 : ℝ) :=
  ⟨minimumExpectedLCS_lower hn, minimumExpectedLCS_upper hn⟩

end KiwiLean.R200
