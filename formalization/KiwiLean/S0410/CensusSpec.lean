module

public import KiwiLean.S0410.CensusChunks

@[expose] public section

namespace KiwiLean.S0410

theorem exists_chunk_of_ordered {a b : ℕ} (ha : a < 52) (hab : a < b) (hb : b < 53) :
    ∃ r ∈ censusChunks, r.a = a ∧ r.lo ≤ b ∧ b < r.hi := by
  have hcover : censusPairsCovered = true := censusPairsCovered_eq
  rw [censusPairsCovered] at hcover
  have h₁ := (List.all_eq_true.mp hcover) a (List.mem_range.mpr ha)
  have h₂ := (List.all_eq_true.mp h₁) (b - (a + 1)) (by
    rw [List.mem_range]
    omega)
  have heq : a + 1 + (b - (a + 1)) = b := by omega
  rw [heq] at h₂
  obtain ⟨r, hr, hpair⟩ := List.any_eq_true.mp h₂
  simp only [chunkCoversPair, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpair
  exact ⟨r, hr, hpair.1.1, hpair.1.2, hpair.2⟩

theorem midpointBad_eq_false_of_chunkCensus {a b c d : ℕ}
    (hchunk : chunkCensus = true) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < 55) : midpointBad a b c d = false := by
  obtain ⟨⟨ra, lo, hi⟩, hr, hra, hlo, hhi⟩ :=
    exists_chunk_of_ordered (a := a) (b := b) (by omega) hab (by omega)
  change ra = a at hra
  change lo ≤ b at hlo
  change b < hi at hhi
  rw [chunkCensus] at hchunk
  have hrange := (List.all_eq_true.mp hchunk) ⟨ra, lo, hi⟩ hr
  change censusCRange ra lo hi = true at hrange
  subst ra
  have hc : censusC a b = true :=
    (censusCRange_eq_true_iff a lo hi).mp hrange b hlo hhi
  have hd' : censusD a b c = true :=
    (censusC_eq_true_iff a b).mp hc c hbc (by omega)
  exact (censusD_eq_true_iff a b c).mp hd' d hcd hd

end KiwiLean.S0410
