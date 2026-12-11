import KiwiLean.Wave5_6Continuation.ActualContinuation

namespace KiwiLean.Wave5_6.Continuation
open Filter FormalMultilinearSeries
open KiwiLean.Wave5_6.General KiwiLean.Wave5_6.Criterion
open scoped ENNReal NNReal Topology

theorem actual_avoidance_continuation {l : ℕ} (hl : 2 ≤ l)
    (sPat : Perm l) [NeZero l] :
    ∃ G : ℂ → ℂ, (∀ z, MeromorphicAt G z) ∧
      G =ᶠ[𝓝 0] (complexSeries (avoidanceEGF («σ»:=sPat))).sum := by
  cases l with
  | zero => omega
  | succ m => exact actual_avoidance_meromorphic (by omega) sPat

def VerifiedPolePattern (l d : ℕ) : Prop :=
  ∃ sPat : Perm l, ∃ _ : NeZero l, ∃ G : ℂ → ℂ,
    (∀ z, MeromorphicAt G z) ∧
    G =ᶠ[𝓝 0] (complexSeries (avoidanceEGF («σ»:=sPat))).sum ∧
    ∃ R : ℝ≥0, 0 < R ∧ (complexSeries ((avoidanceEGF («σ»:=sPat))⁻¹)).radius = R ∧
      meromorphicOrderAt (fun z => (G z)⁻¹) (canonicalPhase d*((R:ℝ):ℂ)) < 0

theorem verifiedPolePattern_of_hasPolePattern {l d : ℕ} (hl : 2 ≤ l)
    (h : HasPolePattern l d) : VerifiedPolePattern l d := by
  obtain ⟨sPat,hn,hP⟩ := h
  let : NeZero l := hn
  obtain ⟨G,hG,hg⟩ := actual_avoidance_continuation hl sPat
  exact ⟨sPat,hn,G,hG,hg,hP G hG hg⟩

theorem every_even_length_verified_pole_pattern (l : ℕ) (hl : 6 ≤ l) (he : Even l) :
    VerifiedPolePattern l 1 :=
  verifiedPolePattern_of_hasPolePattern (by omega) (every_even_length_has_negative_pole_pattern l hl he)

theorem sparse_lengths_verified_pole_patterns (l : ℕ) (hl : 2 ≤ l)
    (hex : ∀ s, l≠1+2^s ∧ l≠1+3*2^s) :
    ∃ s, VerifiedPolePattern l (2^s) := by
  obtain ⟨s,h⟩ := sparse_lengths_have_pole_patterns l hl hex
  exact ⟨s,verifiedPolePattern_of_hasPolePattern hl h⟩

theorem pattern_254163_verified_negative_pole :
    ∃ sPat : Perm 6, (∀ i, (sPat i).val+1 = pattern i.val) ∧
    ∃ G : ℂ → ℂ, (∀ z, MeromorphicAt G z) ∧
      G =ᶠ[𝓝 0] (complexSeries (avoidanceEGF («σ»:=sPat))).sum ∧
    ∃ R : ℝ≥0, 0 < R ∧ R ≤ 8 ∧
      (complexSeries ((avoidanceEGF («σ»:=sPat))⁻¹)).radius = R ∧
      meromorphicOrderAt (fun z => (G z)⁻¹) (-((R:ℝ):ℂ)) < 0 := by
  obtain ⟨sPat,hs,hP⟩ := pattern_254163_negative_pole
  obtain ⟨G,hG,hg⟩ := actual_avoidance_continuation (by decide : 2 ≤ 6) sPat
  exact ⟨sPat,hs,G,hG,hg,hP G hG hg⟩

#print axioms actual_avoidance_continuation
#print axioms pattern_254163_verified_negative_pole
#print axioms every_even_length_verified_pole_pattern
#print axioms sparse_lengths_verified_pole_patterns
end KiwiLean.Wave5_6.Continuation
