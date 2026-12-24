import P3aOnsetDecision
import P3aOnsetCandidateCodes
import P3aOnsetShift
import KiwiLean.P3aConstructive

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators

def normalizedOnsetPrefixes (d N c : ℕ) : Finset (OnsetPrefix d N) :=
  Finset.univ.filter (fun f => (f ⟨0,Nat.zero_lt_succ N⟩).val=1 ∧
    (f ⟨N,Nat.lt_succ_self N⟩).val=c)

theorem normalizedOnsetPrefixes_spec {d N c : ℕ} {f : OnsetPrefix d N}
    (h : f ∈ normalizedOnsetPrefixes d N c) :
    (onsetPrefixCode d N f).coeff 0=1 ∧ (onsetPrefixCode d N f).poly.eval 1=c := by
  obtain ⟨h0,h1⟩ := (Finset.mem_filter.mp h).2
  rw [onsetPrefixCode_coeff_zero,onsetPrefixCode_eval_one,h0,h1]
  exact ⟨rfl,rfl⟩

/-- Decide existence of a normalized representing set whose counts
are constant from the specified index. -/
def normalizedOnsetDecide {d : ℕ} (hd : 1<d) (w : Fin d → ℕ) (hw : ∀ i, 0<w i)
    (i₀ : Fin d) (h₀ : w i₀=1) (hother : ∀ i ≠ i₀, 1<w i)
    (N c : ℕ) (hc : 0<c) : Bool :=
  decide (∃ f : ↥(normalizedOnsetPrefixes d N c),
    onsetDecideNumerator w i₀ (onsetPrefixCode d N f.val)
      (onsetSearch_terminates hd w hw i₀ h₀ hother (onsetPrefixCode d N f.val)
        (normalizedOnsetPrefixes_spec f.property).1 c hc (normalizedOnsetPrefixes_spec f.property).2) = true)

theorem normalizedOnsetDecide_correct {d : ℕ} (hd : 1<d) (w : Fin d → ℕ) (hw : ∀ i, 0<w i)
    (i₀ : Fin d) (h₀ : w i₀=1) (hother : ∀ i ≠ i₀, 1<w i)
    (N c : ℕ) (hc : 0<c) :
    normalizedOnsetDecide hd w hw i₀ h₀ hother N c hc = true ↔
      ∃ A : Set ℕ, 0∈A ∧ ∀ n ≥ N, repCount w A n=c := by
  unfold normalizedOnsetDecide
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨hQ0,hQ1⟩ := normalizedOnsetPrefixes_spec f.property
    obtain ⟨A,hA,hAQ⟩ :=
      (onsetDecideNumerator_correct hd w hw i₀ h₀ hother _ hQ0 c hc hQ1 _).mp hf
    exact ⟨A,hA,(actual_numerator_degree_iff w hw A N c _ hQ1 hAQ).mp
      (onsetPrefixCode_degree_le _ _ _)⟩
  · rintro ⟨A,hA,h⟩
    obtain ⟨f,hf0,hfN,hAQ⟩ :=
      actual_onset_mem_candidate_code_of_card d (Fintype.card_fin d) w hw A hA N c h
    have hf : f ∈ normalizedOnsetPrefixes d N c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf0,hfN⟩
    obtain ⟨hQ0,hQ1⟩ := normalizedOnsetPrefixes_spec hf
    exact ⟨⟨f,hf⟩,(onsetDecideNumerator_correct hd w hw i₀ h₀ hother _ hQ0 c hc hQ1 _).mpr ⟨A,hA,hAQ⟩⟩

theorem normalizedOnsetSearch_terminates {d : ℕ} (hd : 1<d) (w : Fin d → ℕ) (hw : ∀ i, 0<w i)
    (i₀ : Fin d) (h₀ : w i₀=1) (hother : ∀ i ≠ i₀, 1<w i)
    (c : ℕ) (hc : 0<c) (h : Achieves w c) :
    ∃ N, normalizedOnsetDecide hd w hw i₀ h₀ hother N c hc = true := by
  obtain ⟨A,hAi,_,N,hcount⟩ := h
  obtain ⟨A',hA',hcount'⟩ := normalized_eventual_counts_translate hAi.nonempty hcount
  exact ⟨N,(normalizedOnsetDecide_correct hd w hw i₀ h₀ hother N c hc).mpr ⟨A',hA',hcount'⟩⟩

/-- This search is executable after erasing the proof of attainability. -/
def leastNormalizedOnset {d : ℕ} (hd : 1<d) (w : Fin d → ℕ) (hw : ∀ i, 0<w i)
    (i₀ : Fin d) (h₀ : w i₀=1) (hother : ∀ i ≠ i₀, 1<w i)
    (c : ℕ) (hc : 0<c) (h : Achieves w c) : ℕ :=
  Nat.find (normalizedOnsetSearch_terminates hd w hw i₀ h₀ hother c hc h)

theorem leastNormalizedOnset_correct {d : ℕ} (hd : 1<d) (w : Fin d → ℕ) (hw : ∀ i, 0<w i)
    (i₀ : Fin d) (h₀ : w i₀=1) (hother : ∀ i ≠ i₀, 1<w i)
    (c : ℕ) (hc : 0<c) (h : Achieves w c) (N : ℕ) :
    (∃ A : Set ℕ, 0∈A ∧ ∀ n ≥ N, repCount w A n=c) ↔
    leastNormalizedOnset hd w hw i₀ h₀ hother c hc h ≤ N := by
  constructor
  · intro hn
    exact Nat.find_min' _ ((normalizedOnsetDecide_correct hd w hw i₀ h₀ hother N c hc).mpr hn)
  · intro hle
    obtain ⟨A,hA,hc'⟩ :=
      (normalizedOnsetDecide_correct hd w hw i₀ h₀ hother _ c hc).mp (Nat.find_spec
        (normalizedOnsetSearch_terminates hd w hw i₀ h₀ hother c hc h))
    exact ⟨A,hA,fun n hn => hc' n (hle.trans hn)⟩

#print axioms leastNormalizedOnset_correct
end KiwiLean.P3a
