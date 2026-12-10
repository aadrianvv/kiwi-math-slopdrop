import KiwiLean.Wave5_6PoleSupport.AvoidanceContinuationPole
import KiwiLean.Wave5_6FullFamily

open scoped ENNReal NNReal Topology
open Filter FormalMultilinearSeries
open KiwiLean.Wave5_6.General KiwiLean.Wave5_6.Criterion
open KiwiLean.Wave5_6.FullFamily KiwiLean.Wave5_6.Family
namespace KiwiLean.Wave5_6

def HasPolePattern (m d : ℕ) : Prop :=
  ∃ σ : Perm m, ∃ _ : NeZero m,
    ∀ G : ℂ → ℂ, (∀ z, MeromorphicAt G z) →
      G =ᶠ[𝓝 0] (complexSeries (avoidanceEGF (σ:=σ))).sum →
      ∃ R : ℝ≥0, 0 < R ∧ (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).radius = R ∧
        meromorphicOrderAt (fun z => (G z)⁻¹) (canonicalPhase d*((R:ℝ):ℂ)) < 0

theorem patterned_family_pole (d b : ℕ) (hd : 0<d) :
    HasPolePattern (d*(2*b+5)+1) d := by
  let p := d*(2*b+3)
  let h := 2*d+1
  obtain ⟨hh,hp,hm,_,_⟩ := length_parameters d b hd
  change 3≤h at hh
  change h≤p at hp
  change p+h=d*(2*b+5)+1 at hm
  let _ : NeZero (p+h) := ⟨by omega⟩
  obtain ⟨σ,hσ,growth⟩ := marked_windows_growth hh hp
  have rule := overlap_rule_from_family hh hp σ hσ d b hd rfl rfl
  have perPos : 0 < period p h := by unfold period; omega
  rw [← hm]
  refine ⟨σ,inferInstance,?_⟩
  intro G hG hGerm
  obtain ⟨R,hR,_,hQr,hOrd⟩ :=
    actual_pole_from_avoidance_continuation σ d hd rule (period p h) perPos growth G hG hGerm
  exact ⟨R,hR,hQr,hOrd⟩

theorem every_even_length_has_negative_pole_pattern (m : ℕ) (hm : 6≤m) (even : Even m) :
    HasPolePattern m 1 := by
  obtain ⟨k,hk⟩ := even
  rw [show m=1*(2*(k-3)+5)+1 by omega]
  exact patterned_family_pole 1 (k-3) (by decide)

theorem sparse_lengths_have_pole_patterns (m : ℕ) (hm : 2≤m)
    (hex : ∀ s, m≠1+2^s ∧ m≠1+3*2^s) :
    ∃ s, HasPolePattern m (2^s) := by
  obtain ⟨s,u,odd,hu⟩ := Nat.exists_eq_two_pow_mul_odd (show m-1≠0 by omega)
  obtain ⟨v,hv⟩ := odd
  have h1 : u≠1 := by
    intro e
    rw [e,mul_one] at hu
    exact (hex s).1 (by omega)
  have h3 : u≠3 := by
    intro e
    rw [e,mul_comm] at hu
    exact (hex s).2 (by omega)
  refine ⟨s,?_⟩
  have E : m=(2^s)*(2*(v-2)+5)+1 := by
    have U : 2*(v-2)+5=u := by omega
    rw [U]
    omega
  rw [E]
  exact patterned_family_pole (2^s) (v-2) (by positivity)

theorem pattern_254163_negative_pole :
    ∃ σ : Perm 6, (∀ i, (σ i).val+1=pattern i.val) ∧
    ∀ G : ℂ → ℂ, (∀ z, MeromorphicAt G z) →
      G =ᶠ[𝓝 0] (complexSeries (avoidanceEGF (σ:=σ))).sum →
      ∃ R : ℝ≥0, 0 < R ∧ R ≤ 8 ∧ (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).radius = R ∧
        meromorphicOrderAt (fun z => (G z)⁻¹) (-((R:ℝ):ℂ)) < 0 := by
  obtain ⟨σ,hσ,growth⟩ := marked_windows_growth (p:=3) (h:=3) (by decide) (by decide)
  refine ⟨σ,?_ ,?_⟩
  · intro i
    have E : ∀ i : Fin 6, value 3 3 i.val = pattern i.val := by decide +kernel
    exact (hσ i).trans (E i)
  · intro G hG hGerm
    have rule := overlap_rule_from_family (p:=3) (h:=3) (by decide) (by decide)
      σ hσ 1 0 (by decide) rfl rfl
    obtain ⟨R,hR,hR8,hQr,hOrd⟩ := actual_pole_from_avoidance_continuation σ 1
      (by decide) rule (period 3 3) (by decide) growth G hG hGerm
    have H1 : canonicalPhase 1 = -1 := by simpa using canonicalPhase_pow 1 (by decide)
    rw [H1,neg_one_mul] at hOrd
    exact ⟨R,hR,hR8,hQr,hOrd⟩

#print axioms every_even_length_has_negative_pole_pattern
#print axioms sparse_lengths_have_pole_patterns
#print axioms pattern_254163_negative_pole
end KiwiLean.Wave5_6
