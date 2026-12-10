module

public import KiwiLean.AuditC3Finish
public import KiwiLean.AuditC3Profiles
public import KiwiLean.AuditC3Replay

/-! The full sharp self-posed follow-up to Bogdanov's prior 3/4 bound. -/

@[expose] public section
namespace KiwiLean.AuditC3

/-- One shared rational degree-potential table must simultaneously pass both
finite checks. The high-degree region has an unconditional proof. -/
def Certificate : Prop :=
  ∃ table : ℕ → ℕ → ℚ, LowProfileCertificate table ∧
    MediumProfileCertificate table

/-- Sharp expected count of distinct closed-neighborhood maxima, with exact
equality classification. The finite certificate is replayed in checks/verify.py. -/
theorem sharp_closed_neighborhood_maxima (cert : Certificate)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    expectedDistinct G ≤ (81215/144144:ℝ)*(Fintype.card V:ℝ) ∧
      (expectedDistinct G = (81215/144144:ℝ)*(Fintype.card V:ℝ) ↔
        ∃ n : ℕ, 5 ≤ n ∧ Nonempty (threeLeafCycle n ≃g G)) := by
  classical
  obtain ⟨t,low,mid⟩ := cert
  have hm : MediumProfileBound t := by
    intro d l es hd hd' hl hlen he
    exact mediumDegree_groupValue_lt t mid hd (by omega) hl hlen he
  apply expectedDistinct_sharp_of_local G hG hn (fun d e => (degreePotential t d e:ℝ))
  · intro d e
    exact_mod_cast degreePotential_antisymm t d e
  · exact localProfileBound G t low hm

/-- The statement normalized by graph order as in the proof packet. -/
theorem sharp_ratio_iff (cert : Certificate) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    expectedDistinct G / (Fintype.card V:ℝ) ≤ 81215/144144 ∧
      (expectedDistinct G / (Fintype.card V:ℝ) = 81215/144144 ↔
        ∃ n : ℕ, 5 ≤ n ∧ Nonempty (threeLeafCycle n ≃g G)) := by
  obtain ⟨hle,heq⟩ := sharp_closed_neighborhood_maxima cert G hG hn
  have hp : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨(div_le_iff₀ hp).mpr hle, (div_eq_iff hp.ne').trans heq⟩

#print axioms sharp_closed_neighborhood_maxima
#print axioms sharp_ratio_iff
end KiwiLean.AuditC3
