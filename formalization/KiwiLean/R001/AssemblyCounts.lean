import KiwiLean.R001.Triangular
import KiwiLean.R001.Penultimate

/-! The simultaneous coefficient arithmetic of the local pieces, without
claiming they have been grafted into a single convex polytope. -/

namespace KiwiLean.R001
open Finset
open scoped BigOperators

/-- Admissible deleted corner profiles in ambient dimension `d+1`. -/
def cutProfiles (d m : ℕ) : Set Profile :=
  {v | ∃ r ∈ Ico 1 m, v = ofResidues (signedCutPolynomial d m r)}

private theorem caps_to_union {d : ℕ} {m : ℕ → ℕ} {v : Profile}
    (h : NonnegGenerated (lowerCapProfiles (d+1) m) v) :
    NonnegGenerated (lowerCapProfiles (d+1) m ∪ cutProfiles d (m d)) v := by
  induction h with
  | zero => exact .zero
  | basic h => exact .basic (Or.inl h)
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | smul hq _ hh => exact hh.smul hq

/-- All admissible profiles can be matched at one integer scale by actual
weighted cap counts and signed corner deletions. The conclusion describes
local lattice counts, not convexity, face indices or global placement. -/
theorem allLocalCounts_integral (d : ℕ) (m : ℕ → ℕ) (hm : ∀ j, 0 < m j)
    (chain : ∀ j i, j ≤ i → m i ∣ m j)
    (target : Profile) (hperiod : ∀ j, Function.Periodic (target j) (m j))
    (hzero : ∀ j, target j 0 = 0) (hhigh : ∀ j, d < j → target j = 0)
    (c : ℕ → ℚ) (hc : ∀ r ∈ Ico 1 (m d), 0 ≤ c r)
    (hfacet : ∀ k, target d k = -∑ r ∈ Ico 1 (m d), c r * facetFraction (m d) r k) :
    ∃ (D : ℕ) (l : List (ℕ × Profile)), 0 < D ∧
      (∀ t ∈ l, t.2 ∈ lowerCapProfiles (d+1) m ∪ cutProfiles d (m d)) ∧
      (l.map (fun t ↦ (t.1 : ℚ) • t.2)).sum = (D : ℚ) • target := by
  let W (r : ℕ) := ofResidues (signedCutPolynomial d (m d) r)
  let A (r : ℕ) := c r / cutAmplitude d (m d) r
  let initial : Profile := ∑ r ∈ Ico 1 (m d), A r • W r
  have hinit : NonnegGenerated (lowerCapProfiles (d+1) m ∪ cutProfiles d (m d)) initial := by
    apply NonnegGenerated.sum
    intro r hr
    have hrm := (mem_Ico.mp hr).2
    have hg : W r ∈ lowerCapProfiles (d+1) m ∪ cutProfiles d (m d) := Or.inr ⟨r,hr,rfl⟩
    exact (NonnegGenerated.basic hg).smul
      (div_nonneg (hc r hr) (cutAmplitude_pos d (m d) r (hm d) hrm).le)
  have hiz (j : ℕ) : initial j 0 = 0 := by
    simp [initial,W,ofResidues,Finset.sum_apply]
  have hip (j : ℕ) : Function.Periodic (initial j) (m j) := by
    intro k
    simp only [initial, W, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofResidues]
    apply sum_congr rfl
    intro r _
    by_cases hj : j ≤ d
    · obtain ⟨q,hq⟩ := chain j d hj
      have hh := (signedCut_periodic d (m d) r).nsmul q k
      change signedCutPolynomial d (m d) r (k+q*m d) = _ at hh
      rw [mul_comm q (m d), ← hq] at hh
      rw [hh]
    · rw [signedCut_above d (m d) r _ j (by omega),
          signedCut_above d (m d) r k j (by omega)]
  have hid : initial d = target d := by
    funext k
    simp only [initial, W, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofResidues,
      hfacet, ← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro r hr
    have hrm := (mem_Ico.mp hr).2
    rw [signedCut_top d (m d) r k (hm d) hrm.le]
    have hn := (cutAmplitude_pos d (m d) r (hm d) hrm).ne'
    dsimp [A]
    field_simp
  have hir (j : ℕ) (hj : d < j) : initial j = 0 := by
    funext k
    simp [initial, W, Finset.sum_apply, ofResidues, signedCut_above d (m d) _ _ j hj]
  have hlow : NonnegGenerated (lowerCapProfiles (d+1) m) (target-initial) := by
    apply lowerCaps_complete (d+1) m hm chain
    · intro j k
      change target j (k+m j) - initial j (k+m j) = target j k - initial j k
      rw [hperiod j k, hip j k]
    · intro j
      simp [hzero j,hiz j]
    · intro j hj
      have h : d ≤ j := by omega
      rcases lt_or_eq_of_le h with hj' | rfl
      · simp [hir j hj',hhigh j hj']
      · simp [hid]
  have hend := (caps_to_union hlow).add hinit
  rw [sub_add_cancel] at hend
  exact NonnegGenerated.exists_integral_certificate hend

#print axioms allLocalCounts_integral
end KiwiLean.R001
