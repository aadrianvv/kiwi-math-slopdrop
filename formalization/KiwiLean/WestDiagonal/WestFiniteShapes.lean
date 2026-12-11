import KiwiLean.WestDiagonal.WestDoubleLoss
import KiwiLean.WestDiagonal.WestWitnessSuffix

namespace KiwiLean.Wave56_7

/-- All near-maximum obstructions are coded by the initial blocks and
their maxima. Nothing in this predicate depends on the internal
stack-sorted order of an ordinary block. -/
def CutoffShape (k : ℕ) (w : List ℕ) : Prop :=
  (k < w.length ∧ StableEnd w) ∨
  (k+2 ≤ w.length ∧ TwoCapShape w) ∨
  (w.length = k+3 ∧ ThreeCapShape w) ∨
  (w.length = k+3 ∧ DoubleTwoCapShape w)

theorem preFlushSurvives_shape_iff {k : ℕ} {w : List ℕ}
    (hk : 3 ≤ k) (hN : w.Nodup) (hL : w.length ≤ k+3) :
    PreFlushSurvives k w ↔ CutoffShape k w := by
  rw [preFlushSurvives_three hk hN hL]
  constructor
  · intro h
    rcases h with h | ⟨hl,hs⟩ | ⟨h₁,h₂,hS⟩
    · exact Or.inl h
    · have h0 : w ≠ [] := by intro e; simp [e] at hl; omega
      by_cases h : StableEnd w
      · have H := h.loss_one hN
        exact Or.inl ⟨by omega,h⟩
      · have H := loss_two_of_not_stable hN h0 h
        by_cases he : (westPreFlush w).length+2 = w.length
        · exact Or.inr (Or.inl ⟨by omega,(twoCapShape_iff hN).mp ⟨he,hs⟩⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega,(threeCapShape_iff hN).mp ⟨by omega,hs⟩⟩))
    · have h0 : w ≠ [] := by intro e; simp [e] at h₁
      by_cases h : StableEnd w
      · have H := h.loss_one hN
        exact Or.inl ⟨by omega,h⟩
      · have H := loss_two_of_not_stable hN h0 h
        exact Or.inr (Or.inr (Or.inr ⟨by omega,
          (doubleTwoCapShape_iff hN).mp ⟨by omega,by omega,hS⟩⟩))
  · rintro (h | ⟨hl,hs⟩ | ⟨hl,hs⟩ | ⟨hl,hs⟩)
    · exact Or.inl h
    · obtain ⟨hp,hq⟩ := (twoCapShape_iff hN).mpr hs
      exact Or.inr (Or.inl ⟨by omega,hq⟩)
    · obtain ⟨hp,hq⟩ := (threeCapShape_iff hN).mpr hs
      exact Or.inr (Or.inl ⟨by omega,hq⟩)
    · obtain ⟨hp,hq,hr⟩ := (doubleTwoCapShape_iff hN).mpr hs
      exact Or.inr (Or.inr ⟨by omega,by omega,hr⟩)

/-- Exact non-sortability criterion in terms of just the initial word.
The last-three suffix bound and smallest-three witness bound hold
simultaneously. The four shapes encode every case, with no reference
to any iterative pass in the criterion. -/
theorem west_n_minus_four_structural_iff {n : ℕ} (hn : 7 ≤ n) {w : List ℕ}
    (h : w.Perm (List.range' 1 n)) :
    (westStackSort^[n-4]) w ≠ List.range' 1 n ↔
      ∃ (l r : List ℕ) (b : ℕ), w = l ++ b :: r ∧ 1 ≤ b ∧ b ≤ 3 ∧ r.length ≤ 2 ∧
        CutoffShape (n-4) (westKeep b l) := by
  have HN := h.nodup_iff.mpr List.nodup_range'
  constructor
  · intro hF
    obtain ⟨b,hb,hb3,hs⟩ := (west_n_minus_four_failure_iff h).mp hF
    obtain ⟨l,r,hW⟩ := List.append_of_mem hb
    have H := (List.mem_range'_1.mp (h.mem_iff.mp hb)).1
    have hr : r.length ≤ 2 := surviving_witness_last_three l r (hW ▸ h) (hW ▸ hs)
    have hL := highPrefix_length_range h b
    have hc := (preFlushSurvives_shape_iff (by omega : 3 ≤ n-4) (highPrefix_nodup b HN)
      (by omega)).mp hs
    have hNot : b ∉ l := fun hmem => (List.nodup_append'.mp (hW ▸ HN)).2.2 hmem (by simp)
    rw [hW,highPrefix_split l r hNot] at hc
    exact ⟨l,r,b,hW,H,hb3,hr,hc⟩
  · rintro ⟨l,r,b,rfl,hb,hb3,_,hc⟩
    have hNot : b ∉ l := fun hmem => (List.nodup_append'.mp HN).2.2 hmem (by simp)
    have hL := highPrefix_length_range h b
    apply (west_n_minus_four_failure_iff h).mpr
    refine ⟨b,by simp,hb3,?_⟩
    apply (preFlushSurvives_shape_iff (by omega : 3 ≤ n-4) (highPrefix_nodup b HN)
      (by omega)).mpr
    rwa [highPrefix_split l r hNot]

#print axioms west_n_minus_four_structural_iff
end KiwiLean.Wave56_7
