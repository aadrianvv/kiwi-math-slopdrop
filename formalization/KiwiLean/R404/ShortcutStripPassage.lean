import KiwiLean.R404.ShortcutTrimInterval

/-! R404 SHORTCUTS §4: elementary clipping of a continuous path in a
strip between its last entrance-side contact and first exit-side
contact, retaining a genuine crossing of the closed rectangle. -/

noncomputable section

open Set Filter Function
open scoped BoundedContinuousFunction Topology

namespace KiwiLean.R404

theorem exists_strip_passage (f : ShortcutTime → ℝ) (hf : Continuous f)
    {s t : ShortcutTime} (hst : s ≤ t) {a b : ℝ} (hab : a < b)
    (hs : f s < a) (ht : b < f t) :
    ∃ u v : ShortcutTime, s ≤ u ∧ u < v ∧ v ≤ t ∧ f u = a ∧ f v = b ∧
      ∀ w ∈ Icc u v, a ≤ f w ∧ f w ≤ b := by
  let B : Set ShortcutTime := Icc s t ∩ f ⁻¹' ({b} : Set ℝ)
  have hcB : IsCompact B := (isClosed_Icc.inter (isClosed_singleton.preimage hf)).isCompact
  have hB : B.Nonempty := by
    obtain ⟨v,hv1,hv2⟩ := shortcutTime_ivt hf hst (v := b) (by
      rw [uIcc_of_le ((hs.trans hab).trans ht).le]
      exact ⟨(hs.trans hab).le,ht.le⟩)
    exact ⟨v,hv1,hv2⟩
  obtain ⟨v,hv,hvMin⟩ := hcB.exists_isLeast hB
  have hvb : f v = b := hv.2
  let A : Set ShortcutTime := Icc s v ∩ f ⁻¹' ({a} : Set ℝ)
  have hcA : IsCompact A := (isClosed_Icc.inter (isClosed_singleton.preimage hf)).isCompact
  have hA : A.Nonempty := by
    obtain ⟨u,hu1,hu2⟩ := shortcutTime_ivt hf hv.1.1 (v := a) (by
      rw [hvb,uIcc_of_le (hs.trans hab).le]
      exact ⟨hs.le,hab.le⟩)
    exact ⟨u,hu1,hu2⟩
  obtain ⟨u,hu,huMax⟩ := hcA.exists_isGreatest hA
  have hua : f u = a := hu.2
  have hu' : u < v := lt_of_le_of_ne hu.1.2 (fun h => hab.ne (hua.symm.trans (h ▸ hvb)))
  refine ⟨u,v,hu.1.1,hu',hv.1.2,hua,hvb,fun w hw => ?_⟩
  constructor
  · by_contra! hwa
    obtain ⟨r,hr,hra⟩ := shortcutTime_ivt hf hw.2 (v := a) (by
      rw [hvb,uIcc_of_le (hwa.trans hab).le]
      exact ⟨hwa.le,hab.le⟩)
    have hur : u < r := by
      refine lt_of_le_of_ne (hw.1.trans hr.1) ?_
      intro h
      have hw' : w = u := le_antisymm (hr.1.trans h.ge) hw.1
      rw [hw',hua] at hwa
      exact (lt_irrefl _) hwa
    exact hur.not_ge (huMax (show r ∈ A from ⟨⟨hu.1.1.trans hur.le,hr.2⟩,hra⟩))
  · by_contra! hwb
    obtain ⟨r,hr,hrb⟩ := shortcutTime_ivt hf (hu.1.1.trans hw.1) (v := b) (by
      rw [uIcc_of_le ((hs.trans hab).trans hwb).le]
      exact ⟨(hs.trans hab).le,hwb.le⟩)
    have hrv : r < v := by
      refine lt_of_le_of_ne (hr.2.trans hw.2) ?_
      intro h
      have hw' : w = v := le_antisymm hw.2 (h.symm.le.trans hr.2)
      rw [hw',hvb] at hwb
      exact (lt_irrefl _) hwb
    exact hrv.not_ge (hvMin (show r ∈ B from ⟨⟨hr.1,hrv.le.trans hv.1.2⟩,hrb⟩))

#print axioms exists_strip_passage

end KiwiLean.R404
