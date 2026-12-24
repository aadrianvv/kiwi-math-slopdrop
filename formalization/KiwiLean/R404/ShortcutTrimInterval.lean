import KiwiLean.R404.ShortcutPolygonalCompactness
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-! R404 SHORTCUTS §4: last departure from the first closed neighborhood
before the first arrival in the second closed neighborhood. The two
endpoints are on the boundaries, and all retained times stay separated
from both original endpoints. -/

noncomputable section

open Set Metric
open scoped BoundedContinuousFunction Topology

namespace KiwiLean.R404

theorem shortcutTime_ivt {f : ShortcutTime → ℝ} (hf : Continuous f)
    {s t : ShortcutTime} (hst : s ≤ t) {v : ℝ} (hv : v ∈ uIcc (f s) (f t)) :
    ∃ u ∈ Icc s t, f u = v := by
  let h0 : (0 : ℝ) ≤ 3 := by norm_num
  let F : ℝ → ℝ := f ∘ projIcc 0 3 h0
  have HC : Continuous F := hf.comp continuous_projIcc
  have hF (u : ShortcutTime) : F u.val = f u := by
    change f (projIcc 0 3 h0 u.val) = f u
    rw [projIcc_of_mem h0 u.property]
  have hst' : s.val ≤ t.val := hst
  obtain ⟨u,hu,huv⟩ := intermediate_value_uIcc (a := s.val) (b := t.val) HC.continuousOn
    (by simpa only [hF] using hv)
  rw [uIcc_of_le hst'] at hu
  let u' : ShortcutTime := ⟨u,s.property.1.trans hu.1,hu.2.trans t.property.2⟩
  exact ⟨u',hu,(hF u').symm.trans huv⟩

theorem isConnected_shortcutTime_Icc {s t : ShortcutTime} (hst : s ≤ t) :
    IsConnected (Icc s t) := by
  let h0 : (0 : ℝ) ≤ 3 := by norm_num
  have hst' : s.val ≤ t.val := hst
  have hEq : projIcc 0 3 h0 '' Icc s.val t.val = Icc s t := by
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      rw [projIcc_of_mem h0 ⟨s.property.1.trans hv.1,hv.2.trans t.property.2⟩]
      exact hv
    · intro hu
      exact ⟨u.val,hu,projIcc_of_mem h0 u.property⟩
  rw [← hEq]
  exact (isConnected_Icc hst').image _ continuous_projIcc.continuousOn

theorem exists_shortcutTrimInterval
    {X : Type*} [MetricSpace X] (g : ShortcutTime →ᵇ X) {γ : ℝ} (hγ : 0 < γ)
    (hSep : 6*γ < dist (g shortcutStart) (g shortcutEnd)) :
    ∃ s t : ShortcutTime, s < t ∧
      dist (g s) (g shortcutStart) = 3*γ ∧ dist (g t) (g shortcutEnd) = 3*γ ∧
      g s ≠ g t ∧ ∀ u ∈ Icc s t,
        2*γ < dist (g u) (g shortcutStart) ∧ 2*γ < dist (g u) (g shortcutEnd) := by
  let da (s : ShortcutTime) := dist (g s) (g shortcutStart)
  let db (s : ShortcutTime) := dist (g s) (g shortcutEnd)
  have hcA : Continuous da := g.continuous.dist continuous_const
  have hcB : Continuous db := g.continuous.dist continuous_const
  let B : Set ShortcutTime := db ⁻¹' Iic (3*γ)
  have hB : IsCompact B := (isClosed_Iic.preimage hcB).isCompact
  have hEnd : shortcutEnd ∈ B := by
    change dist (g shortcutEnd) (g shortcutEnd) ≤ 3*γ
    rw [dist_self]
    positivity
  obtain ⟨t,ht,htMin⟩ := hB.exists_isLeast ⟨_,hEnd⟩
  have htB : db t ≤ 3*γ := ht
  have hOutsideA : 3*γ < da t := by
    have H := dist_triangle (g shortcutStart) (g t) (g shortcutEnd)
    rw [dist_comm (g shortcutStart) (g t)] at H
    change dist (g shortcutStart) (g shortcutEnd) ≤ da t + db t at H
    linarith only [H,hSep,htB]
  let A : Set ShortcutTime := Iic t ∩ da ⁻¹' Iic (3*γ)
  have hA : IsCompact A := (isClosed_Iic.inter (isClosed_Iic.preimage hcA)).isCompact
  have hStart : shortcutStart ∈ A := by
    constructor
    · exact t.property.1
    · change dist (g shortcutStart) (g shortcutStart) ≤ 3*γ
      rw [dist_self]
      positivity
  obtain ⟨s,hs,hsMax⟩ := hA.exists_isGreatest ⟨_,hStart⟩
  have hsA : da s ≤ 3*γ := hs.2
  have hst : s < t := by
    refine lt_of_le_of_ne hs.1 ?_
    intro h
    rw [h] at hsA
    exact hOutsideA.not_ge hsA
  have hOutsideB : 3*γ < db s := by
    by_contra! h
    exact hst.not_ge (htMin (show s ∈ B from h))
  have hsEq : da s = 3*γ := by
    refine le_antisymm hsA ?_
    by_contra! h
    obtain ⟨u,hu,huA⟩ := shortcutTime_ivt hcA hst.le
      (by rw [uIcc_of_le (h.le.trans hOutsideA.le)]; exact ⟨h.le,hOutsideA.le⟩)
    have hsu : s < u := by
      refine lt_of_le_of_ne hu.1 ?_
      intro h'
      rw [← h'] at huA
      exact h.ne huA
    exact hsu.not_ge (hsMax (show u ∈ A from ⟨hu.2,huA.le⟩))
  have htEq : db t = 3*γ := by
    refine le_antisymm htB ?_
    by_contra! h
    obtain ⟨u,hu,huB⟩ := shortcutTime_ivt hcB hst.le
      (by rw [uIcc_comm,uIcc_of_le (h.le.trans hOutsideB.le)]; exact ⟨h.le,hOutsideB.le⟩)
    have hut : u < t := by
      refine lt_of_le_of_ne hu.2 ?_
      intro h'
      rw [h'] at huB
      exact h.ne huB
    exact hut.not_ge (htMin (show u ∈ B from huB.le))
  refine ⟨s,t,hst,hsEq,htEq,?_,?_⟩
  · intro h
    have he : db s = db t := by unfold db; rw [h]
    linarith only [he,htEq,hOutsideB]
  · intro u hu
    have huA : 3*γ ≤ da u := by
      rcases hu.1.eq_or_lt with h|h
      · rw [← h,hsEq]
      · by_contra! hn
        exact h.not_ge (hsMax (show u ∈ A from ⟨hu.2,hn.le⟩))
    have huB : 3*γ ≤ db u := by
      rcases hu.2.eq_or_lt with h|h
      · rw [h,htEq]
      · by_contra! hn
        exact h.not_ge (htMin (show u ∈ B from hn.le))
    exact ⟨by linarith only [huA,hγ],by linarith only [huB,hγ]⟩

#print axioms exists_shortcutTrimInterval

end KiwiLean.R404
