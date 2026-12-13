import KiwiLean.P6b.EntropySecant

/-! Uniform strict loss for an exceptional vertex in the exact-phase
argument. Every possible set of negligible parts incurs a gap unless
there is one such part and its mass accounts for all nonneighbors. -/
namespace KiwiLean.P6b
open Finset Real
noncomputable section

variable {I : Type*} [DecidableEq I]

theorem exceptional_factor {a b δ : ℝ} (hb : 0 < b) (hab : b < a) (hδ : 0 < δ)
    (small : I) (J : Finset I) :
    let v := fun i ↦ if i=small then b else a
    let s := ∑ i ∈ J, v i
    ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ ∀ z : ℝ, s ≤ z →
      (∀ i, J = {i} → v i + δ ≤ z) → s / deletionMultiplier a b z ≤ κ := by
  let v : I → ℝ := fun i ↦ if i=small then b else a
  let s := ∑ i ∈ J, v i
  have ha := hb.trans hab
  have hv (i : I) : 0 ≤ v i := by
    unfold v
    split <;> positivity
  have hs : 0 ≤ s := sum_nonneg (fun i _ ↦ hv i)
  have Dpos (z : ℝ) : 0 < deletionMultiplier a b z := Real.exp_pos _
  have Dmono := (deletionMultiplier_strictMono hb hab).monotone
  suffices ∃ d : ℝ, s < d ∧ ∀ z : ℝ, s ≤ z →
      (∀ i, J = {i} → v i + δ ≤ z) → d ≤ deletionMultiplier a b z by
    obtain ⟨d,hd,hD⟩ := this
    have hd' := hs.trans_lt hd
    exact ⟨s/d,div_nonneg hs hd'.le,(div_lt_one hd').mpr hd,
      fun z hz hz' ↦ div_le_div_of_nonneg_left hs hd' (hD z hz hz')⟩
  by_cases he : J = ∅
  · have hs' : s = 0 := by simp [s,he]
    exact ⟨deletionMultiplier a b 0, hs'.symm ▸ Dpos 0,
      fun z hz _ ↦ Dmono (hs'.symm ▸ hz)⟩
  by_cases hsingle : ∃ i, J = {i}
  · obtain ⟨i,hi⟩ := hsingle
    have hs' : s = v i := by simp [s,hi]
    have hD : deletionMultiplier a b (v i) = v i := by
      unfold v
      split
      · exact deletionMultiplier_bottom hb hab
      · exact deletionMultiplier_top ha
    refine ⟨deletionMultiplier a b (v i+δ),?_,fun z _ hz ↦ Dmono (hz i hi)⟩
    rw [hs',← hD]
    exact (deletionMultiplier_strictMono hb hab) (by linarith)
  have hne := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨i,hi⟩ := hne
  have hpair : ∃ j ∈ J, j ≠ i := by
    by_contra! h
    apply hsingle
    exact ⟨i,by
      ext k
      exact ⟨fun hk ↦ mem_singleton.mpr (h k hk),fun hk ↦ (mem_singleton.mp hk).symm ▸ hi⟩⟩
  obtain ⟨j,hj,hji⟩ := hpair
  have H := sum_le_sum_of_subset_of_nonneg
    (Finset.insert_subset_iff.mpr ⟨hj,Finset.singleton_subset_iff.mpr hi⟩ :
      ({j,i}:Finset I) ⊆ J) (fun k _ _ ↦ hv k)
  rw [sum_insert (by simpa using hji),sum_singleton] at H
  have hij : a < v j + v i := by
    unfold v
    split_ifs with hjs his
    · exact False.elim (hji (hjs.trans his.symm))
    · linarith
    · linarith
    · linarith
  exact ⟨deletionMultiplier a b s,lt_deletionMultiplier_of_gt hb hab (hij.trans_le H),
    fun z hz _ ↦ Dmono hz⟩

#print axioms exceptional_factor
end
end KiwiLean.P6b
