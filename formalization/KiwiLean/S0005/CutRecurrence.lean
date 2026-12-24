import KiwiLean.S0005.CutAttempts

/-! # Infinitely many successful escapes almost surely

By nonreturn and compactness one can stop the avoidance test at
any positive time without changing the limsup up to null sets. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Real Set Filter Topology
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ} {A : ℕ → Set Ω} {D T : ℝ}

theorem past_limsup (p : ∀ i, Past W T (A i)) : Past W T (limsup A atTop) := by
  let := MeasurableSpace.comap (history W T) inferInstance
  rw [limsup_eq_iInf_iSup_of_nat]
  change MeasurableSet (⋂ k, ⋃ i ≥ k, A i)
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun _ => p i

private theorem shortened (hD : 1 ≤ D) (t : T ∈ Ioo (0:ℝ) 1) {ω : Ω}
    (c : ContinuousOn (fun u => W u ω) (Icc (0:ℝ) 1))
    (nz : ∀ u ∈ Ioc (0:ℝ) 1, W u ω ≠ 0) :
    ∀ᶠ i in atTop, ω ∈ attempt W A D T i ↔ ω ∈ attempt W A D 1 i := by
  have cont : ContinuousOn (fun u => ‖W u ω‖^2) (Icc T 1) :=
    (c.mono (Icc_subset_Icc t.1.le le_rfl)).norm.pow 2
  obtain ⟨v,hv,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr t.2.le) cont
  have pos := sq_pos_of_pos (norm_pos_iff.mpr (nz v ⟨t.1.trans_le hv.1,hv.2⟩))
  have small : Tendsto (fun i => 6/5*diskSize D i) atTop (𝓝 0) := by
    simpa using (size_limit hD).const_mul (6/5)
  filter_upwards [small.eventually (gt_mem_nhds pos)] with i hi
  refine ⟨fun ok => ⟨ok.1,?_⟩,fun ok => attempt_short c ok t.2.le⟩
  apply (watch_iff (instant_pos D i).le le_rfl c).mpr
  intro u hu
  rcases le_total u T with a | b
  · exact (watch_iff (instant_pos D i).le t.2.le c).mp ok.2 u ⟨hu.1,a⟩
  exact le_trans (le_of_lt hi) (m ⟨b,hu.2⟩)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}

theorem Starts.recurrent (a : Starts μ W A D q) (h : Brownian μ W) :
    ∀ᵐ ω ∂μ, ∃ᶠ i in atTop, ω ∈ attempt W A D 1 i := by
  have m := past_limsup (fun i => attempt_past i (a.past i) (instant_mem a.size i).2)
  rw [← show (fun ω => ω ∈ limsup (attempt W A D 1) atTop) =
    (fun ω => ∃ᶠ i in atTop, ω ∈ attempt W A D 1 i) by
      funext ω; exact propext mem_limsup_iff_frequently_mem]
  apply germ_full h m _ (a.positive_frequent h)
  intro t ht
  let F (i : ℕ) := if instant D i ≤ t then attempt W A D t i else ∅
  have f (i : ℕ) : Past W t (F i) := by
    unfold F
    split
    · exact attempt_past i (a.past i) (by assumption)
    · exact ⟨∅,MeasurableSet.empty,preimage_empty⟩
  refine ⟨_,past_limsup f,?_⟩
  filter_upwards [h.continuous,no_return h] with ω c nz
  apply propext
  rw [mem_limsup_iff_frequently_mem,mem_limsup_iff_frequently_mem]
  apply frequently_congr
  filter_upwards [(instant_limit a.size).eventually (gt_mem_nhds ht.1),
    shortened (A:=A) a.size ht c nz] with i hi e
  simpa only [F,ite_eq_left (le_of_lt hi)] using e

#print axioms Starts.recurrent
end KiwiLean.S0005.Cut
