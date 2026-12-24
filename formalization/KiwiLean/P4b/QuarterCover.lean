import KiwiLean.P4b.QuarterWindow
import KiwiLean.P4b.QuarterInteger
import Mathlib.Topology.Order.Compact

/-! The slopes that touch the central region are covered by windows
which pass the two exterior area tests. -/
namespace KiwiLean.P4b.Quarter
open Real Set MeasureTheory
noncomputable section

variable {N : ℕ} {B I : ℝ → ℝ} {M : ℝ}

theorem continuous_bound (hN : 2 ≤ N) (hM : 0 ≤ M) (hI : ContinuousOn I (Icc 0 (6*N)))
    (hc : central B I N) (hl : ∀ i ∈ sites N, localOK B I (i-1) M)
    (s : Finset ℕ) (hs : ∀ i ∈ sites N, outer B I N M i → i ∈ s) :
    √N ≤ M*(s.card:ℝ) := by
  let f (i : ℕ) := Icc (B (i-1)-M) (B (i-1)+M)
  have he : Icc (B (3*N)-√N) (B (3*N)+√N) ⊆ ⋃ i ∈ s, f i := by
    intro w hw
    have hg : ContinuousOn (fun t ↦ I t-w*t) (Icc (0:ℝ) (6*N)) :=
      hI.sub (continuous_const.mul continuous_id).continuousOn
    obtain ⟨t,ht,hu⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by positivity)) hg
    have h : contact I N t w := fun _ hy ↦ hu hy
    obtain ⟨ha,hb⟩ := central_contact hN hc hw ht h
    let i := ⌊t⌋₊
    have hi : i ∈ sites N := by
      rw [sites, Finset.mem_Icc]
      refine ⟨Nat.le_floor (by push_cast; exact ha.le),?_⟩
      exact Nat.floor_le_of_le (by push_cast; exact hb.le)
    have hti : t ∈ Icc (i:ℝ) (i+1) :=
      ⟨Nat.floor_le ht.1,(Nat.lt_floor_add_one t).le⟩
    obtain ⟨hw',hs'⟩ := contact_test hN hi hM hti h (hl _ hi)
    exact Set.mem_iUnion₂.mpr ⟨i,hs _ hi hs',hw'⟩
  have hf (i : ℕ) : volume.real (f i) = 2*M := by
    unfold f
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hv := (measureReal_mono (μ := volume) he
    (measure_biUnion_ne_top s.finite_toSet (fun _ _ ↦ by simp [f,Real.volume_Icc]))).trans
      (measureReal_biUnion_finset_le s f)
  rw [Real.volume_real_Icc_of_le (by linarith [Real.sqrt_nonneg (N:ℝ)])] at hv
  simp only [hf,Finset.sum_const,nsmul_eq_mul] at hv
  linarith

#print axioms continuous_bound
end
end KiwiLean.P4b.Quarter
