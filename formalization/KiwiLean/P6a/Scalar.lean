module

public import KiwiLean.P6a.ScalarTwo
public import KiwiLean.P6a.Mixture

/-! Continuity and the scalar inequality for finite probability laws. -/
@[expose] public section
namespace KiwiLean.P6a.Scalar
open Set Real

variable {h : ℝ → ℝ}

/-- The parameter interval is compact, so the closed preimages of H map
to closed preimages of h on the whole branch, including its endpoints. -/
private lemma branch_cont (p : Profile h) {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn h (Icc (1/((k : ℝ)+1)) (1/k)) := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  apply continuousOn_iff_isClosed.mpr
  intro T hT
  let S := Icc (0:ℝ) 1 ∩ H k ⁻¹' T
  have hs : IsClosed S := (H_cont hk').preimage_isClosed_of_isClosed isClosed_Icc hT
  have hsub : S ⊆ Icc (0:ℝ) 1 := inter_subset_left
  have hc : IsCompact S := isCompact_Icc.of_isClosed_subset hs hsub
  refine ⟨X k '' S, (hc.image_of_continuousOn ((X_cont hk').mono hsub)).isClosed, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, rfl⟩ := param hk' hx.2
    exact ⟨⟨t, ⟨ht, by rw [mem_preimage, ← p k hk t ht]; exact hx.1⟩, rfl⟩, hx.2⟩
  · rintro ⟨⟨t, ⟨ht, htT⟩, rfl⟩, hx⟩
    exact ⟨by rw [mem_preimage, p k hk t ht]; exact htT, hx⟩

private lemma finite_cont (p : Profile h) {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn h (Icc (1/(k:ℝ)) 1) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have hu := (branch_cont p hk).union_of_isClosed ih isClosed_Icc isClosed_Icc
    rw [Icc_union_Icc_eq_Icc (one_div_le_one_div_of_le hk' (by linarith))
      ((div_le_one hk').mpr (Nat.one_le_cast.mpr hk))] at hu
    simpa only [Nat.cast_succ] using hu

/-- Continuity on (0,1] follows by gluing finitely many branches near
each strictly positive argument. -/
theorem Profile.continuous (p : Profile h) : ContinuousOn h (Ioc 0 1) := by
  intro x hx
  obtain ⟨k, hk⟩ := exists_nat_gt (1/x)
  have hk' : 0 < (k : ℝ) := (one_div_pos.mpr hx.1).trans hk
  have hxk := (one_div_lt hk' hx.1).mpr hk
  refine (finite_cont p (Nat.cast_pos.mp hk') x ⟨hxk.le, hx.2⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨_, Ioi_mem_nhds hxk, fun _ hy => ⟨le_of_lt hy.1, hy.2.2⟩⟩

/-- Inequality (2) for independent samples from any finite law. -/
theorem Profile.mixture (p : Profile h) {ι : Type*} (s : Finset ι) (x w : ι → ℝ)
    (hx : ∀ i ∈ s, x i ∈ Ioc (0:ℝ) 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) :
    h (∑ i ∈ s, ∑ j ∈ s, w i * w j * max (x i) (x j)) ≤ ∑ i ∈ s, w i * h (x i) :=
  KiwiLean.P6a.mixture p.anti p.two s x w hx hw hs

end KiwiLean.P6a.Scalar
