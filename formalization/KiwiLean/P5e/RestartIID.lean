import KiwiLean.P5e.RestartFresh

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece} {N : ℕ}

variable {τ : Path → ℝ≥0∞}

theorem parts_box (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) (n : ℕ) (D : ℕ → Set Stopped)
    (hd : ∀ i, MeasurableSet (D i)) :
    Law B (⋂ i ∈ Finset.range n, parts τ i ⁻¹' D i) =
      ∏ i ∈ Finset.range n, Law B (parts τ 0 ⁻¹' D i) := by
  induction n generalizing D with
  | zero => simp
  | succ n ih =>
    let U := ⋂ i ∈ Finset.range n, parts τ i ⁻¹' D (i+1)
    have hu : MeasurableSet U := MeasurableSet.iInter fun i => MeasurableSet.iInter
      fun _ => (hd (i+1)).preimage (parts_meas ht i)
    have he : (⋂ i ∈ Finset.range (n+1), parts τ i ⁻¹' D i) =
        (stopPart τ ⁻¹' D 0) ∩ (fresh τ ⁻¹' U) := by
      ext x
      simp only [U,mem_iInter,mem_preimage,mem_inter_iff,Finset.mem_range]
      constructor
      · intro hh
        exact ⟨hh 0 (by omega),fun i hi => hh (i+1) (by omega)⟩
      · rintro ⟨h₀,h₁⟩ (_|i) hi
        · exact h₀
        · exact h₁ i (by omega)
    rw [he,Finset.prod_range_succ',mul_comm]
    have hh := indepFun_iff_measure_inter_preimage_eq_mul.mp
      (legal_fresh hB ht hf (legal_part ht)) (D 0) U (hd 0) hu
    rw [← Measure.map_apply (fresh_meas ht) hu,(fresh_preserves hB ht hf).map_eq] at hh
    exact hh.trans (congrArg (fun z => Law B (stopPart τ ⁻¹' D 0)*z)
      (ih (fun i => D (i+1)) (fun i => hd (i+1))))

/-- Independence of the whole stopped pieces, including their duration.
No independence between the path and the duration of a piece is asserted. -/
theorem parts_iid (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) : iIndepFun (parts τ) (Law B) := by
  classical
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_
  intro S D hD
  obtain ⟨n,hs⟩ := S.exists_nat_subset_range
  let T (i : ℕ) : Set Stopped := if i ∈ S then D i else univ
  have hm (i : ℕ) : MeasurableSet (T i) := by
    unfold T
    split
    · exact hD i (by assumption)
    · exact MeasurableSet.univ
  have he : (⋂ i ∈ S, parts τ i ⁻¹' D i) = ⋂ i ∈ Finset.range n, parts τ i ⁻¹' T i := by
    ext x
    simp only [mem_iInter,mem_preimage]
    constructor
    · intro h i _
      by_cases hi : i ∈ S
      · simpa only [T,ite_eq_left hi] using h i hi
      · simp [T,hi]
    · intro h i hi
      simpa only [T,ite_eq_left hi] using h i (hs hi)
  rw [he,parts_box hB ht hf n T hm]
  refine (Finset.prod_subset hs (f := fun i => Law B (parts τ 0 ⁻¹' T i))
    (fun i _ hi => by simp [T,hi])).symm.trans ?_
  refine Finset.prod_congr rfl fun i hi => ?_
  have hTi : T i = D i := by simp [T,hi]
  rw [hTi,← Measure.map_apply (parts_meas ht 0) (hD i hi),
    ← Measure.map_apply (parts_meas ht i) (hD i hi),(parts_law hB ht hf i).map_eq]

#print axioms parts_law
#print axioms parts_iid

end
end KiwiLean.P5e.Restart
