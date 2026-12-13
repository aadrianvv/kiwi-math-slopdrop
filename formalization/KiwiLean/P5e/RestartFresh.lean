import KiwiLean.P5e.RestartPieces
import KiwiLean.P5e.RestartStop

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece} {N : ℕ}

variable {τ : Path → ℝ≥0∞} {A D : Set Path} {E : Type*} [MeasurableSpace E]
  {g : Path → E}

theorem restart_finite (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) (ha : MeasurableSet A)
    (hs : ∀ x ∈ A, τ x ≠ ∞ → ∀ y, Agree (τ x).toNNReal x y → y ∈ A)
    (hD : MeasurableSet D) :
    Law B (A ∩ fresh τ ⁻¹' D) = Law B A * Law B D := by
  let U := A ∩ {x | τ x ≠ ∞}
  have hu : Decided τ U := by
    refine ⟨ha.inter ((measurableSet_eq_fun ht.meas measurable_const).compl),
      fun x hx => ⟨hx.2,fun y he => ⟨hs x hx.1 hx.2 y he,?_⟩⟩⟩
    change τ y ≠ ∞
    rw [ht.equal_of_agree hx.2 he]
    exact hx.2
  have he : A =ᵐ[Law B] U := by
    filter_upwards [hf] with x hx
    exact propext ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩
  have he' : (A ∩ fresh τ ⁻¹' D) =ᵐ[Law B] (U ∩ fresh τ ⁻¹' D) := by
    filter_upwards [hf] with x hx
    exact propext ⟨fun h => ⟨⟨h.1,hx⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [measure_congr he',measure_congr he,restart hB ht hu hD]

theorem fresh_preserves (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) :
    MeasurePreserving (fresh τ) (Law B) (Law B) := by
  refine ⟨fresh_meas ht,?_⟩
  ext D hD
  rw [Measure.map_apply (fresh_meas ht) hD]
  simpa only [univ_inter,measure_univ,one_mul] using
    restart_finite hB ht hf MeasurableSet.univ (fun _ _ _ _ _ => mem_univ _) hD

theorem legal_fresh (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) (hg : Legal τ g) :
    IndepFun g (fresh τ) (Law B) := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun S D hS hD => ?_
  have he : Law B (fresh τ ⁻¹' D) = Law B D := by
    rw [← Measure.map_apply (fresh_meas ht) hD,(fresh_preserves hB ht hf).map_eq]
  rw [he]
  refine restart_finite hB ht hf (hS.preimage hg.1) ?_ hD
  intro x hx hh y hy
  rw [mem_preimage,← hg.2 x y hh hy]
  exact hx

theorem parts_law (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) (i : ℕ) :
    IdentDistrib (parts τ i) (parts τ 0) (Law B) (Law B) := by
  refine ⟨(parts_meas ht _).aemeasurable,(parts_meas ht _).aemeasurable,?_⟩
  have hi := (fresh_preserves hB ht hf).iterate i
  change (Law B).map (stopPart τ ∘ (fresh τ)^[i]) = (Law B).map (stopPart τ)
  rw [← Measure.map_map (legal_part ht).1 hi.measurable,hi.map_eq]

end
end KiwiLean.P5e.Restart
