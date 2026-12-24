import KiwiLean.P5e.RestartStop

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000


variable {τ σ : Path → ℝ≥0∞} {A : Set Path} {E : Type*} [MeasurableSpace E]

theorem Decided.before (ht : Stop τ) (hs : Stop σ) : Decided τ {x | τ x < σ x} := by
  refine ⟨measurableSet_lt ht.meas hs.meas,?_⟩
  intro x hx
  change τ x < σ x at hx
  have hn := ne_top_of_lt hx
  refine ⟨hn,fun y he => ?_⟩
  change τ y < σ y
  rw [ht.equal_of_agree hn he]
  by_contra! h
  have hu : σ x ≤ (τ x).toNNReal :=
    ((hs.known _).2 x y he).mpr (h.trans (ENNReal.coe_toNNReal hn).symm.le)
  exact hx.not_ge (hu.trans (ENNReal.coe_toNNReal hn).le)

theorem Decided.within {s : ℝ≥0} (ht : Stop τ) :
    Decided τ {x | τ x ≤ s} := by
  refine ⟨(ht.known _).1,fun x hx => ?_⟩
  have hn : τ x ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hx
  refine ⟨hn,fun y he => ?_⟩
  change τ y ≤ s
  rw [ht.equal_of_agree hn he]
  exact hx

theorem Decided.inter {D : Set Path} (ha : Decided τ A) (hd : Decided τ D) :
    Decided τ (A ∩ D) := by
  refine ⟨ha.1.inter hd.1,fun x hx => ?_⟩
  exact ⟨(ha.2 _ hx.1).1,fun y he =>
    ⟨(ha.2 _ hx.1).2 y he,(hd.2 _ hx.2).2 y he⟩⟩

theorem Decided.test {g : Path → E} {S : Set E} (ha : Decided τ A)
    (hg : Legal τ g) (hs : MeasurableSet S) : Decided τ (A ∩ g ⁻¹' S) := by
  refine ⟨ha.1.inter (hs.preimage hg.1),fun x hx => ?_⟩
  obtain ⟨hf,h⟩ := ha.2 x hx.1
  refine ⟨hf,fun y he => ⟨h y he,?_⟩⟩
  change g y ∈ S
  rw [← hg.2 x y hf he]
  exact hx.2

theorem legal_position (ht : Stop τ) : Legal τ (fun x => x (τ x).toNNReal) := by
  have he : Continuous (fun z : Path × ℝ≥0 => z.1 z.2) := by fun_prop
  refine ⟨he.measurable.comp
    (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp ht.meas)),?_⟩
  intro x y hx hi
  change x (τ x).toNNReal = y (τ y).toNNReal
  rw [ht.equal_of_agree hx hi]
  exact hi _ le_rfl

theorem const_stop (t : ℝ≥0) : Stop (fun _ => (t:ℝ≥0∞)) :=
  ⟨measurable_const,fun _ =>
    ⟨measurableSet_le measurable_const measurable_const,fun _ _ _ => Iff.rfl⟩⟩

theorem Known.decided {t : ℝ≥0} (ha : Known t A) : Decided (fun _ => (t:ℝ≥0∞)) A := by
  refine ⟨ha.1,fun x hx => ⟨ENNReal.coe_ne_top,fun y he => ?_⟩⟩
  rw [ENNReal.toNNReal_coe] at he
  exact (ha.2 x y he).mp hx

theorem Stop.survival (ht : Stop τ) (t : ℝ≥0) : Known t {x | (t:ℝ≥0∞) < τ x} := by
  refine ⟨measurableSet_lt measurable_const ht.meas,fun x y he => ?_⟩
  simp only [mem_ofPred_eq,← not_le]
  exact not_congr ((ht.known _).2 x y he)


end
end KiwiLean.P5e.Restart
