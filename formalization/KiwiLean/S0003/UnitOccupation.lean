import KiwiLean.S0003.DeterministicOccupation

/-! Continuity from below on expanding deterministic scans of
the unit interval controls arbitrary hitting events. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Rayleigh

variable {Ω : Type*} [MeasurableSpace Ω]

theorem unit_occupation (μ : Measure Ω) [IsFiniteMeasure μ]
    {D Y : ℝ → Set Ω} {U : Set Ω} {δ : ℝ}
    (δp : 0 < δ) (δl : δ ≤ 1) (md : ∀ q, MeasurableSet (D q))
    (my : ∀ t, MeasurableSet (Y t))
    (op : ∀ ω, IsOpen {t | ω ∈ D t})
    (hit : ∀ ω ∈ U, ∃ t ∈ Icc (0:ℝ) 1, ω ∈ D t)
    (stay : ∀ s : Finset ℝ, (∀ q ∈ s, q ∈ Icc (0:ℝ) 1) → ∀ q ∈ s, ∀ t ∈ Ioc q (q+δ),
      μ.real (early D s q) / 2 ≤ μ.real (early D s q ∩ Y t))
    {A p b : ℝ} (an : 0 ≤ A) (hp : 0 < p) (hb : 0 < b)
    (heat : ∀ t ∈ Ioc (0:ℝ) 2, μ.real (Y t) ≤ A * gaussian p b t) :
    δ * (μ.real U / 2) ≤ A * (b ^ (-p) * Gamma p) := by
  let I := Icc (0:ℝ) 1
  let _ : Nonempty I := ⟨0,left_mem_Icc.mpr zero_le_one⟩
  let T (n : ℕ) := (TopologicalSpace.denseSeq I n).val
  let s (n : ℕ) := (Finset.range n).image T
  have B (n : ℕ) (q : ℝ) (hq : q ∈ s n) : q ∈ I := by
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hq
    exact (TopologicalSpace.denseSeq I m).property
  let W (n : ℕ) := ⋃ q ∈ s n, D q
  have C : U ⊆ ⋃ n, W n := by
    intro ω e
    obtain ⟨t,ht,E⟩ := hit ω e
    obtain ⟨m,M⟩ := (TopologicalSpace.denseRange_denseSeq I).exists_mem_open
      (show IsOpen (Subtype.val ⁻¹' {r | ω ∈ D r} : Set I) from
        (op ω).preimage continuous_subtype_val)
      ⟨⟨t,ht⟩,E⟩
    exact mem_iUnion.mpr ⟨m+1,mem_iUnion₂.mpr
      ⟨T m,Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr (Nat.lt_succ_self _),rfl⟩,M⟩⟩
  have mono : Monotone W := by
    intro m n h ω E
    obtain ⟨q,hq,e⟩ := mem_iUnion₂.mp E
    exact mem_iUnion₂.mpr ⟨q,Finset.image_mono T (Finset.range_mono h) hq,e⟩
  have L : Tendsto (fun n => μ.real (W n)) atTop (𝓝 (μ.real (⋃ n, W n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) mono)
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (measureReal_mono C)
    (by norm_num : (0:ℝ) ≤ 2)) δp.le).trans ?_
  exact le_of_tendsto ((L.div_const _).const_mul _) (Eventually.of_forall fun n =>
    finite_occupation μ δp δl (s n) (B n) md my (stay _ (B n)) an hp hb heat)

end Rayleigh
end KiwiLean.S0003
