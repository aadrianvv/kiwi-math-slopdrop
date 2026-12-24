import KiwiLean.R404.Dec24JointPhysicalGraphLaw
/-! Retain the full critical coordinate, for a published critical cluster measure functional, while reading the signed coordinate in native charts. Raw possibly-dependent pairs of measurements, taken on the same
random input. A functional compact closure of the finite physical records
turns the published weak joint law into a weak joint law on the two native
records. No a priori native limit or joint coupling of limiting fields. -/
noncomputable section
namespace KiwiLean.R404.PhysicalGraphLaw
open Set Filter MeasureTheory Topology
open scoped ENNReal Topology
variable {A B W I : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
    [MetricSpace B] [MeasurableSpace B] [BorelSpace B] [CompactSpace B] [MeasurableSpace W]
theorem mixed_record_projection (K : Set (A × B))
    (unique : Function.Injective (fun z : closure K => z.val.1))
    (external : I → W → A × A) (native : I → W → B × B)
    (me : ∀ i, Measurable (external i)) (mn : ∀ i, Measurable (native i))
    (physical : ∀ i w, ((external i w).1,(native i w).1) ∈ K ∧
                        ((external i w).2,(native i w).2) ∈ K)
    {l : Filter I} [NeBot l] (p : I → ProbabilityMeasure W) (u : ProbabilityMeasure (A × A))
    (weak : Tendsto (fun i => (p i).map (external i)) l (𝓝 u)) :
    ∃ v : ProbabilityMeasure (A × B), Tendsto (fun i => (p i).map (fun w=>((external i w).1,(native i w).2))) l (𝓝 v) := by
  let F := closure K
  let _ : CompactSpace F := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let obs (i : I) (w : W) : F × F :=
    (⟨((external i w).1,(native i w).1),subset_closure (physical i w).1⟩,
     ⟨((external i w).2,(native i w).2),subset_closure (physical i w).2⟩)
  have mob (i : I) : Measurable (obs i) :=
    (((me i).fst.prodMk (mn i).fst).subtype_mk).prodMk (((me i).snd.prodMk (mn i).snd).subtype_mk)
  let f (z : F × F) := (z.1.val.1,z.2.val.1)
  let g (z : F × F) := (z.1.val.1,z.2.val.2)
  have cf : Continuous f := ((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk
    ((continuous_fst.comp continuous_subtype_val).comp continuous_snd)
  have cg : Continuous g := ((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_subtype_val).comp continuous_snd)
  have j : Function.Injective f := by
    intro x y h
    change (x.1.val.1,x.2.val.1) = (y.1.val.1,y.2.val.1) at h
    exact Prod.ext (unique (Prod.mk.inj h).1) (unique (Prod.mk.inj h).2)
  let a := fun i => (p i).map (obs i)
  have first (i) : (a i).map f = (p i).map (external i) := by
    apply Subtype.ext
    change ((p i : Measure W).map _).map f = (p i : Measure W).map _
    rw [Measure.map_map cf.measurable (mob i)];rfl
  have last (i) : (a i).map g = (p i).map (fun w=>((external i w).1,(native i w).2)) := by
    apply Subtype.ext
    change ((p i : Measure W).map _).map g = (p i : Measure W).map _
    rw [Measure.map_map cg.measurable (mob i)];rfl
  obtain ⟨m,_,hm⟩ := lift_compact_sensing f cf j a u (weak.congr (fun i => (first i).symm))
  exact ⟨m.map g,(ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous a m hm cg).congr last⟩
#print axioms mixed_record_projection
end KiwiLean.R404.PhysicalGraphLaw
