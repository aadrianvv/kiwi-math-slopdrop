import KiwiLean.S0005.CompactDecoder

/-! S0005. A single Borel inverse of the mixed-moment transform
for all compactly supported planar laws. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Set Topology BoundedContinuousFunction Metric
set_option autoImplicit false

abbrev Disk (n : ℕ) := ↥(closedBall (0:ℂ) (n:ℝ))
abbrev PlaneLaw := ProbabilityMeasure ℂ
abbrev Moments := ℕ × ℕ → ℂ

def moments (μ : PlaneLaw) : Moments := fun i =>
  ∫ z : ℂ, radial z ^ i.1 * star (radial z) ^ i.2 ∂(μ : Measure ℂ)

def forget (n : ℕ) (μ : ProbabilityMeasure (Disk n)) : PlaneLaw :=
  μ.map Subtype.val

variable {m n : ℕ}
theorem moment_disk (μ : ProbabilityMeasure (Disk n)) (i : ℕ × ℕ) :
    moments (forget n μ) i =
      ∫ z : Disk n, radial z ^ i.1 * star (radial z) ^ i.2 ∂(μ : Measure (Disk n)) := by
  rw [moments,forget,ProbabilityMeasure.toMeasure_map,integral_map measurable_subtype_coe.aemeasurable]
  apply Continuous.aestronglyMeasurable
  unfold radial
  fun_prop

def coord (n : ℕ) : Disk n →ᵇ ℂ := mkOfCompact ⟨fun z => radial z,by unfold radial; fun_prop⟩

theorem moments_inj (n : ℕ) : Function.Injective (moments ∘ forget n) := by
  intro μ ν e
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_eq_of_monomials (X := coord n) (fun _ _ h => Subtype.ext (radial_inj h))
  intro p q
  exact (moment_disk μ (p,q)).symm.trans ((congrFun e (p,q)).trans (moment_disk ν (p,q)))

theorem moments_cont (n : ℕ) : Continuous (moments ∘ forget n) := by
  apply continuous_pi
  intro i
  simp only [Function.comp_apply,moment_disk]
  rw [continuous_iff_continuousAt]
  intro μ
  have t := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (Filter.tendsto_id (x := 𝓝 μ))
    ((coord n)^i.1 * (star (coord n))^i.2)
  simpa only [ContinuousAt,id_eq,mul_apply,BoundedContinuousFunction.pow_apply,star_apply,coord,
    mkOfCompact_apply,ContinuousMap.coe_mk] using t

theorem range_mono (le : m ≤ n) : range (forget m) ⊆ range (forget n) := by
  rintro _ ⟨μ,rfl⟩
  let f : Disk m → Disk n := Set.inclusion (closedBall_subset_closedBall (by exact_mod_cast le))
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  refine ⟨μ.map f,ProbabilityMeasure.toMeasure_injective ?_⟩
  simp only [forget,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_subtype_coe cf.measurable]
  rfl

theorem plane_decoder :
    ∃ D : Moments → PlaneLaw, @Measurable _ _ _ (borel PlaneLaw) D ∧
      ∀ μ ∈ ⋃ n, range (forget n), D (moments μ) = μ := by
  apply decoder_of_compacts (X := PlaneLaw) (Y := Moments) ⟨Measure.dirac 0,inferInstance⟩
    (fun n => range (forget n)) moments
  · intro i T cl
    have co : Continuous (forget i) := ProbabilityMeasure.continuous_map continuous_subtype_val
    rw [show range (forget i) ∩ T = forget i '' (forget i ⁻¹' T) from
      (image_preimage_eq_range_inter (f := forget i) (t := T)).symm, image_image]
    exact (cl.preimage co).isCompact.image (moments_cont i)
  intro x hx y hy eq
  obtain ⟨m,hm⟩ := mem_iUnion.mp hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hy
  obtain ⟨μ,rfl⟩ := range_mono (le_max_left m n) hm
  obtain ⟨ν,rfl⟩ := range_mono (le_max_right m n) hn
  exact congrArg _ (moments_inj _ eq)

#print axioms plane_decoder
end KiwiLean.S0005
