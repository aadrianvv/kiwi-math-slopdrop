import KiwiLean.P4a.SquareUniform

/-! An exhaustive sequence of finite likelihoods with bounded second moments
gives a density of the full probability measure, not just of the cylinders. -/
namespace KiwiLean.P4a
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory
noncomputable section

variable {Ω : Type} [m : MeasurableSpace Ω] {μ ν : Measure Ω}
    {f : ℕ → Ω → ℝ} {C : ℝ} {F : Filtration ℕ m}

theorem filtration_ext [IsFiniteMeasure ν] (hg : (⨆ i, F i) = m)
    (he : ∀ i A, MeasurableSet[F i] A → ν A = μ A) : ν = μ := by
  let G := fun i ↦ {A : Set Ω | MeasurableSet[F i] A}
  have hm : Monotone G := fun _ _ h _ hs ↦ F.mono h _ hs
  have hp : IsPiSystem (⋃ i, G i) := isPiSystem_iUnion_of_monotone G
    (fun i ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (F i)) hm
  refine Measure.ext_of_generateFrom_of_iUnion (⋃ i, G i) (fun _ ↦ univ)
    ((MeasurableSpace.generateFrom_iUnion_measurableSet F).trans hg).symm hp
    (Set.iUnion_const univ) (fun _ ↦ mem_iUnion.mpr ⟨0,MeasurableSet.univ⟩)
    (fun _ ↦ measure_ne_top _ _) ?_
  intro A hA
  obtain ⟨i,hi⟩ := mem_iUnion.mp hA
  exact he i A hi

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem cylinder_limit (hg : (⨆ i, F i) = m) (hm : StronglyAdapted F f)
    (hp : ∀ i x, 0 ≤ f i x)
    (hb : ∀ i, (∫⁻ x, (ENNReal.ofReal (f i x))^2 ∂μ) ≤ ENNReal.ofReal C)
    (he : ∀ i A, MeasurableSet[F i] A → ν A = ∫⁻ x in A, ENNReal.ofReal (f i x) ∂μ) :
    ∃ g : Ω → ℝ, Measurable g ∧ MemLp g 2 μ ∧ (∀ᵐ x ∂μ, 0 ≤ g x) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) ∧
      ν = μ.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  obtain ⟨R,hR⟩ := square_eLp_bound (fun i ↦ ((hm i).mono (F.le i)).measurable) hp hb
  have hu := square_uniform hR
  have hi (i : ℕ) := (hu.memLp i).integrable le_rfl
  have hreal (i : ℕ) (A : Set Ω) (hA : MeasurableSet[F i] A) :
      ∫ x in A, f i x ∂μ = (ν A).toReal := by
    rw [he i A hA,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hp i)) (hi i).restrict.1]
  have hmart : Martingale f F μ := by
    apply martingale_of_setIntegral_eq_succ hm hi
    intro i A hA
    rw [hreal i A hA,hreal (i+1) A (F.mono (Nat.le_succ i) _ hA)]
  have ht := hmart.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hu
  have hl := hmart.submartingale.memLp_limitProcess hR
  have hn : ∀ᵐ x ∂μ, 0 ≤ F.limitProcess f μ x := by
    filter_upwards [ht] with x hx using ge_of_tendsto hx (Eventually.of_forall (fun n ↦ hp n x))
  refine ⟨F.limitProcess f μ,Filtration.stronglyMeasurable_limit_process'.measurable,
    hl,hn,ht,filtration_ext hg ?_⟩
  intro i A hA
  have hgi := hl.integrable (by norm_num)
  have hc := setIntegral_condExp (F.le i) hgi hA
  have hh : ∫ x in A, f i x ∂μ = ∫ x in A, F.limitProcess f μ x ∂μ :=
    (setIntegral_congr_ae (F.le i _ hA)
      ((hmart.ae_eq_condExp_limitProcess hu i).mono (fun _ e _ ↦ e))).trans hc
  rw [withDensity_apply _ (F.le i _ hA),← ofReal_integral_eq_lintegral_ofReal
    hgi.restrict (ae_restrict_of_ae hn),← hh,hreal i A hA,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

#print axioms filtration_ext
#print axioms cylinder_limit
end
end KiwiLean.P4a
