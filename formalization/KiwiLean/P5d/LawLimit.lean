import Mathlib

/-! Two finite-array law facts used for normalized Brownian segments. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

variable {Ω Ω' E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem identical_limits [MetricSpace E] [SecondCountableTopology E] [BorelSpace E]
    {X : ℕ → Ω → E} {Y : ℕ → Ω' → E} {x : Ω → E} {y : Ω' → E}
    (h : ∀ n, IdentDistrib (X n) (Y n) μ ν)
    (hx : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (x ω)))
    (hy : ∀ᵐ ω ∂ν, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (y ω))) :
    IdentDistrib x y μ ν := by
  have ha := (tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (h n).aemeasurable_fst.aestronglyMeasurable) hx).tendstoInDistribution
    (fun n ↦ (h n).aemeasurable_fst)
  have hb := (tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (h n).aemeasurable_snd.aestronglyMeasurable) hy).tendstoInDistribution
    (fun n ↦ (h n).aemeasurable_snd)
  have hc : TendstoInDistribution X atTop y (fun _ ↦ μ) ν := by
    refine ⟨ha.forall_aemeasurable,hb.aemeasurable_limit,hb.tendsto.congr' ?_⟩
    exact Eventually.of_forall (fun n ↦ Subtype.ext (h n).map_eq.symm)
  exact ⟨ha.aemeasurable_limit,hb.aemeasurable_limit,tendstoInDistribution_unique X ha hc⟩

variable {J : Type} [Fintype J] {A : J → Ω → E}

theorem independent_array (I : Type) [Fintype I]
    (ha : ∀ j, Measurable (A j)) (hi : iIndepFun A μ) :
    iIndepFun (fun p : I × J ↦ fun x : I → Ω ↦ A p.2 (x p.1))
      (Measure.pi (fun _ : I ↦ μ)) := by
  let P := Measure.pi (fun _ : I ↦ μ)
  let Z (p : I × J) (x : I → Ω) := A p.2 (x p.1)
  have hm (p : I × J) : Measurable (Z p) := (ha p.2).comp (measurable_pi_apply p.1)
  have hp (p : I × J) : P.map (Z p) = μ.map (A p.2) := by
    change P.map (A p.2 ∘ (fun x : I → Ω ↦ x p.1)) = _
    rw [← Measure.map_map (ha p.2) (measurable_pi_apply p.1)]
    exact congrArg (fun Q : Measure Ω ↦ Q.map (A p.2))
      (measurePreserving_eval (fun _ : I ↦ μ) p.1).map_eq
  change iIndepFun Z P
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun p ↦ (hm p).aemeasurable (μ := P))).mpr
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_pi_iff.mpr hm) (.univ_pi hs)]
  let U (i : I) := ⋂ j, A j ⁻¹' s (i,j)
  have he : (fun x p ↦ Z p x) ⁻¹' Set.univ.pi s = Set.univ.pi U := by
    ext x
    simp [U,Z]
  rw [he,Measure.pi_pi,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hrow : μ (U i) = ∏ j, μ (A j ⁻¹' s (i,j)) :=
    hi.meas_iInter (s := fun j ↦ A j ⁻¹' s (i,j)) (fun j ↦ ⟨s (i,j),hs _,rfl⟩)
  rw [hrow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hp,Measure.map_apply (ha _) (hs _)]

#print axioms identical_limits
#print axioms independent_array
end
end KiwiLean.P5d
