import KiwiLean.P4a.CausalState

/-! Projecting the independent reference state pair gives the same
coordinate order as the actual two-time law. -/
namespace KiwiLean.P4a
open MeasureTheory ProbabilityTheory Matrix Isonormal
open scoped RealInnerProductSpace
noncomputable section

variable {ι κ Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem base_projection [Fintype κ] {e : κ → ι} (he : Function.Injective e) :
    HasLaw (fun p : (ι → ℝ) × (ι → ℝ) ↦ Sum.elim (p.1 ∘ e) (p.2 ∘ e))
      (Finite.base (κ ⊕ κ)) ((noise ι).prod (noise ι)) := by
  let f := fun ω : ι → ℝ ↦ fun i ↦ ω (e i)
  have h : MeasurePreserving f (noise ι) (Finite.base κ) := by
    refine ⟨Measurable.of_eval (fun i ↦ measurable_pi_apply (e i)),?_⟩
    unfold f noise Finite.base
    rw [Measure.map_infinitePi_infinitePi_of_inj he,Measure.infinitePi_eq_pi]
  have hp : MeasurePreserving (Prod.map f f) ((noise ι).prod (noise ι))
      ((Finite.base κ).prod (Finite.base κ)) := by
    refine ⟨h.measurable.prodMap h.measurable,?_⟩
    rw [← Measure.map_prod_map _ _ h.measurable h.measurable,h.map_eq]
  have hh := (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : κ ⊕ κ ↦ gaussianReal 0 1)).comp hp
  convert hh.hasLaw using 1
  · funext p i
    cases i <;> rfl
  rfl

theorem standard_base [Fintype ι] [DecidableEq ι] :
    Finite.law (1 : Matrix ι ι ℝ) = Finite.base ι := by
  rw [Finite.law,multivariateGaussian_zero_one,← map_pi_eq_stdGaussian,Measure.map_map
    (by fun_prop) (by fun_prop)]
  exact Measure.map_id

theorem state_law (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (u : ι → Causal) (s : ℝ) (hu : Orthonormal ℝ (fun i ↦ (u i).load s)) :
    HasLaw (state J u s) (noise ι) P := by
  classical
  refine ⟨(state_meas J u s).aemeasurable,?_⟩
  apply Eq.symm
  apply (Measure.isProjectiveLimit_infinitePi (fun _ : ι ↦ gaussianReal 0 1)).unique
  intro I
  rw [Measure.map_map (Finset.measurable_restrict I) (state_meas J u s)]
  have he : ∀ i j : I, ⟪(u i).load s,(u j).load s⟫ = (1 : Matrix I I ℝ) i j := by
    intro i j
    rw [one_apply]
    exact orthonormal_iff_ite.mp (hu.comp _ (Subtype.val_injective (p := (· ∈ I)))) i j
  exact (eval_law hJ (fun i : I ↦ (u i).load s) PosDef.one.posSemidef he).map_eq.trans standard_base

#print axioms base_projection
#print axioms state_law
end
end KiwiLean.P4a
