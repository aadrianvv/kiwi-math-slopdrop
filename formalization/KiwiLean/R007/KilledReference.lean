import KiwiLean.R007.InvisibleSteering
import KiwiLean.R007.FiniteEndpointLaw
import KiwiLean.R007.ContinuousReference
import KiwiLean.P4a.WindowGrid
import KiwiLean.P4a.ShiftKilling
/-! Dense monitoring of the actual repeated-pole filter. The killed endpoint
law is equivalent to independent Gaussian endpoints on the full negative
half-spaces, with a square-integrable density, at every strictly positive
duration. In particular no positive-improvement or bridge assumption is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped NNReal ENNReal RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
include law
omit [IsProbabilityMeasure P] in
theorem hidden_continuous :
    ∃ B : ℝ → Ω → ℝ, (∀ t, Measurable (B t)) ∧ (∀ ω, Continuous (fun t => B t ω)) ∧
      ∀ t, ⇑(J ((hidden 0).load t)) =ᵐ[P] B t := by
  let v := fun t => (hidden 0).load t
  exact continuous_version (fun t => eval_meas J (v t)) (eval_process law v)
    (fun t => eval_mean law (v t)) (fun s t => (eval_inner J (v s) (v t)).trans (hidden_position s t))
omit [IsProbabilityMeasure P] in
theorem hidden_output_nonzero (s : ℝ) : ∀ᵐ ω ∂P, J ((hidden 0).load s) ω ≠ 0 := by
  have E : ⟪(hidden 0).load s,(hidden 0).load s⟫ = 1 := by
    simpa [covariance] using hidden_position s s
  have N : ‖(hidden 0).load s‖₊^2 = (1:ℝ≥0) := by
    apply NNReal.coe_injective
    simpa only [NNReal.coe_pow,coe_nnnorm,NNReal.coe_one,←real_inner_self_eq_norm_sq] using E
  have H := law ((hidden 0).load s)
  apply ae_of_ae_map H.aemeasurable (p := fun y => y ≠ 0)
  rw [H.map_eq,N]
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [ae_iff]
  simp
theorem hidden_killed (s : ℝ) {t : ℝ} (ht : 0 < t) :
    let Z := state J hidden
    let ν := (noise (Fin 2)).restrict (negative readout)
    EquivalentL2 (ν.prod ν) ((P.restrict (window Z readout (grid t) s)).map
      (fun ω => (Z s ω,Z (s+t) ω))) := by
  let Z := state J hidden
  let X := fun (ω : Ω) (i : ℚ) => J ((hidden 0).load (s+grid t i)) ω
  let z := fun ω => (Z s ω,Z (s+t) ω)
  have Xm : Measurable X := Measurable.of_eval fun i => eval_meas J _
  have zm : Measurable z := (state_meas J hidden _).prodMk (state_meas J hidden _)
  have rm : Measurable readout := measurable_pi_apply (0 : Fin 2)
  obtain ⟨B,hB,cB,eB⟩ := hidden_continuous law
  have reg : WindowRegular P (grid t) X := by
    intro A _ hA
    filter_upwards [ae_all_iff.mpr (fun i : ℚ => eB (s+grid t i))] with ω eq
    change (fun i => J ((hidden 0).load (s+grid t i)) ω) ∈ A
    simp_rw [eq]
    exact hA (fun x => B (s+x) ω) ((cB ω).comp (continuous_const.add continuous_id))
  obtain ⟨j,hj⟩ := grid_end t
  obtain ⟨b,hb,hb0,hbt,hx⟩ := causal_dip ht s
  let u := Sum.elim (fun i : Fin 2 => (hidden i).load s)
    (fun i : Fin 2 => (hidden i).load (s+t))
  let v := fun i : ℚ => (hidden 0).load (s+grid t i)
  let R := fun y : (Fin 2 ⊕ Fin 2 → ℝ) => (y ∘ Sum.inl,y ∘ Sum.inr)
  have hR : Measurable R := (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i : Fin 2 ⊕ Fin 2)).prodMk
    (Measurable.of_eval fun i => measurable_pi_apply (Sum.inr i : Fin 2 ⊕ Fin 2))
  have hu : ∀ k, ⟪u k,b⟫ = 0 := by
    rintro (k|k)
    · exact hb0 k
    · exact hbt k
  change EquivalentL2 _ ((P.restrict (survive X)).map z)
  refine killed_shift Xm zm (real_endpoint_likelihood law s ht) reg hb (grid_mem ht.le)
    (grid_zero ht.le) hj rm ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun w => by simp [X,z,Z,grid_zero ht.le,readout,state]
  · exact Eventually.of_forall fun w => by simp [X,z,Z,hj,readout,state]
  · simpa only [X,grid_zero ht.le,add_zero] using hidden_output_nonzero law s
  · simpa only [X,hj] using hidden_output_nonzero law (s+t)
  intro m
  exact keep_ac law u v hR hu (fun i => hx _ (grid_mem ht.le i)) m

#print axioms hidden_continuous
#print axioms hidden_killed
end KiwiLean.R007.Gaussian
