import KiwiLean.R007.CausalRealization
import KiwiLean.R007.InnovationPositive
import KiwiLean.P4a.JointLikelihood
import KiwiLean.P4a.PairDensity
import KiwiLean.P4a.StateProjection

/-! The two real, standardized endpoint states have a strictly positive
Hilbert--Schmidt likelihood with respect to the independent product law.
The nonnormal Jordan propagator is allowed: the joint determinant,
rather than a reversibility claim, gives its exact second moment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory ProbabilityTheory Filter Real Matrix KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
abbrev State:=Fin 2→ℝ
def readout (z:State):ℝ:=z 0

theorem finiteLikelihood {ι:Type}[Fintype ι][DecidableEq ι] {A:Matrix ι ι ℝ}
    (h:(joint A).PosDef) : EquivalentL2 (Finite.base (ι⊕ι)) (Finite.law (joint A)) := by
  let S:=joint A
  refine ⟨Finite.ratio S,(Finite.ratio_continuous _).measurable,?_,Eventually.of_forall (fun _=>exp_pos _),Finite.law_withDensity h⟩
  apply (memLp_two_iff_integrable_sq (Finite.ratio_continuous _).aestronglyMeasurable).mpr
  refine ⟨((Finite.ratio_continuous S).pow 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _=>sq_nonneg _))]
  have E (x:ι⊕ι→ℝ) : ENNReal.ofReal ((Finite.ratio S x)^2)=(Finite.likelihood S x)^2:=by
    exact ENNReal.ofReal_pow (exp_pos _).le _
  simp_rw [E]
  rw [Finite.joint_l2 h]
  exact ENNReal.ofReal_lt_top

theorem propagator_zero : propagator 0=1 := by
  ext i j;fin_cases i <;> fin_cases j <;> norm_num [propagator,Matrix.one_apply]

variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
    {J:KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
include law

theorem hidden_marginal (s:ℝ):HasLaw (state J hidden s) (noise (Fin 2)) P := by
  apply state_law law _ _
  apply orthonormal_iff_ite.mpr
  intro i j
  simpa only [add_zero,propagator_zero,Matrix.one_apply] using hidden_corr s (t:=0) le_rfl i j

theorem hidden_joint (s:ℝ) {t:ℝ}(ht:0<t):
    HasLaw (fun ω=>Sum.elim (state J hidden s ω) (state J hidden (s+t) ω))
      (Finite.law (joint (propagator t))) P := by
  apply endpoints_law law _ _ ht.le (endpoints_posDef ht).posSemidef
  · intro i j
    rw [←propagator_zero]
    exact physical_cross i j 0
  · exact fun i j=>physical_cross i j t

theorem real_endpoint_likelihood (s:ℝ) {t:ℝ} (ht:0<t):
    EquivalentL2 ((noise (Fin 2)).prod (noise (Fin 2)))
      (P.map (fun ω=>(state J hidden s ω,state J hidden (s+t) ω))) := by
  let e:=MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2=>ℝ)
  have he:MeasurePreserving e (Finite.base (Fin 2⊕Fin 2)) ((noise (Fin 2)).prod (noise (Fin 2))) :=by
    unfold Finite.base noise
    rw [Measure.infinitePi_eq_pi]
    exact measurePreserving_sumPiEquivProdPi _
  have K:=(finiteLikelihood (endpoints_posDef ht)).transport e he
  have E: (Finite.law (joint (propagator t))).map e =
      P.map (fun ω=>(state J hidden s ω,state J hidden (s+t) ω)) := by
    rw [←(hidden_joint law s ht).map_eq,AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      (hidden_joint law s ht).aemeasurable]
    rfl
  rwa [E] at K

#print axioms finiteLikelihood
#print axioms hidden_marginal
#print axioms hidden_joint
#print axioms real_endpoint_likelihood
end KiwiLean.R007.Gaussian
