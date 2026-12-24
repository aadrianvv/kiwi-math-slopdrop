import KiwiLean.R007.FiniteEndpointLaw
import KiwiLean.P4a.FiniteSuper
import KiwiLean.P4a.MovingKernel
/-! For every strictly positive time the exact Gaussian endpoint likelihood
has a moment strictly above two, even though its transition matrix is
nonnormal. This is the smoothing needed to price a moving-barrier block
by a positive power of its actual disagreement probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Matrix KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace Topology Matrix

private theorem dilate_pair {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : (1-A*Aᵀ).PosDef) : ∃ c : ℝ, 1 < c ∧ (joint (c • A)).PosDef := by
  let G := fun c : ℝ => (1:Matrix (Fin 2) (Fin 2) ℝ)-(c • A)*(c • A)ᵀ
  have g : G 1 = 1-A*Aᵀ := by simp [G]
  have cont (i j : Fin 2) : Continuous (fun c => G c i j) := by
    simp only [G,Matrix.sub_apply,Matrix.transpose_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_two]
    fun_prop
  have ht := (cont 0 0).add (cont 1 1)
  have hc := ((cont 0 0).mul (cont 1 1)).sub ((cont 0 1).mul (cont 1 0))
  have hs : ∀ c, G c 1 0 = G c 0 1 := by
    intro c
    simp [G,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,mul_comm]
  have tr : 0 < G 1 0 0 + G 1 1 1 := by rw [g];exact add_pos h.diag_pos h.diag_pos
  have det : 0 < G 1 0 0 * G 1 1 1-G 1 0 1*G 1 1 0 := by
    simpa only [← Matrix.det_fin_two,g] using h.det_pos
  have et : ∀ᶠ c in 𝓝 (1:ℝ), 0 < G c 0 0 + G c 1 1 := ht.continuousAt.eventually (gt_mem_nhds tr)
  have ed : ∀ᶠ c in 𝓝 (1:ℝ), 0 < G c 0 0*G c 1 1 - G c 0 1*G c 1 0 :=
    hc.continuousAt.eventually (gt_mem_nhds det)
  obtain ⟨c,hc',Ht,Hd⟩ := (et.and ed).exists_gt
  refine ⟨c,hc',joint_posDef ?_⟩
  have E : G c = !![G c 0 0,G c 0 1;G c 0 1,G c 1 1] := by
    ext i j;fin_cases i <;> fin_cases j <;> first | rfl | exact hs c
  change (G c).PosDef
  rw [E]
  apply symm_two_pos Ht
  simpa only [pow_two,hs c] using Hd

theorem finite_super_endpoint {A : Matrix (Fin 2) (Fin 2) ℝ} (h : (1-A*Aᵀ).PosDef) :
    SuperDensity (Finite.base (Fin 2⊕Fin 2)) (Finite.law (joint A)) := by
  have hJ := joint_posDef h
  obtain ⟨c,hc,hc'⟩ := dilate_pair h
  let p:=c+1
  have hp : 2 < p := by dsimp [p];linarith
  have h0 : 0 < p := by linarith
  let S := joint A
  have hm := (Finite.ratio_continuous S).measurable
  refine ⟨p,hp,Finite.ratio S,hm,⟨hm.aestronglyMeasurable,?_⟩,Eventually.of_forall (fun _=> exp_pos _),Finite.law_withDensity hJ⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr h0).ne' ENNReal.ofReal_ne_top
    hm.aestronglyMeasurable,ENNReal.toReal_ofReal h0.le]
  simp_rw [Real.enorm_eq_ofReal (exp_pos _).le]
  change ((∫⁻ x, (Finite.likelihood (joint A) x)^(c+1) ∂_)^ _) < ⊤
  rw [Finite.joint_positive_moment hJ hc']
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

theorem real_endpoint_super {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    SuperDensity ((noise (Fin 2)).prod (noise (Fin 2)))
      (P.map (fun ω=>(state J hidden s ω,state J hidden (s+t) ω))) := by
  let e:=MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2=>ℝ)
  have he:MeasurePreserving e (Finite.base (Fin 2⊕Fin 2)) ((noise (Fin 2)).prod (noise (Fin 2))) :=by
    unfold Finite.base noise;rw [Measure.infinitePi_eq_pi];exact measurePreserving_sumPiEquivProdPi _
  have K:=(finite_super_endpoint (innovation_pos ht)).transport e he
  have E: (Finite.law (joint (propagator t))).map e =
      P.map (fun ω=>(state J hidden s ω,state J hidden (s+t) ω)) := by
    rw [←(hidden_joint law s ht).map_eq,AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      (hidden_joint law s ht).aemeasurable]
    rfl
  rwa [E] at K

#print axioms finite_super_endpoint
#print axioms real_endpoint_super
end KiwiLean.R007.Gaussian
