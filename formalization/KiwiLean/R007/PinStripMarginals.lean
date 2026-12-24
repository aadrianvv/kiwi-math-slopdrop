import KiwiLean.R007.PinReadouts
/-! Each exit strip has at most its unconditioned one-dimensional Gaussian mass, even after imposing the negative-state condition. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped NNReal ENNReal RealInnerProductSpace Topology
private theorem strip_marginal {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {q : KiwiLean.P4a.Driving} {X : State → ℝ} (mX : Measurable X)
    (hq : ⟪q,q⟫=(1/2:ℝ)) (H : ⇑(J q)=ᵐ[P] fun w => X (state J hidden 0 w)) :
    HasLaw X (gaussianReal 0 (1/2)) (noise (Fin 2)) := by
  have n : ‖q‖₊^2=(1/2:ℝ≥0) := by
    apply NNReal.coe_injective
    simpa only [NNReal.coe_pow,coe_nnnorm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,real_inner_self_eq_norm_sq] using hq
  have L := (law q).congr H.symm
  rw [n] at L
  refine ⟨mX.aemeasurable,?_⟩
  rw [←(hidden_marginal law 0).map_eq,Measure.map_map mX (state_meas J hidden 0)]
  exact L.map_eq

theorem pin_strip_marginals {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    HasLaw leftRead (gaussianReal 0 (1/2)) (noise (Fin 2)) ∧
    HasLaw rightRead (gaussianReal 0 (1/2)) (noise (Fin 2)) :=
  ⟨strip_marginal law (by unfold leftRead;fun_prop) (left_pin_norm_sq 0) (lpin_ae J 0),
   strip_marginal law (by unfold rightRead;fun_prop) (right_pin_norm_sq 0) (rpin_ae J 0)⟩

theorem restricted_strip_le {X : State → ℝ} (mX : Measurable X)
    (l : HasLaw X (gaussianReal 0 (1/2)) (noise (Fin 2))) (e : ℝ) :
    ((noise (Fin 2)).restrict ({z : State | z 0 < 0})).real (X ⁻¹' Icc 0 e)≤(gaussianReal 0 (1/2)).real (Icc 0 e) := by
  rw [measureReal_restrict_apply (mX measurableSet_Icc)]
  exact (measureReal_mono inter_subset_left (measure_ne_top (noise (Fin 2)) _)).trans_eq (l.measureReal_eq measurableSet_Icc)
#print axioms pin_strip_marginals
#print axioms restricted_strip_le
end KiwiLean.R007.Gaussian
