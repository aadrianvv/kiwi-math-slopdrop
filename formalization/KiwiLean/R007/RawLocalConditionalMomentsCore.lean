import KiwiLean.R007.PacketReplacementEnvelope
import KiwiLean.R007.GaussianExportSquare
import KiwiLean.R007.LocalWeightedHolder
import KiwiLean.R007.RawPacketBudget
/-! Genuine finite-reference local-moment domination under an arbitrary
nonnegative monitored barrier. The constant is independent of the window,
the observation grid, the barrier and all additional raw packet probes.
Since F is arbitrary, applying the bound to a p-th power gives the desired
conditional p-th moment in terms of an unconditional 2p-th moment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped NNReal ENNReal RealInnerProductSpace

theorem raw_moments_of_density {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (price:∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀{T a b:ℝ},1≤T → 0≤a → a≤b → b≤T → b≤a+1 →
    ∀{ι κ:Type} [Countable ι] (t k:ι→ℝ) (u:κ→Driving), (∀i,t i∈Icc 0 T) → (∀i,0≤k i) →
    (∀i,sheetSupported (Ioc a b) (u i)) →
    let L:=sheetRead J (packetArgs t u a b)
    let A:= {w|∀i,J (interior T (t i)) w≤k i}
    ∀ S:Set ((κ⊕(ι⊕Bool))→ℝ),MeasurableSet S →
      P ((L ⁻¹' S) ∩ A) ≤ (∫⁻x in S,ENNReal.ofReal (B*(1+exp (1/2)*packetRadius x)^α) ∂P.map L)*P A) :
    ∃ K:ℝ≥0∞, K≠⊤ ∧ ∀{T a b:ℝ},1≤T → 0≤a → a≤b → b≤T → b≤a+1 →
    ∀{ι κ:Type} [Countable ι] (t k:ι→ℝ) (u:κ→Driving), (∀i,t i∈Icc 0 T) → (∀i,0≤k i) →
    (∀i,sheetSupported (Ioc a b) (u i)) →
    let L:=sheetRead J (packetArgs t u a b)
    let A:= {w|∀i,J (interior T (t i)) w≤k i}
    ∀F:((κ⊕(ι⊕Bool))→ℝ)→ℝ≥0∞,Measurable F →
      (∫⁻x,F x ∂(P.restrict A).map L) ≤ P A*K*((∫⁻x,F x^(2:ℝ) ∂P.map L)^(1/(2:ℝ))) := by
  obtain ⟨B,α,bp,ap,G⟩:=price
  let c:=exp (1/2)
  let H:=exportSquareBound B α c
  refine ⟨H^(1/(2:ℝ)), ENNReal.rpow_ne_top_of_nonneg (by norm_num) (exportSquareBound_finite ..), ?_⟩
  intro T a b hT ha hab hb width ι κ _ t k u ht hk hu L A F mf
  let w:=fun x:((κ⊕(ι⊕Bool))→ℝ)=>ENNReal.ofReal (B*(1+c*packetRadius x)^α)
  have ml:Measurable L:=Measurable.of_eval (fun _=>eval_meas J _)
  have mw:Measurable w:=by unfold w packetRadius;fun_prop
  have E(z:Driving) (h:⟪z,z⟫≤1/2):((‖z‖₊^2:ℝ≥0):ℝ)≤1/2:=by
    simpa only [NNReal.coe_pow,coe_nnnorm,real_inner_self_eq_norm_sq] using h
  have env:(∫⁻x,w x^(2:ℝ) ∂P.map L) ≤H:=by
    rw [lintegral_map (mw.pow_const _) ml]
    let U:=packetLoad a b a;let V:=packetLoad a b b
    have H0:=gaussian_export_square (eval_meas J U) (eval_meas J V) (law U) (law V)
      (E U (packet_boundary_energy a b).1) (E V (packet_boundary_energy a b).2) bp ap (exp_pos (1/2:ℝ)).le
    simpa only [w,L,sheetRead,packetArgs,packetRadius,Sum.elim_inr,if_neg (by decide : ¬ false=true),ite_true,U,V,H,c,
      add_comm (|J (packetLoad a b a) _|+|J (packetLoad a b b) _|) 2,add_assoc] using H0
  have dom (s:Set ((κ⊕(ι⊕Bool))→ℝ)) (m:MeasurableSet s):
      ((P.restrict A).map L) s≤(∫⁻x in s,w x ∂P.map L)*P A:=by
    rw [Measure.map_apply ml m,Measure.restrict_apply (ml m)]
    exact G hT ha hab hb width t k u ht hk hu s m
  have lower:=local_weighted_holder (μ:=P.map L) (ν:=(P.restrict A).map L) (P A) mw mf dom
  exact lower.trans (mul_le_mul_right' (mul_le_mul_left' (ENNReal.rpow_le_rpow env (by norm_num)) _) _)
#print axioms raw_moments_of_density
end KiwiLean.R007.Gaussian
