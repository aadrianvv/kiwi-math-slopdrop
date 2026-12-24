import KiwiLean.R007.EndCapRawLaw
import KiwiLean.R007.GaussianExportSquare
import KiwiLean.R007.LocalWeightedHolder
import KiwiLean.R007.EndCapRawBudget
/-! Both compact raw ends together have a uniformly L²-dominated marginal
under survival, even if the barrier and the test depend on horizon.
This yields uniform absolute continuity of the joint cap law; no mixing
or exact discrete lattice assertion is embedded in this theorem. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped NNReal ENNReal RealInnerProductSpace
theorem endcap_moments_of_density {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (n:ℕ)
    (price:∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀ {T:ℝ},1≤T→∀{ι κ:Type} [Countable ι]
    (t k:ι→ℝ) (u:κ→Driving), (∀i,t i∈Icc 0 T)→(∀i,0≤k i)→(∀i,sheetSupported (capSupport T n) (u i))→
    let L:=sheetRead J (capArgs T n u)
    let A:={w|∀i,J (interior T (t i)) w≤k i}
    ∀S:Set ((κ⊕Bool)→ℝ),MeasurableSet S→ P ((L ⁻¹' S)∩A) ≤
      (∫⁻x in S, ENNReal.ofReal (B*(1+2*exp (n/2:ℝ)*(2+|x (.inr false)|+|x (.inr true)|))^α) ∂P.map L)*P A) :
    ∃ K:ℝ≥0∞,K≠⊤ ∧ ∀ {T:ℝ},1≤T→∀{ι κ:Type} [Countable ι]
    (t k:ι→ℝ) (u:κ→Driving), (∀i,t i∈Icc 0 T)→(∀i,0≤k i)→(∀i,sheetSupported (capSupport T n) (u i))→
    let L:=sheetRead J (capArgs T n u)
    let A:={w|∀i,J (interior T (t i)) w≤k i}
    ∀F:((κ⊕Bool)→ℝ)→ℝ≥0∞,Measurable F →
      (∫⁻x,F x ∂(P.restrict A).map L) ≤ P A*K*((∫⁻x,F x^(2:ℝ) ∂P.map L)^(1/(2:ℝ))) := by
  obtain ⟨B,α,bp,ap,G⟩:=price
  let c:=2*exp (n/2:ℝ)
  let H:=exportSquareBound B α c
  refine ⟨H^(1/(2:ℝ)), ENNReal.rpow_ne_top_of_nonneg (by norm_num) (exportSquareBound_finite B α c), ?_⟩
  intro T hT ι κ _ t k u ht hk hu L A F mf
  let w:=fun x:((κ⊕Bool)→ℝ)=>ENNReal.ofReal (B*(1+c*(2+|x (.inr false)|+|x (.inr true)|))^α)
  have ml:Measurable L:=Measurable.of_eval (fun _=>eval_meas J _)
  have mw:Measurable w:=by unfold w;fun_prop
  have E(z:Driving) (h:⟪z,z⟫≤1/2):((‖z‖₊^2:ℝ≥0):ℝ)≤1/2:=by
    simpa only [NNReal.coe_pow,coe_nnnorm,real_inner_self_eq_norm_sq] using h
  have env:(∫⁻x,w x^(2:ℝ) ∂P.map L) ≤H:=by
    rw [lintegral_map (mw.pow_const _) ml]
    let U:=packetLoad 0 n n;let V:=packetLoad (T-n) T (T-n)
    exact gaussian_export_square (eval_meas J U) (eval_meas J V) (law U) (law V)
      (E U (packet_boundary_energy 0 n).2) (E V (packet_boundary_energy (T-n) T).1)
      bp ap (by dsimp [c];positivity)
  have dom (s:Set ((κ⊕Bool)→ℝ)) (m:MeasurableSet s):
      ((P.restrict A).map L) s≤(∫⁻x in s,w x ∂P.map L)*P A:=by
    rw [Measure.map_apply ml m,Measure.restrict_apply (ml m)]
    exact G hT t k u ht hk hu s m
  have lower:=local_weighted_holder (μ:=P.map L) (ν:=(P.restrict A).map L) (P A) mw mf dom
  exact lower.trans (mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow env (by norm_num)) _) _)
#print axioms endcap_moments_of_density
end KiwiLean.R007.Gaussian
