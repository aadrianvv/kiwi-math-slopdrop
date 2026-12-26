import KiwiLean.R007.EndCapRawMoments
import KiwiLean.R007.DecodedRareTail
import KiwiLean.R007.RawPacketBudget
/-! Genuine stability for moving white-noise probes at both ends of a
surviving finite horizon. The price is proportional to the rare mass,
not a bound in unconditioned probability. The cap length is fixed;
the cutoff, horizon, barriers and finitely many test loads may all move. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.P4a
open scoped ENNReal RealInnerProductSpace ProbabilityTheory

theorem retained_joint_cap_event {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (n:ℕ):∃C:ℝ,0≤C ∧ ∀{T:ℝ}{ι κ:Type}[Countable ι](t k:ι→ℝ)(u:κ→Driving),
    1≤T→(∀i,t i∈Icc 0 T)→(∀i,0≤k i)→(∀i,sheetSupported (capSupport T n) (u i))→
    ∀S:Set (κ→ℝ),MeasurableSet S→let A:={z|∀i,J (interior T (t i)) z≤k i}
    let E:={z|(fun i=>J (u i) z)∈S}
    (P.restrict A).real E≤P.real A*C*sqrt (P.real E):=by
  obtain ⟨K,kf,B⟩:=actual_endcap_raw_moments law n
  refine ⟨K.toReal,ENNReal.toReal_nonneg,?_⟩
  intro T ι κ _ t k u T₁ times levels supp S ms A E
  let L:=sheetRead J (capArgs T n u)
  let Y:=fun (x:(κ⊕Bool)→ℝ)(i:κ)=>x (.inl i)
  have lm:Measurable L:=Measurable.of_eval (fun _=>eval_meas J _)
  have ym:Measurable Y:=Measurable.of_eval (fun i:κ=>measurable_pi_apply (X:=fun _:κ⊕Bool=>ℝ) (Sum.inl i))
  have D:PacketL2Bill ((P.restrict A).map L) (P.map L) (P A*K):=B T₁ t k u times levels supp
  have H:=packet_bill_event (ENNReal.mul_ne_top (measure_ne_top P _) kf) D (Y ⁻¹' S) (ym ms)
  change (((P.restrict A).map L) (Y ⁻¹' S)).toReal≤_ *((P.map L (Y ⁻¹' S)).toReal).sqrt at H
  rw [Measure.map_apply lm (ym ms),Measure.map_apply lm (ym ms),ENNReal.toReal_mul] at H
  exact H

theorem white_energy_tail {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (u:Driving){x:ℝ}(xp:0<x):P.real {w|x≤|J u w|}≤‖u‖^2/x^2:=by
  have v:Var[J u;P]=⟪u,u⟫:=(covariance_self (eval_meas J u).aemeasurable).symm.trans (eval_cov law u u)
  have H:=meas_ge_le_variance_div_sq (μ:=P) (Lp.memLp (J u)) xp
  rw [eval_mean law] at H
  simp only [sub_zero] at H
  have A:=ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),v,real_inner_self_eq_norm_sq] at A
  exact A

theorem genuine_cap_stencil_stability {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (n:ℕ):∃C:ℝ,0≤C ∧ ∀{T:ℝ}{ι κ:Type}[Countable ι][Fintype κ](t k:ι→ℝ)(u:κ→Driving),
    1≤T→(∀i,t i∈Icc 0 T)→(∀i,0≤k i)→(∀i,sheetSupported (capSupport T n) (u i))→
    ∀{δ:ℝ},0<δ→let A:={z|∀i,J (interior T (t i)) z≤k i}
    (P.restrict A).real {w|∃i,δ≤|J (u i) w|}≤P.real A*C*sqrt (∑i,‖u i‖^2)/δ:=by
  obtain ⟨C,c0,S⟩:=retained_joint_cap_event law n
  refine ⟨C,c0,?_⟩;intro T ι κ _ _ t k u T₁ times levels supp δ δp A
  let E:=fun i:κ=>{w|δ≤|J (u i) w|}
  let F:Set (κ→ℝ):={x|∃i,δ≤|x i|}
  have fm:MeasurableSet F:=by
    simp only [F,ofPred_exists];exact MeasurableSet.iUnion (fun i=>measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_pi_apply (X:=fun _:κ=>ℝ) i)))
  have B:=S t k u T₁ times levels supp F fm
  have U:P.real (⋃i,E i)≤(∑i,‖u i‖^2)/δ^2:=by
    apply (measureReal_iUnion_fintype_le E).trans
    rw [Finset.sum_div];exact sum_le_sum (fun i _=>white_energy_tail law (u i) δp)
  change (P.restrict A).real {w|∃i,δ≤|J (u i) w|}≤P.real A*C*sqrt (P.real {w|∃i,δ≤|J (u i) w|}) at B
  rw [show ({w|∃i,δ≤|J (u i) w|}:Set Ω)=⋃i,E i from by ext w;simp [E]] at B ⊢
  refine B.trans ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt U) (mul_nonneg measureReal_nonneg c0)).trans_eq ?_)
  rw [sqrt_div (sum_nonneg (fun _ _=>sq_nonneg _)),sqrt_sq δp.le];ring
#print axioms genuine_cap_stencil_stability
end KiwiLean.R007.Gaussian
