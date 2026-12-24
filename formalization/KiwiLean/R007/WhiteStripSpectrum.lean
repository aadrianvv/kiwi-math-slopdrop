import KiwiLean.R007.PinStripBudget
import KiwiLean.R007.PinStripMarginals
import KiwiLean.R007.PinEvents
import KiwiLean.R007.ExteriorBoxMass
import KiwiLean.R007.EndpointRectanglePair
import KiwiLean.P4a.ShiftKilling
/-! An error bound simultaneous in both the actual Gaussian window length
and a positive endpoint-strip width. The surviving probability is literal;
the remaining parameters specify the real killed semigroup, not simulation
or a Brownian endpoint-density guess. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace Topology

theorem white_strip_spectrum {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {I : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
    (law : ∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q) :
    let Z := state I hidden
    let ν := (noise (Fin 2)).restrict (negative readout)
    ∀ {S : ℝ → Perron.Op ν} {K : ℝ → State × State → ℝ} {θ δ C : ℝ} {f g : Perron.V ν},
      Perron.Asymptotic S θ δ C f g →
      (∀ t>0,KernelAction ν (K t) (S t)) →
      (∀ t>0,(Q.restrict (window Z readout (grid t) 0)).map (fun w => (Z 0 w,Z t w)) =
        (ν.prod ν).withDensity (fun p => ENNReal.ofReal (K t p))) →
      ∃ b : ℝ → ℝ, ∀ e>0,∀ t>0,
        |exp (θ*t)*P.real (freeGrid J t ∩ whiteBox J t 0 e)/independentPinMass 0 e-b e| ≤
          C*exp (-δ*t)/(gaussianReal 0 (1/2)).real (Icc 0 e) := by
  intro Z ν S K θ δ C f g h hk hl
  have lm : Measurable leftRead := by unfold leftRead;fun_prop
  have rm : Measurable rightRead := by unfold rightRead;fun_prop
  let L := fun e : ℝ => endpointIndicator ν (lm (measurableSet_Icc (a:=0) (b:=e)))
  let R := fun e : ℝ => endpointIndicator ν (rm (measurableSet_Icc (a:=0) (b:=e)))
  let p := fun e : ℝ => (gaussianReal 0 (1/2)).real (Icc 0 e)
  obtain ⟨lx,rx⟩ := pin_strip_marginals law'
  refine ⟨fun e => (⟪g,R e⟫*⟪L e,f⟫)/(p e)^2,?_⟩
  intro e he t ht
  have pos : 0 < p e := by
    have H : 0<(p e)^2 := independentPinMass_pos he
    have nn : 0≤p e := ENNReal.toReal_nonneg
    exact lt_of_le_of_ne nn (fun z => by rw [←z,zero_pow (by decide : (2:ℕ)≠0)] at H;exact (lt_irrefl _ H))
  have ln : ‖L e‖^2≤p e := (endpoint_strip_norm _).trans_le (restricted_strip_le lm lx e)
  have rn : ‖R e‖^2≤p e := (endpoint_strip_norm _).trans_le (restricted_strip_le rm rx e)
  have prob : ⟪L e,Perron.rescaled S θ t (R e)⟫ =
      exp (θ*t)*P.real (freeGrid J t ∩ whiteBox J t 0 e) := by
    change ⟪L e, exp (θ*t) • S t (R e)⟫ = _
    rw [real_inner_smul_right]
    refine congrArg (fun x : ℝ => exp (θ*t)*x) ?_
    exact (endpointRectangle_pair (hk t ht) (state_meas I hidden 0)
      (state_meas I hidden t) (hl t ht) (lm measurableSet_Icc) (rm measurableSet_Icc)).trans
      (equal_rectangle law law' ht.le 0 e).symm
  have H := perron_strip_price h ht pos ln rn
  rw [prob,sub_div] at H
  exact H
#print axioms white_strip_spectrum
end KiwiLean.R007.Gaussian
