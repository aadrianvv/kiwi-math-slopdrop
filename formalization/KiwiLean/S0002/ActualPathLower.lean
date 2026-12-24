import KiwiLean.S0002.GaugeMetric
import KiwiLean.S0002.RectifiableLoop
import KiwiLean.S0002.PhysicalMetricLength

/-! Transfer an induced-length bound on all constant-round-speed paths to
ALL continuous rectifiable antipodal paths on the genuine norm sphere. -/
namespace KiwiLean.S0002.Arclength
noncomputable section
open Real Set MeasureTheory NormedSpace
open _root_.KiwiLean.S0002.Pullback GaugeMetric
open scoped NNReal ENNReal Interval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem actual_doubled_path_lower (N : AddGroupNorm E) (F : E→ℝ) (ε : ℝ)
    (hF : ContDiff ℝ 1 F) (even : ∀ x,F (-x)=F x) (eqN : ∀ x,N x=Pullback.gauge F ε x)
    (hom : ∀ r : ℝ,0<r →∀ x : E,N (r • x)=r*N x) (nc : Continuous (N : E→ℝ))
    {κ : ℝ≥0} (low : ∀ x : E,‖x‖≤κ*N x) {r : ℝ} (hr : 0<r)
    (rad : ∀ x : E,N x=1 → r≤‖x‖)
    (inverse : ∀ x : E,N x=1 → radial F ε (normalize x)=x)
    {lower : ℝ} (bound : ∀ c : RoundSpeedLoop E,lower ≤ inducedLength F ε c)
    {a b : ℝ} (hab : a≤b) (w : ℝ→Space N) (wc : ContinuousOn w (Icc a b))
    (wb : BoundedVariationOn w (Icc a b))
    (wu : ∀t∈Icc a b,N (toRound N (w t))=1) (wa : w b= -w a) :
    lower≤2*(eVariationOn w (Icc a b)).toReal := by
  let u := fun t ↦ normalize (toRound N (w t))
  obtain ⟨uc,ub,uu⟩ := round_projection low hr rad wc wb wu
  have ua : u b= -u a := by
    change normalize (toRound N (w b)) = -normalize (toRound N (w a))
    rw [wa,show toRound N (-w a)= -toRound N (w a) by rfl,normalize_neg]
  obtain ⟨c,H⟩ := rectifiable_loop (Y:=Space N) hab u uc ub uu ua
  let P := toPhysical N ∘ radial F ε
  have Pe : ∀ x y : E,edist (P (-x)) (P (-y))=edist (P x) (P y) := by
    intro x y
    have E (z : E) : P (-z)= -P z := by
      change toPhysical N (radial F ε (-z))= -toPhysical N (radial F ε z)
      simp [radial,even,smul_neg,toPhysical];rfl
    rw [E,E,edist_dist,edist_dist,dist_neg_neg]
  have Puw : EqOn (P ∘ u) w (Icc a b) := by
    intro t ht
    change toPhysical N (radial F ε (normalize (toRound N (w t))))=w t
    rw [inverse _ (wu t ht),toPhysical_toRound]
  have V := H P Pe
  rw [eVariationOn.congr Puw] at V
  have V0 : eVariationOn (P ∘ c.curve) (Icc 0 (2*π))≠⊤ := by
    rw [V]; exact ENNReal.mul_ne_top (by norm_num) wb
  have bv : BoundedVariationOn (toPhysical N ∘ (fun t ↦ radial F ε (c.curve t))) (Icc 0 (2*π)) := V0
  let v := fun t ↦ radial F ε (c.curve t)
  have dv : ∀ᵐ t ∂volume.restrict (Ioc 0 (2*π)),DifferentiableAt ℝ v t := by
    filter_upwards [c.speed_ae] with t ht
    have nz : deriv c.curve t≠0 := by intro h; rw [h,norm_zero] at ht; exact c.pos.ne ht
    exact (((((hF.differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt _ (differentiableAt_of_deriv_ne_zero nz).hasDerivAt).const_mul ε).exp.smul (differentiableAt_of_deriv_ne_zero nz).hasDerivAt).differentiableAt
  have B := physical_variation_ge_integral (P:=toPhysical N) (by positivity : 0≤2*π) nc (fun _ => apply_nonneg _ _) hom (physical_dist N) dv bv
  have B' : inducedLength F ε c ≤ (eVariationOn (P ∘ c.curve) (Icc 0 (2*π))).toReal := by
    have E : toPhysical N ∘ v=P ∘ c.curve := rfl
    rw [E] at B
    have I : (∫ t in (0:ℝ)..2*π,N (deriv v t))=inducedLength F ε c := by
      unfold inducedLength
      apply intervalIntegral.integral_congr
      intro t _
      exact eqN (deriv v t)
    exact I ▸ B
  rw [V,ENNReal.toReal_mul,ENNReal.toReal_ofNat] at B'
  exact (bound c).trans B'

#print axioms actual_doubled_path_lower
end
end KiwiLean.S0002.Arclength
