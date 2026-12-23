# S0002 final scope assembly work in progress

No complete rank badge. ActualPathLower, NegativeTrialJet, NegativeTrialSmooth, SmoothPathUpper and NonemptyRoundLoop already passed strict kernel checks; remaining files here are source-only or need rechecking.

## KiwiLean/S0002/ActualGirthInfimum.lean
```lean
import KiwiLean.S0002.ActualPathLower
import KiwiLean.S0002.ActualPathUpper
import KiwiLean.S0002.GirthContinuity

/-! The infimum taken in one round parameter sphere equals the actual
unrestricted norm-sphere girth, including arbitrary continuous rectifiable
paths that were not parameterized as a radial graph. -/
namespace KiwiLean.S0002.Arclength
noncomputable section
open Real Set MeasureTheory NormedSpace
open _root_.KiwiLean.S0002.Pullback GaugeMetric GirthContinuity
open scoped NNReal ENNReal Interval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure PhysicalHalfPath (N : AddGroupNorm E) where
  curve : ℝ→Space N
  continuous : ContinuousOn curve (Icc 0 π)
  bv : BoundedVariationOn curve (Icc 0 π)
  unit : ∀ t∈Icc 0 π,N (toRound N (curve t))=1
  anti : curve π= -curve 0

def physicalLength {N : AddGroupNorm E} (w : PhysicalHalfPath N) : ℝ :=
    2*(eVariationOn w.curve (Icc 0 π)).toReal

theorem actual_girth_infimum (N : AddGroupNorm E) (F : E→ℝ) (ε : ℝ)
    (hF : ContDiff ℝ 1 F) (even : ∀ x,F (-x)=F x) (eqN : ∀ x,N x=Pullback.gauge F ε x)
    (hom : ∀ r : ℝ,∀ x : E,N (r • x)=|r| * N x) (nc : Continuous (N : E→ℝ))
    {κ K : ℝ≥0} (low : ∀ x : E,‖x‖≤κ*N x) (up : ∀ x : E,N x≤K*‖x‖)
    {r : ℝ} (hr : 0<r) (rad : ∀ x : E,N x=1 → r≤‖x‖)
    (inverse : ∀ x : E,N x=1 → radial F ε (normalize x)=x)
    (unit : ∀ x : E,‖x‖=1→N (radial F ε x)=1)
    [Nonempty (RoundSpeedLoop E)] :
    value (physicalLength (N:=N)) = value (inducedLength F ε) := by
  have upPath (c : RoundSpeedLoop E) : ∃ w : PhysicalHalfPath N, physicalLength w ≤ inducedLength F ε c := by
    obtain ⟨w,wc,wb,wu,wa,wbnd⟩ := actual_loop_upper N F ε hF even eqN hom up unit c
    exact ⟨⟨w,wc,wb,wu,wa⟩,wbnd⟩
  have : Nonempty (PhysicalHalfPath N) := by obtain ⟨c⟩ := (inferInstance : Nonempty (RoundSpeedLoop E)); obtain ⟨w,_⟩:=upPath c; exact ⟨w⟩
  have nonneg (c : RoundSpeedLoop E) : (0:ℝ) ≤ inducedLength F ε c :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ ↦ by unfold Pullback.gauge; positivity)
  have nphys (w : PhysicalHalfPath N) : 0≤physicalLength w := by unfold physicalLength; positivity
  apply le_antisymm
  · apply le_csInf (range_nonempty _)
    rintro z ⟨c,rfl⟩
    obtain ⟨w,hw⟩:=upPath c
    exact (val_le _ nphys w).trans hw
  · apply le_csInf (range_nonempty _)
    rintro z ⟨w,rfl⟩
    have hp : ∀ a : ℝ,0<a→∀ x : E,N (a • x)=a*N x := fun a ha x ↦ by rw [hom,abs_of_pos ha]
    exact actual_doubled_path_lower N F ε hF even eqN hp nc low hr rad inverse
      (fun c ↦ val_le _ nonneg c) pi_pos.le w.curve w.continuous w.bv w.unit w.anti

#print axioms actual_girth_infimum
end
end KiwiLean.S0002.Arclength

```

## KiwiLean/S0002/NegativeTrialIntegral.lean
```lean
import KiwiLean.S0002.NegativeTrialJet
import KiwiLean.S0002.UniformSpeedJet
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integrate the exact second-order mixed speed jet of the concrete
quartic normal graph and use a genuine uniform Taylor remainder. -/
namespace KiwiLean.S0002.PhysicalFourier.NegativeTrial
noncomputable section
open Real Set MeasureTheory
open _root_.KiwiLean.S0002.Pullback
open scoped ContDiff Interval

theorem density_second (t : ℝ) : deriv (deriv (density t)) 0 = -2+(1/2)*Real.cos (6*t) := by
  rw [(density_jet t).2.2]
  have T : Real.sin (3*(t+π/2)) = -Real.cos (3*t) := by
    rw [show 3*(t+π/2)=3*t+3*π/2 by ring,Real.sin_add]
    rw [show 3*π/2=π+π/2 by ring,Real.sin_add,Real.cos_add]
    simp
  rw [T]
  unfold η η'
  have r := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have s := Real.sin_sq_add_cos_sq (3*t)
  have cc : Continuous (fun t : ℝ => Real.cos (6*t)) := by fun_prop
  have co : Real.cos (6*t)=Real.cos (3*t)^2-Real.sin (3*t)^2 := by rw [show 6*t=2*(3*t) by ring,Real.cos_two_mul]; nlinarith [s]
  rw [co]
  nlinarith [r,s,congrArg (fun x:ℝ=>x*Real.sin (3*t)^2) r,congrArg (fun x:ℝ=>x*Real.cos (3*t)^2) r]

theorem integral_density_second : (∫ t in (0:ℝ)..2*π,deriv (deriv (density t)) 0)= -4*π := by
  simp_rw [density_second]
  have H (t : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (6*x)/6) (Real.cos (6*t)) t := by
    convert (((hasDerivAt_id t).const_mul 6).sin.div_const 6) using 1
    · rfl
    · simp [id]
  have cc : Continuous (fun t : ℝ => Real.cos (6*t)) := by fun_prop
  have co : (∫ t in (0:ℝ)..2*π,Real.cos (6*t))=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H x) (cc.intervalIntegrable _ _)]
    have H12 : 6*(2*π)=((12:ℕ):ℝ)*π := by norm_num;ring
    rw [H12,Real.sin_nat_mul_pi]; norm_num
  rw [intervalIntegral.integral_add intervalIntegrable_const ((continuous_const.mul cc).intervalIntegrable _ _),intervalIntegral.integral_const_mul,co,intervalIntegral.integral_const,smul_eq_mul]
  ring

/-- A joint C³ density bound suffices for the actual strict negative
endpoint. The parameter family here is the explicit trial speed above. -/
theorem negative_length_from_joint_smooth
    (hs : ContDiff ℝ 3 (fun p : ℝ×ℝ => density p.2 p.1)) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
      (∫ t in (0:ℝ)..2*π,Pullback.gauge q ε (deriv (fun x ↦ radial q ε (U x ε)) t)) < 2*π := by
  obtain ⟨C,hC,H⟩ := compact_slice_taylor (Icc (0:ℝ) (2*π)) isCompact_Icc (fun p : ℝ×ℝ => density p.2 p.1) hs
  let δ := min (1:ℝ) (1/(2*(C+1)))
  have dpos : 0<δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ,dpos,?_⟩
  intro ε hp he
  have hm : |ε|≤1 := he.le.trans (min_le_left _ _)
  have coef : C*|ε|<1 := by
    have B := (le_div_iff₀ (by positivity : 0<2*(C+1))).mp (he.le.trans (min_le_right _ _))
    nlinarith [abs_nonneg ε]
  have pt (t : ℝ) (ht : t∈Icc 0 (2*π)) : density t ε ≤ 1+ε^2/2*deriv (deriv (density t)) 0+C*|ε|^3 := by
    have h := H t ht ε (abs_le.mp hm)
    have jet := density_jet t
    rw [jet.1,jet.2.1,show iteratedDeriv 2 (density t) 0=deriv (deriv (density t)) 0 by rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]] at h
    linarith [(abs_le.mp h).2]
  have ci : Continuous (fun t ↦ density t ε) := hs.continuous.comp (continuous_const.prodMk continuous_id)
  have cj : Continuous (fun t ↦ deriv (deriv (density t)) 0) := by simp_rw [density_second]; fun_prop
  have N : (0:ℝ)≤2*π := by positivity
  have J := intervalIntegral.integral_mono_on N (ci.intervalIntegrable _ _)
      (((continuous_const.add (continuous_const.mul cj)).add continuous_const).intervalIntegrable _ _) pt
  rw [intervalIntegral.integral_add ((continuous_const.add (continuous_const.mul cj)).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_add intervalIntegrable_const ((continuous_const.mul cj).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    integral_density_second,intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul] at J
  simp_rw [density_actual]
  have hε : 0<ε^2 := sq_pos_of_ne_zero (abs_pos.mp hp)
  have B : C * |ε|^3 < ε^2 := by
    rw [pow_succ,abs_pow,abs_of_nonneg (sq_nonneg ε)]
    nlinarith [mul_lt_mul_of_pos_right coef hε]
  nlinarith [J,mul_lt_mul_of_pos_left B (show 0<2*π by positivity),pi_pos]

#print axioms negative_length_from_joint_smooth
end
end KiwiLean.S0002.PhysicalFourier.NegativeTrial

```

## KiwiLean/S0002/NegativeTrialEndpoint.lean
```lean
import KiwiLean.S0002.NegativeTrialIntegral
import KiwiLean.S0002.NegativeTrialSmooth
import KiwiLean.S0002.SmoothPathUpper
import KiwiLean.S0002.ActualGirthInfimum

/-! Concrete negative endpoint for all sufficiently small nonzero ε,
now as an actual physical antipodal path on the norm sphere. -/
namespace KiwiLean.S0002.PhysicalFourier.NegativeTrial
noncomputable section
open Real Set NormedSpace
open _root_.KiwiLean.S0002.Pullback Arclength GaugeMetric GirthContinuity
open scoped NNReal ENNReal Interval

theorem q_even (x : E) : q (-x)=q x := by
  unfold q NegativeRDirection.quartic Perturbation.rIn
  rw [map_neg]
  simp only [Pi.neg_apply]
  ring

theorem U_antiperiodic (ε : ℝ) : Function.Antiperiodic (fun t ↦ U t ε) π := by
  intro t
  have ba : b (t+π)= -b t := by simp [b,orbitPoint,Real.cos_add_pi,Real.sin_add_pi,neg_smul,neg_add]
  have ea : η (t+π)= -η t := by
    unfold η
    rw [show 3*(t+π)=3*t+π+2*π by ring,Real.sin_add_two_pi,Real.sin_add_pi];ring
  unfold U
  rw [ba,ea]
  have den : trialDen (-η t) ε=trialDen (η t) ε := by unfold trialDen;congr 1;ring
  unfold trialPoint
  rw [den,mul_neg,neg_smul,←neg_add,smul_neg]

theorem U_smooth (ε : ℝ) : ContDiff ℝ 1 (fun t ↦ U t ε) := by
  have bs : ContDiff ℝ 1 b := by unfold b orbitPoint; fun_prop
  have es : ContDiff ℝ 1 η := by unfold η;fun_prop
  have d : ContDiff ℝ 1 (fun t ↦ trialDen (η t) ε) := by
    unfold trialDen
    exact (show ContDiff ℝ 1 (fun t : ℝ => 1+(ε*η t)^2) by fun_prop).sqrt (fun _ => by positivity)
  exact (d.inv (fun t => (trialDen_pos (η t) ε).ne')).smul (bs.add ((contDiff_const.mul es).smul contDiff_const))

/-- The negative endpoint needs only the actual norm with this precisely
specified radial gauge. No assumption on the actual girth. -/
theorem negative_actual_endpoint : ∃ δ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
    ∀ N : AddGroupNorm E, (∀ x,N x=Pullback.gauge q ε x) →
    (∀ a : ℝ,∀ x : E,N (a • x)=|a| * N x) →
    (∃ K : ℝ≥0,∀ x : E,N x≤K*‖x‖) →
    (∀ x : E,‖x‖=1→N (radial q ε x)=1) →
    ∃ w : PhysicalHalfPath N, physicalLength w<2*π := by
  obtain ⟨δ,dp,H⟩ := negative_length_from_joint_smooth density_joint_smooth
  refine ⟨δ,dp,?_⟩
  intro ε hp he N eqN hom up unit
  obtain ⟨K,hK⟩ := up
  obtain ⟨w,wc,wb,wu,wa,hw⟩ := smooth_path_upper N q ε (q_smooth 1) q_even eqN hom hK unit
    (fun t ↦ U t ε) (U_smooth ε) (fun t ↦ U_unit t ε) (U_antiperiodic ε)
  exact ⟨⟨w,wc,wb,wu,wa⟩,hw.trans_lt (H ε hp he)⟩

#print axioms negative_actual_endpoint
end
end KiwiLean.S0002.PhysicalFourier.NegativeTrial

```

## KiwiLean/S0002/ActualNonellipsoid.lean
```lean
import KiwiLean.S0002.EqualityOctahedral
import KiwiLean.S0002.EuclideanPerturbation
import KiwiLean.S0002.PathSpeedContinuity
import KiwiLean.S0002.NegativeTrialFrame
import Mathlib.Data.Fin.VecNotation

/-! Lift the coordinate exclusion to the actual Euclidean radial sphere.
A putative arbitrary quadratic equation is ruled out without an input
symmetry assumption on that quadratic form. -/
namespace KiwiLean.S0002.PhysicalFourier
open Real EqualityCompanion GirthContinuity NegativeTrial
open _root_.KiwiLean.S0002.Pullback
open scoped InnerProductSpace
noncomputable section

def interpolant (s : ℝ) : E→ℝ := GirthContinuity.blend q fEuclidean s

theorem interpolant_coordinates (s x y z : ℝ) : interpolant s (xyz.symm ![x,y,z])=fullPath s x y z := by
  unfold interpolant GirthContinuity.blend q NegativeRDirection.quartic fEuclidean fullPath
  rw [xyz.apply_symm_apply]

private theorem xyz_unit (x y z : ℝ) (hu : x^2+y^2+z^2=1) : ‖xyz.symm ![x,y,z]‖=1 := by
  let w := xyz.symm ![x,y,z]
  have W : xyz w= ![x,y,z] := xyz.apply_symm_apply _
  have Q : ⟪w,w⟫_ℝ=(xyz w 0)^2+(xyz w 1)^2+(xyz w 2)^2 := by
    simp [PiLp.inner_apply,Fin.sum_univ_succ,xyz];ring
  rw [real_inner_self_eq_norm_sq,W] at Q
  have H : ‖w‖^2=x^2+y^2+z^2 := by simpa using Q
  nlinarith only [H,hu,norm_nonneg w]

/-- Literal ambient radial family is not the boundary of ANY origin-centred
quadratic ellipsoid, hence not linearly Euclidean. -/
theorem interpolant_not_quadratic (s ε : ℝ) (hε : ε≠0) :
  ¬∃ a b c d e f : ℝ,∀ u : E,‖u‖=1→
    quadratic a b c d e f (xyz (radial (interpolant s) ε u) 0)
      (xyz (radial (interpolant s) ε u) 1) (xyz (radial (interpolant s) ε u) 2)=1 := by
  rintro ⟨a,b,c,d,e,f,H⟩
  apply actual_no_ellipsoid s ε a b c d e f hε
  intro x y z hu
  have h := H (xyz.symm ![x,y,z]) (xyz_unit x y z hu)
  unfold radial at h
  rw [map_smul,interpolant_coordinates,xyz.apply_symm_apply] at h
  simpa using h

#print axioms interpolant_not_quadratic
end
end KiwiLean.S0002.PhysicalFourier

```

## KiwiLean/S0002/SchafferActualTheorems.lean
```lean
import KiwiLean.S0002.PositiveEndpoint
import KiwiLean.S0002.NegativeTrialEndpoint
import KiwiLean.S0002.ActualNonellipsoid
import KiwiLean.S0002.NonemptyRoundLoop
import KiwiLean.S0002.BlendNormFamily

/-! Actual unrestricted physical girth conclusions, including the
non-Euclidean equality at 2π. All inputs refer to the displayed polynomial
and its real Euclidean radial realization. -/
namespace KiwiLean.S0002.PhysicalFourier
open Real Set Filter Metric
open _root_.KiwiLean.S0002.Pullback Arclength GaugeMetric GirthContinuity NegativeTrial EqualityCompanion
open scoped Topology NNReal ENNReal Interval
noncomputable section

private theorem induced_nonneg (F : E→ℝ) (ε : ℝ) (c : RoundSpeedLoop E) :
  0 ≤ inducedLength F ε c := intervalIntegral.integral_nonneg (by positivity) (fun _ _ ↦ by unfold Pullback.gauge; positivity)

private theorem data_inf {F : E→ℝ} {ε : ℝ} (D : GaugePathData F ε) (sm : ContDiff ℝ 1 F) (even : ∀x,F (-x)=F x) :
    value (physicalLength (N:=D.N))=value (inducedLength F ε) :=
  actual_girth_infimum D.N F ε sm even D.gauge_eq D.hom D.continuous D.lower D.upper
    D.radius_pos D.radius_le D.inverse D.unit

/-- Actual antipodal norm-sphere girth > 2π, not only a selected graph
or planar restriction. The strict lower bound holds for every rectifiable
physical path, as well as for the unrestricted infimum. -/
theorem schaffer_actual_counterexample : ∀ᶠ ε : ℝ in 𝓝 0, ε≠0 →
    ∃ D : GaugePathData fEuclidean ε,
      (∀ w : PhysicalHalfPath D.N, 2*π+(π/12)*ε^2≤physicalLength w) ∧
      2*π < value (physicalLength (N:=D.N)) := by
  filter_upwards [actual_positive_endpoint, FamilyHessian.actual_positive_norm_data] with ε positive d
  intro nonzero
  obtain ⟨D⟩:=d
  have p := positive nonzero
  have P (c : RoundSpeedLoop E) : 2*π+(π/12)*ε^2 ≤ inducedLength fEuclidean ε c := p c
  have hp : ∀ a : ℝ, 0<a→∀ x : E,D.N (a • x)=a*D.N x := fun a ha x => by rw [D.hom,abs_of_pos ha]
  have all (w : PhysicalHalfPath D.N) : 2*π+(π/12)*ε^2≤physicalLength w :=
    actual_doubled_path_lower D.N fEuclidean ε (fEuclidean_smooth 1) fEuclidean_even D.gauge_eq hp D.continuous
      D.lower D.radius_pos D.radius_le D.inverse P pi_pos.le w.curve w.continuous w.bv w.unit w.anti
  refine ⟨D,all,?_⟩
  rw [data_inf D (fEuclidean_smooth 1) fEuclidean_even]
  have L : 2*π+(π/12)*ε^2 ≤ value (inducedLength fEuclidean ε) := by
    apply le_csInf (range_nonempty _)
    rintro z ⟨c,rfl⟩; exact P c
  exact (lt_add_of_pos_right _ (mul_pos (by positivity) (sq_pos_of_ne_zero nonzero))).trans_le L

/-- For every sufficiently small nonzero ε there is an interior interpolating
radial shape of exact physical girth 2π, not the boundary of any quadratic
form. In particular this is a genuinely non-Euclidean equality example. -/
theorem schaffer_actual_noneuclidean_equality : ∀ᶠ ε : ℝ in 𝓝 0, ε≠0 →
    ∃ s ∈ Ioo (0:ℝ) 1, ∃ D : GaugePathData (interpolant s) ε,
      value (physicalLength (N:=D.N))=2*π ∧
      (¬∃ a b c d e f : ℝ,∀ u : E,‖u‖=1→
        quadratic a b c d e f (xyz (radial (interpolant s) ε u) 0)
          (xyz (radial (interpolant s) ε u) 1) (xyz (radial (interpolant s) ε u) 2)=1) := by
  obtain ⟨δ,dp,negative⟩:=negative_actual_endpoint
  have near : ∀ᶠ ε : ℝ in 𝓝 0, |ε|<δ := by
    have H := Metric.ball_mem_nhds (0:ℝ) dp
    filter_upwards [H] with ε h
    simpa [Metric.mem_ball,Real.dist_eq] using h
  filter_upwards [actual_positive_endpoint,FamilyHessian.actual_blend_norm_family,near] with ε pos family small
  intro nonzero
  let g (s : ℝ) := value (inducedLength (interpolant s) ε)
  have gc : Continuous g := continuous_blended_infimum q fEuclidean (q_smooth 1) (fEuclidean_smooth 1) ε
  have F0 : interpolant 0=q := by funext x;simp [interpolant,GirthContinuity.blend]
  have F1 : interpolant 1=fEuclidean := by funext x;simp [interpolant,GirthContinuity.blend]
  have data (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : Nonempty (GaugePathData (interpolant s) ε) := family s hs
  obtain ⟨D0⟩ := data 0 ⟨le_rfl,zero_le_one⟩
  let Dq : GaugePathData q ε := F0 ▸ D0
  have eqg0 : g 0=value (physicalLength (N:=Dq.N)) := by
    unfold g; rw [F0,←data_inf Dq (q_smooth 1) q_even]
  obtain ⟨w,hw⟩ := negative ε (abs_pos.mpr nonzero) small Dq.N Dq.gauge_eq Dq.hom ⟨Dq.K,Dq.upper⟩ Dq.unit
  let _ : Nonempty (PhysicalHalfPath Dq.N) := ⟨w⟩
  have lo : g 0<2*π := by
    rw [eqg0]
    exact (val_le _ (fun x => by unfold physicalLength;positivity) w).trans_lt hw
  have hi : 2*π<g 1 := by
    unfold g; rw [F1]
    have P : 2*π+(π/12)*ε^2≤value (inducedLength fEuclidean ε) := by
      apply le_csInf (range_nonempty _)
      rintro z ⟨c,rfl⟩;exact pos nonzero c
    exact (lt_add_of_pos_right _ (mul_pos (by positivity) (sq_pos_of_ne_zero nonzero))).trans_le P
  obtain ⟨s,hs,exactg⟩ := exact_girth_intermediate g gc lo hi
  obtain ⟨D⟩ := data s ⟨hs.1.le,hs.2.le⟩
  have sm : ContDiff ℝ 1 (interpolant s) := blend_smooth q fEuclidean (q_smooth 1) (fEuclidean_smooth 1) s
  have even (x : E) : interpolant s (-x)=interpolant s x := by unfold interpolant GirthContinuity.blend;rw [q_even,fEuclidean_even]
  refine ⟨s,hs,D,?_,interpolant_not_quadratic s ε nonzero⟩
  exact (data_inf D sm even).trans exactg

#print axioms schaffer_actual_counterexample
#print axioms schaffer_actual_noneuclidean_equality
end
end KiwiLean.S0002.PhysicalFourier

```
