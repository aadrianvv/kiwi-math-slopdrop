import KiwiLean.S0002.PositiveEndpoint
import KiwiLean.S0002.NegativeTrialEndpoint
import KiwiLean.S0002.ActualNonellipsoid
import KiwiLean.S0002.NonemptyRoundLoop
import KiwiLean.S0002.BlendNormFamily
import KiwiLean.S0002.UniformBlendComparison
import KiwiLean.S0002.EqualityIntermediate
import KiwiLean.S0002.ActualAnalytic

/-! Actual unrestricted physical girth conclusions, including the
non-Euclidean equality at 2π. All inputs refer to the displayed polynomial
and its real Euclidean radial realization. -/
namespace KiwiLean.S0002.PhysicalFourier
open Real Set Filter Metric
open _root_.KiwiLean.S0002.Pullback Arclength GaugeMetric GirthContinuity NegativeTrial EqualityCompanion
open scoped Topology NNReal ENNReal Interval ContDiff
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


/-- The uniform ambient Hessian bound is the strong-convexity condition
for the actual squared gauge energy. The radial map is real analytic,
and comparison to the Euclidean norm is quantitative and uniform. -/
def ShapeQuality (F : E→ℝ) (ε η : ℝ) : Prop :=
    AnalyticOnNhd ℝ (radial F ε) Set.univ ∧
    (∀ x : E,(1-η)*‖x‖≤Pullback.gauge F ε x ∧ Pullback.gauge F ε x≤(1+η)*‖x‖) ∧
    (∀ u : E,‖u‖=1→∀ v : E,‖v‖=1→(1/2:ℝ)<
      deriv (deriv (fun t : ℝ => (Pullback.gauge F ε (u+t•v))^2/2)) 0)

/-- Both literal ranked assertions with arbitrary metric accuracy, real
analytic radial data and a uniform positive physical Hessian. Neither
assertion is a statement only about a restricted family of curves. -/
theorem schaffer_full_ranked_scope (η : ℝ) (hη : 0<η) :
    ∃ ε : ℝ, ε≠0 ∧
      (∃ D : GaugePathData fEuclidean ε, ShapeQuality fEuclidean ε η ∧
        value (physicalLength (N:=D.N))>2*π) ∧
      (∃ s ∈ Ioo (0:ℝ) 1, ∃ D : GaugePathData (interpolant s) ε,
        ShapeQuality (interpolant s) ε η ∧ value (physicalLength (N:=D.N))=2*π ∧
        (¬∃ a b c d e f : ℝ,∀ u : E,‖u‖=1→
          quadratic a b c d e f (xyz (radial (interpolant s) ε u) 0)
            (xyz (radial (interpolant s) ε u) 1) (xyz (radial (interpolant s) ε u) 2)=1)) := by
  have packet := schaffer_actual_counterexample.and (schaffer_actual_noneuclidean_equality.and
    ((uniform_near_round η hη).and FamilyHessian.blend_energy_uniform_strong))
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff.mp packet
  let ε := r/2
  have ep : 0<ε := by dsimp [ε];positivity
  have eball : dist ε (0:ℝ)<r := by rw [Real.dist_eq,sub_zero,abs_of_pos ep];dsimp [ε];linarith
  obtain ⟨positive,equality,near,hess⟩ := H eball
  have quality (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ShapeQuality (interpolant s) ε η := by
    refine ⟨interpolant_radial_analyticOnNhd s ε,near s hs,?_⟩
    intro u hu v hv
    have H := hess s hs u hu v hv
    have fun_eq : (fun t : ℝ => FamilyHessian.energyAt (fun p ↦ FamilyHessian.blend p.1 p.2) ε s (u+t•v))=
      (fun t : ℝ => (Pullback.gauge (interpolant s) ε (u+t•v))^2/2) := by
      funext t
      exact FamilyHessian.familyEnergy_eq (fun p ↦ FamilyHessian.blend p.1 p.2) ε s (u+t•v)
    rw [←fun_eq];exact H
  obtain ⟨D,_,pg⟩ := positive ep.ne'
  obtain ⟨s,hs,D',eqg,ne⟩ := equality ep.ne'
  have eq1 : interpolant 1=fEuclidean := by funext x;simp [interpolant,GirthContinuity.blend]
  refine ⟨ε,ep.ne',⟨D,?_,pg⟩,s,hs,D',quality s ⟨hs.1.le,hs.2.le⟩,eqg,ne⟩
  exact eq1 ▸ quality 1 ⟨zero_le_one,le_rfl⟩

#print axioms schaffer_full_ranked_scope

#print axioms schaffer_actual_counterexample
#print axioms schaffer_actual_noneuclidean_equality
end
end KiwiLean.S0002.PhysicalFourier
