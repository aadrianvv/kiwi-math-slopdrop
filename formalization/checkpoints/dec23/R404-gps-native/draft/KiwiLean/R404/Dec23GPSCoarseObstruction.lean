import KiwiLean.R404.Dec23GPSCofinalTrajectory
import KiwiLean.R404.Dec23GPSNativeEncoding
import KiwiLean.R404.TriangularGPSWeakTrajectory
import KiwiLean.R404.TriangularClockSquare

/-! No genuine quad process can satisfy the obsolete demand that its physical
time give all biases for *every* R>0: the literal four-arm event is empty
throughout an interval of coarse meshes. This concerns only the old interface. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular

/-- Diagnostic: the obsolete all-mesh assertion forces every interior
configuration marginal to coincide at a zero of the four-arm normalizer. -/
theorem all_mesh_forces_bias_collapse {State Traj : Type*}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    [PseudoMetricSpace Traj] [MeasurableSpace Traj] [OpensMeasurableSpace Traj]
    {D : ShortcutQuadTopology State} {E : ShortcutCompactQuadStateEncoding D}
    {law : ℝ → ProbabilityMeasure State} {fourArm : ℝ → ℝ}
    (raw : GPSWeakTrajectoryInput (Traj := Traj) E law fourArm) {R : ℝ} (hR : 0 < R)
    (hz : fourArm R = 0) {p q : Icc (0 : ℝ) 1}
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) :
    E.probabilityLaw R hR p = E.probabilityLaw R hR q := by
  have P := (raw.meshSlice R hR p hp).map_eq
  have Q := (raw.meshSlice R hR q hq).map_eq
  simp only [gpsPhysicalTime,gpsFourArmClock,hz,div_zero] at P Q
  exact Subtype.ext (P.symm.trans Q)


#print axioms all_mesh_forces_bias_collapse

theorem Clock.fourArm_zero_of_small {R : ℝ} (hR : 0 < R) (hsmall : R < 1/4) :
    Clock.fourArm R = 0 := by
  let c := KiwiLean.R398.Arm.center
  have cz : c 0 = 0 := norm_eq_zero.mp (KiwiLean.R398.Arm.center_norm 0 |>.trans euclideanRadius_zero)
  have rim : ∀ t ∈ Clock.rim R, t = 0 := by
    rintro t ⟨z,hz,hb⟩
    by_contra ht
    have H := hz (0 : Site)
    change dist z (c t) ≤ dist z (c 0) at H
    rw [cz,dist_zero_right] at H
    have ht' := dist_triangle (c t) z 0
    rw [dist_zero_right,dist_zero_right,dist_comm (c t) z,KiwiLean.R398.Arm.center_norm] at ht'
    have V := Clock.norm_le_square z
    rw [hb] at V
    linarith only [euclideanRadius_ge_one_of_ne_zero ht,ht',H,V,hsmall]
  have no : Clock.alternating (Clock.rim R) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    rintro ω ⟨A⟩
    obtain ⟨t,ht,w⟩ := A.reaches 0
    exact (A.colored 0 t w.target_mem).1 (rim t ht)
  simp [Clock.fourArm,Clock.unitRim_eq hR,Clock.weight,no]

theorem shortcutColorProbe_compact_iff (R : ℝ) (hR : 0 < R) (z : Site) (ω : Config) :
    (shortcutColorProbe R hR z).crossedByCompact (openEquilateralTiles R ω) ↔ ω z = true := by
  constructor
  · rintro ⟨K,_,_,sub,⟨u,hu,_⟩,_⟩
    have hu' := sub hu
    have ub := shortcutColorProbe_rectangle_subset_ball R hR z hu'.1
    obtain ⟨y,hy,ht⟩ := mem_iUnion₂.mp hu'.2
    by_contra H
    have hzy : z ≠ y := by
      intro eq
      subst y
      exact H hy
    exact not_mem_other_equilateralVoronoiTile_of_probe_ball hR hzy ub ht
  · intro col
    let Q := shortcutColorProbe R hR z
    let q := GPSPlane.fromNative Q
    have coe : (GPSQuad.rectK q : Set PhysicalPlane) =
        Set.range (fun p : GPSQuad.Horiz × GPSQuad.Vert => GPSQuad.pt q p.1 p.2) := by
      simp only [GPSQuad.rectK,TopologicalSpace.Compacts.coe_map,TopologicalSpace.Compacts.coe_top,Set.image_univ]
    have cont : Continuous (fun p : GPSQuad.Horiz × GPSQuad.Vert => GPSQuad.pt q p.1 p.2) :=
      GPSQuad.continuous_pt.comp (continuous_const.prodMk
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
    have eqR : (GPSQuad.rectK q : Set PhysicalPlane) = Q.rectangle := GPSQuad.coe_rectK q
    refine ⟨Q.rectangle,eqR ▸ (GPSQuad.rectK q).isCompact,?_,?_,?_,?_⟩
    · have : PreconnectedSpace GPSQuad.Horiz := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
      have : PreconnectedSpace GPSQuad.Vert := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
      rw [← eqR,coe]; exact isPreconnected_range cont
    · intro u hu
      exact ⟨hu,mem_iUnion₂.mpr ⟨z,col,half_mesh_closedBall_subset_equilateralVoronoiTile hR z
        (Metric.ball_subset_closedBall (shortcutColorProbe_rectangle_subset_ball R hR z hu))⟩⟩
    · refine ⟨Q.chart.symm (Q.left,0),?_,?_⟩
      · change Q.left ≤ (Q.chart (Q.chart.symm _)).1 ∧ _ ∧ _
        simp [Q.left_lt_right.le,Q.width_pos.le]
      · change (Q.chart (Q.chart.symm (Q.left,0))).1 = Q.left ∧ |(Q.chart (Q.chart.symm (Q.left,0))).2| ≤ Q.halfWidth
        simp [Q.width_pos.le]
    · refine ⟨Q.chart.symm (Q.right,0),?_,?_⟩
      · change Q.left ≤ (Q.chart (Q.chart.symm _)).1 ∧ _ ∧ _
        simp [Q.left_lt_right.le,Q.width_pos.le]
      · change (Q.chart (Q.chart.symm (Q.right,0))).1 = Q.right ∧ |(Q.chart (Q.chart.symm (Q.right,0))).2| ≤ Q.halfWidth
        simp [Q.width_pos.le]

theorem ShortcutCompactQuadStateEncoding.probe_mass {S : Type*}
    [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {D : ShortcutQuadTopology S} (E : ShortcutCompactQuadStateEncoding D)
    (R : ℝ) (hR : 0 < R) (p : Icc (0 : ℝ) 1) (z : Site) :
    (E.probabilityLaw R hR p : Measure S).real {y | shortcutColorProbe R hR z ∈ D.crossed y} = (p : ℝ) := by
  let Q := shortcutColorProbe R hR z
  have e : (E.encode R) ⁻¹' {y | Q ∈ D.crossed y} =
      (fun ω : Config => ω z) ⁻¹' {true} := by
    ext ω
    exact ((E.realizes R hR ω Q).trans (shortcutColorProbe_compact_iff R hR z ω))
  change ((siteLaw p).map (E.encode R)).real {y | Q ∈ D.crossed y} = _
  rw [map_measureReal_apply (E.measurable R hR) (D.fixedClosed Q).measurableSet,e,
    ← map_measureReal_apply (measurable_pi_apply z) (measurableSet_singleton true)]
  change ((Measure.infinitePi fun _ : Site => bernoulliMeasure true false p).map
    (fun ω : Config => ω z)).real {true} = _
  rw [Measure.infinitePi_map_eval,bernoulliMeasure_real_apply_of_mem_of_notMem p
    (measurableSet_singleton _) (by simp) (by simp)]

theorem no_all_mesh_GPS_input {S X : Type*}
    [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {D : ShortcutQuadTopology S} (E : ShortcutCompactQuadStateEncoding D)
    (law : ℝ → ProbabilityMeasure S) :
    ¬ Nonempty (GPSWeakTrajectoryInput (Traj := X) E law Clock.fourArm) := by
  rintro ⟨raw⟩
  let R : ℝ := 1/10
  have rp : 0 < R := by norm_num [R]
  let p : Icc (0 : ℝ) 1 := ⟨1/4,by norm_num,by norm_num⟩
  let q : Icc (0 : ℝ) 1 := ⟨3/4,by norm_num,by norm_num⟩
  have h := all_mesh_forces_bias_collapse raw rp (Clock.fourArm_zero_of_small rp (by norm_num [R]))
    (p:=p) (q:=q) (by norm_num [p]) (by norm_num [q])
  have m := E.probe_mass R rp p 0
  rw [h,E.probe_mass] at m
  norm_num [p,q] at m

#print axioms Clock.fourArm_zero_of_small
#print axioms ShortcutCompactQuadStateEncoding.probe_mass
#print axioms no_all_mesh_GPS_input
end KiwiLean.R404.Triangular
