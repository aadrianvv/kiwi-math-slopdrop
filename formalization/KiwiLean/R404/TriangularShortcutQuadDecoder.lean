import KiwiLean.R404.TriangularShortcutQuadSequences

/-! R404: a microscopic quad in the strict interior of one hexagonal
Voronoi cell determines that site's color exactly. Thus a genuine
quad-state encoding has a measurable site-color decoder, avoiding
any extra percolation coupling assumption in Skorokhod reassembly. -/

noncomputable section

open Set Filter Function Metric MeasureTheory
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

def shortcutCartesianChart (c : PhysicalPlane) : PhysicalPlane ≃ₜ ℝ × ℝ where
  toFun x := (x 0-c 0,x 1-c 1)
  invFun x := WithLp.toLp 2 ![x.1+c 0,x.2+c 1]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext <;> simp
  continuous_toFun :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).sub continuous_const).prodMk ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).sub continuous_const)
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : ℝ × ℝ => x.1 + c 0)
      exact continuous_fst.add continuous_const
    · change Continuous (fun x : ℝ × ℝ => x.2 + c 1)
      exact continuous_snd.add continuous_const

def shortcutColorProbe (R : ℝ) (hR : 0 < R) (z : Site) : ShortcutQuad PhysicalPlane :=
  let w := R⁻¹/8
  ⟨shortcutCartesianChart (scaledEquilateral R z),-w,w,w,by dsimp [w]; linarith only [inv_pos.mpr hR],
    by dsimp [w]; positivity⟩

theorem shortcutColorProbe_rectangle_subset_ball (R : ℝ) (hR : 0 < R) (z : Site) :
    (shortcutColorProbe R hR z).rectangle ⊆ ball (scaledEquilateral R z) (R⁻¹/2) := by
  intro u hu
  let c := scaledEquilateral R z
  let w := R⁻¹/8
  have hw : 0 < w := by dsimp [w]; positivity
  obtain ⟨h0₁,h0₂,h1⟩ := hu
  have h0 : |u 0-c 0| ≤ w := abs_le.mpr ⟨h0₁,h0₂⟩
  have h1' : |u 1-c 1| ≤ w := h1
  have hs₀ := (sq_le_sq₀ (abs_nonneg (u 0-c 0)) hw.le).mpr h0
  have hs₁ := (sq_le_sq₀ (abs_nonneg (u 1-c 1)) hw.le).mpr h1'
  rw [sq_abs] at hs₀ hs₁
  rw [mem_ball]
  change dist u c < R⁻¹/2
  refine (sq_lt_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [dist_eq_norm,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs,PiLp.sub_apply]
  have hw₈ : R⁻¹/2 = 4*w := by dsimp [w]; ring
  rw [hw₈]
  nlinarith only [hs₀,hs₁,sq_pos_of_pos hw]

theorem not_mem_other_equilateralVoronoiTile_of_probe_ball {R : ℝ} (hR : 0 < R)
    {z y : Site} (hzy : z ≠ y) {u : PhysicalPlane} (hu : u ∈ ball (scaledEquilateral R z) (R⁻¹/2)) :
    u ∉ equilateralVoronoiTile R y := by
  intro hTile
  have H := dist_triangle (scaledEquilateral R z) u (scaledEquilateral R y)
  rw [dist_comm (scaledEquilateral R z) u] at H
  have hSep := equilateral_centers_separated hR hzy
  have hNear := hTile z
  linarith only [H,hSep,hNear,mem_ball.mp hu]

theorem shortcutColorProbe_crossed_iff (R : ℝ) (hR : 0 < R) (z : Site) (ω : Config) :
    (shortcutColorProbe R hR z).crossedBy (openEquilateralTiles R ω) ↔ ω z = true := by
  let Q := shortcutColorProbe R hR z
  constructor
  · rintro ⟨f,s,t,_,hCross,hOpen⟩
    have hu : f s ∈ ball (scaledEquilateral R z) (R⁻¹/2) :=
      shortcutColorProbe_rectangle_subset_ball R hR z (hCross.2.2.2 s ⟨le_rfl,hCross.1.le⟩)
    obtain ⟨y,hy,hTile⟩ := mem_iUnion₂.mp (hOpen s ⟨le_rfl,hCross.1.le⟩)
    by_contra hn
    have hzy : z ≠ y := by
      intro H
      exact hn (H.symm ▸ hy)
    exact not_mem_other_equilateralVoronoiTile_of_probe_ball hR hzy hu hTile
  · intro h
    let w := R⁻¹/8
    let f (t : ShortcutTime) := Q.chart.symm (2*w/3*t.val-w,0)
    have hw : 0 < w := by dsimp [w]; positivity
    have hfc : Continuous f := Q.chart.symm.continuous.comp (((continuous_const.mul continuous_subtype_val).sub
      continuous_const).prodMk continuous_const)
    have hEval (t : ShortcutTime) : Q.chart (f t) = (2*w/3*t.val-w,0) := Q.chart.apply_symm_apply _
    have hBody (t : ShortcutTime) : f t ∈ Q.rectangle := by
      change -w ≤ (Q.chart (f t)).1 ∧ (Q.chart (f t)).1 ≤ w ∧ |(Q.chart (f t)).2| ≤ w
      rw [hEval]
      refine ⟨?_,?_,by simpa only [abs_zero] using hw.le⟩
      · change -w ≤ 2*w/3*t.val-w
        nlinarith only [mul_nonneg hw.le t.property.1]
      · change 2*w/3*t.val-w ≤ w
        nlinarith only [mul_nonneg hw.le (sub_nonneg.mpr t.property.2)]
    refine ⟨f,shortcutStart,shortcutEnd,hfc,⟨by change (0 : ℝ) < 3; norm_num,?_,?_,fun u _ => hBody u⟩,
      fun u _ => ?_⟩
    · change (Q.chart (f shortcutStart)).1 = -w ∧ |(Q.chart (f shortcutStart)).2| ≤ w
      rw [hEval]
      exact ⟨by simp [shortcutStart],by simpa only [abs_zero] using hw.le⟩
    · change (Q.chart (f shortcutEnd)).1 = w ∧ |(Q.chart (f shortcutEnd)).2| ≤ w
      rw [hEval]
      exact ⟨by change 2*w/3*3-w = w; ring,by simpa only [abs_zero] using hw.le⟩
    · refine mem_iUnion₂.mpr ⟨z,h,half_mesh_closedBall_subset_equilateralVoronoiTile hR z ?_⟩
      exact ball_subset_closedBall (shortcutColorProbe_rectangle_subset_ball R hR z (hBody u))

def ShortcutQuadTopology.decode {State : Type*} [TopologicalSpace State]
    (D : ShortcutQuadTopology State) (R : ℝ) (hR : 0 < R) (k : State) : Config := by
  classical
  exact fun z => decide (shortcutColorProbe R hR z ∈ D.crossed k)

theorem ShortcutQuadTopology.measurable_decode {State : Type*}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    (D : ShortcutQuadTopology State) (R : ℝ) (hR : 0 < R) : Measurable (D.decode R hR) := by
  classical
  apply Measurable.of_eval
  intro z
  have hM := (D.fixedClosed (shortcutColorProbe R hR z)).measurableSet
  have hEq : (fun k => D.decode R hR k z) =
      {k | shortcutColorProbe R hR z ∈ D.crossed k}.piecewise (fun _ => true) (fun _ => false) := by
    funext k
    by_cases h : shortcutColorProbe R hR z ∈ D.crossed k <;> simp [ShortcutQuadTopology.decode,Set.piecewise,h]
  rw [hEq]
  exact measurable_const.piecewise hM measurable_const

theorem ShortcutQuadTopology.decode_eq_of_realizes {State : Type*} [TopologicalSpace State]
    (D : ShortcutQuadTopology State) {R : ℝ} (hR : 0 < R) {ω : Config} {k : State}
    (hModel : D.realizes k R ω) :
    D.decode R hR k = ω := by
  classical
  funext z
  have H := (hModel (shortcutColorProbe R hR z)).trans (shortcutColorProbe_crossed_iff R hR z ω)
  cases hz : ω z
  · have H' : shortcutColorProbe R hR z ∉ D.crossed k := fun h => Bool.noConfusion (hz.symm.trans (H.mp h))
    simp [ShortcutQuadTopology.decode,H']
  · simp [ShortcutQuadTopology.decode,H.mpr hz]

#print axioms shortcutColorProbe_crossed_iff
#print axioms ShortcutQuadTopology.decode_eq_of_realizes

end KiwiLean.R404.Triangular
