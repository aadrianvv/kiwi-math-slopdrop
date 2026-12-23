import KiwiLean.R404.Dec23GPSNativeSignature
import KiwiLean.R404.Dec23GPSPositiveClock
noncomputable section
open Set Filter Function Metric MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular

abbrev GPSClockWindow (τ : ℝ) := Set.Icc (τ-1) (τ+1)

structure GPSWeakTrajectoryInput {State Traj : Type*}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    [PseudoMetricSpace Traj] [MeasurableSpace Traj] [OpensMeasurableSpace Traj]
    {D : ShortcutQuadTopology State} (E : ShortcutCompactQuadStateEncoding D)
    (law : ℝ → ProbabilityMeasure State) (fourArm : ℝ → ℝ) where
  eval : Traj → ℝ → State
  measurable_eval : ∀ t, Measurable (fun x => eval x t)
  mesh : ∀ R : ℝ, 0 < R → ProbabilityMeasure Traj
  limit : ProbabilityMeasure Traj
  trajectoryWeak : ∀ (R : ℕ → ℝ) (hR₀ : ∀ n, 0 < R n), Tendsto R atTop atTop →
    Tendsto (fun n => mesh (R n) (hR₀ n)) atTop (𝓝 limit)
  meshSlice : ∀ (R : ℝ) (hR : 0 < R) (p : Icc (0 : ℝ) 1), (p : ℝ) ∈ Ioo (0 : ℝ) 1 →
    MeasurePreserving (fun x => eval x (gpsPhysicalTime fourArm (fun _ => p) R))
      (mesh R hR : Measure Traj) (E.probabilityLaw R hR p : Measure State)
  limitSlice : ∀ τ, MeasurePreserving (fun x => eval x τ) (limit : Measure Traj) (law τ : Measure State)
  continuousAt : ∀ τ, ∀ᵐ y ∂(limit : Measure Traj), ContinuousAt (eval y) τ
  align_window : ∀ τ y, ContinuousAt (eval y) (τ-1) → ContinuousAt (eval y) (τ+1) →
    ∀ x : ℕ → Traj, Tendsto x atTop (𝓝 y) →
    ∃ clock : ℕ → GPSClockWindow τ ≃ GPSClockWindow τ,
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s,
        dist (clock n s) s < ε ∧ dist (eval (x n) (clock n s).val) (eval y s.val) < ε

theorem equilateral_sub_eq (x y : Site) : equilateral (x-y) = equilateral x - equilateral y := by
  have he := equilateral_add (x-y) y
  rw [sub_add_cancel] at he
  exact eq_sub_iff_add_eq.mpr he.symm

theorem dist_scaledEquilateral_eq {R : ℝ} (hR : 0 < R) (x y : Site) :
    dist (scaledEquilateral R x) (scaledEquilateral R y) = euclideanRadius (x-y)/R := by
  rw [scaledEquilateral,scaledEquilateral,dist_eq_norm,← smul_sub,← equilateral_sub_eq,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),div_eq_inv_mul]
  rfl

theorem euclideanRadius_ge_one_of_ne_zero {x : Site} (hx : x ≠ 0) : 1 ≤ euclideanRadius x := by
  let a := x.1
  let b := x.2
  have hQ : 0 < a^2+a*b+b^2 := by
    have H : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! h
      exact hx (Prod.ext h.1 h.2)
    rcases H with ha|hb
    · nlinarith only [sq_pos_of_ne_zero ha,sq_nonneg b,sq_nonneg (a+b)]
    · nlinarith only [sq_nonneg a,sq_pos_of_ne_zero hb,sq_nonneg (a+b)]
  have hQ₁ : 1 ≤ a^2+a*b+b^2 := by omega
  have hC : (1 : ℝ) ≤ (a:ℝ)^2+(a:ℝ)*(b:ℝ)+(b:ℝ)^2 := by exact_mod_cast hQ₁
  refine (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp ?_
  change (1 : ℝ)^2 ≤ euclideanRadius x^2
  rw [euclideanRadius_sq]
  simpa only [one_pow,a,b] using hC

theorem equilateral_centers_separated {R : ℝ} (hR : 0 < R) {x y : Site} (h : x ≠ y) :
    R⁻¹ ≤ dist (scaledEquilateral R x) (scaledEquilateral R y) := by
  rw [dist_scaledEquilateral_eq hR,← one_div]
  exact div_le_div_of_nonneg_right (euclideanRadius_ge_one_of_ne_zero (sub_ne_zero.mpr h)) hR.le

theorem half_mesh_closedBall_subset_equilateralVoronoiTile {R : ℝ} (hR : 0 < R) (x : Site) :
    closedBall (scaledEquilateral R x) (R⁻¹/2) ⊆ equilateralVoronoiTile R x := by
  intro u hu y
  change dist u (scaledEquilateral R x) ≤ R⁻¹/2 at hu
  by_cases h : x = y
  · rw [h]
  · have H := dist_triangle (scaledEquilateral R x) u (scaledEquilateral R y)
    rw [dist_comm (scaledEquilateral R x) u] at H
    exact (show dist u (scaledEquilateral R x) ≤ dist u (scaledEquilateral R y) by
      linarith only [H,hu,equilateral_centers_separated hR h])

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

end KiwiLean.R404.Triangular
