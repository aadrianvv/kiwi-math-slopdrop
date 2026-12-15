import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The actual unwrapped radial-star domain used in R400 trace 14

A finite set of forbidden punctures is replaced by radial cuts reaching the
common radius exp(-L). In logarithmic coordinates x = log |z| + L this is a
vertical-periodic slit domain. A horizontal contraction fixes angle (so never
crosses a slit) and retracts to a safe top-strip line. The exponential chart
lands in the actual open unit disk minus all marked points, not an assumed
abstract annulus.
-/

set_option autoImplicit false

open Set unitInterval
open scoped Topology

namespace KiwiLean.R400.RadialStarDomain

noncomputable section

def point (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

@[simp] theorem point_re (x y : ℝ) : (point x y).re = x := by
  simp [point, Complex.mul_re]

@[simp] theorem point_im (x y : ℝ) : (point x y).im = y := by
  simp [point, Complex.mul_im]

def domain (L : ℝ) (B : Set ℝ) : Set ℂ :=
  {z | z.re < L ∧ (0 < z.re ∨ z.im ∉ B)}

theorem domain_open {L : ℝ} {B : Set ℝ} (closed : IsClosed B) : IsOpen (domain L B) :=
  (isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_re).union
      (closed.isOpen_compl.preimage Complex.continuous_im))

private theorem line_mem (L : ℝ) (B : Set ℝ) (hL : 0 < L) (y : ℝ) :
    point (L/2) y ∈ domain L B := by
  change (point (L/2) y).re < L ∧ (0 < (point (L/2) y).re ∨ (point (L/2) y).im ∉ B)
  rw [point_re, point_im]
  exact ⟨by linarith, Or.inl (by linarith)⟩

private def project (L : ℝ) (B : Set ℝ) : C(domain L B, ℝ) :=
  ⟨fun z => (z : ℂ).im, Complex.continuous_im.comp continuous_subtype_val⟩

private def line (L : ℝ) (B : Set ℝ) (hL : 0 < L) : C(ℝ, domain L B) where
  toFun y := ⟨point (L/2) y, line_mem L B hL y⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold point
    fun_prop

private theorem interp_mem {L : ℝ} {B : Set ℝ} (hL : 0 < L) (u : I)
    (z : domain L B) :
    point ((1-(u:ℝ))*(L/2)+(u:ℝ)*(z:ℂ).re) (z:ℂ).im ∈ domain L B := by
  have hz : (z:ℂ).re < L ∧ (0 < (z:ℂ).re ∨ (z:ℂ).im ∉ B) := z.2
  change (point _ _).re < L ∧ (0 < (point _ _).re ∨ (point _ _).im ∉ B)
  simp only [point_re, point_im]
  by_cases hu : (u:ℝ)=0
  · rw [hu, sub_zero, one_mul, zero_mul, add_zero]
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · have uPos : 0 < (u:ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu)
    have remNonneg : 0 ≤ 1 - (u:ℝ) := one_sub_nonneg u
    have basePos : 0 < L - L/2 := by linarith
    have side : 0 < (u:ℝ)*(L-(z:ℂ).re) := mul_pos uPos (sub_pos.mpr hz.1)
    have rest : 0 ≤ (1-(u:ℝ))*(L-L/2) := mul_nonneg remNonneg basePos.le
    refine ⟨by nlinarith only [side, rest], hz.2.imp_left ?_⟩
    intro hzpos
    exact add_pos_of_nonneg_of_pos (mul_nonneg remNonneg (by linarith)) (mul_pos uPos hzpos)

/-- Horizontal interpolation is an actual homotopy equivalence with a line. -/
def lineEquiv (L : ℝ) (B : Set ℝ) (hL : 0 < L) : ContinuousMap.HomotopyEquiv (domain L B) ℝ where
  toFun := project L B
  invFun := line L B hL
  left_inv := ⟨{
    toFun := fun p => ⟨point ((1-(p.1:ℝ))*(L/2)+(p.1:ℝ)*(p.2:ℂ).re) (p.2:ℂ).im,
      interp_mem hL p.1 p.2⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      unfold point
      fun_prop
    map_zero_left := by
      intro z
      apply Subtype.ext
      simp [line, project]
    map_one_left := by
      intro z
      apply Subtype.ext
      simp [point, Complex.re_add_im]
    }⟩
  right_inv := by
    rw [show (project L B).comp (line L B hL) = ContinuousMap.id ℝ by
      ext y
      simp [project, line]]

theorem domain_simplyConnected {L : ℝ} (hL : 0 < L) (B : Set ℝ) :
    IsSimplyConnected (domain L B) := by
  let _ : ContractibleSpace (domain L B) := (lineEquiv L B hL).contractibleSpace
  change SimplyConnectedSpace (domain L B)
  infer_instance

def direction (θ : ℝ) : ℂ := Complex.exp ((θ:ℂ)*Complex.I)

theorem direction_continuous : Continuous direction := by unfold direction; fun_prop

/-- Angular lifts of all nonzero marks. A mark at zero imposes no ray. -/
def forbidden (marks : Finset ℂ) : Set ℝ :=
  {θ | ∃ p ∈ marks, p ≠ (0 : ℂ) ∧ direction θ = p / (‖p‖ : ℂ)}

theorem forbidden_closed (marks : Finset ℂ) : IsClosed (forbidden marks) := by
  classical
  have eq : forbidden marks =
      ⋃ p ∈ marks.filter (fun p => p ≠ (0:ℂ)), direction ⁻¹' {p / (‖p‖ : ℂ)} := by
    ext θ
    simp [forbidden, and_assoc]
  rw [eq]
  exact isClosed_biUnion_finset fun _ _ => isClosed_singleton.preimage direction_continuous

def star (L : ℝ) (marks : Finset ℂ) : Set ℂ := domain L (forbidden marks)

theorem star_open (L : ℝ) (marks : Finset ℂ) : IsOpen (star L marks) :=
  domain_open (forbidden_closed marks)

theorem star_simplyConnected {L : ℝ} (hL : 0 < L) (marks : Finset ℂ) :
    IsSimplyConnected (star L marks) := domain_simplyConnected hL _

def coordinate (L : ℝ) (z : ℂ) : ℂ := Complex.exp (z - (L:ℂ))

theorem coordinate_analyticAt (L : ℝ) (z : ℂ) : AnalyticAt ℂ (coordinate L) z :=
  (analyticAt_id.sub analyticAt_const).cexp

theorem coordinate_norm (L : ℝ) (z : ℂ) :
    ‖coordinate L z‖ = Real.exp (z.re-L) := by
  rw [coordinate, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]

theorem coordinate_radial (L : ℝ) (z : ℂ) :
    coordinate L z = (Real.exp (z.re-L) : ℂ) * direction z.im := by
  rw [coordinate, direction, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]

theorem coordinate_not_zero (L : ℝ) (z : ℂ) : coordinate L z ≠ 0 := Complex.exp_ne_zero _

theorem coordinate_mapsTo (L : ℝ) (marks : Finset ℂ)
    (small : ∀ p ∈ marks, ‖p‖ ≤ Real.exp (-L)) :
    MapsTo (coordinate L) (star L marks)
      (Metric.ball (0:ℂ) 1 \ (marks : Set ℂ)) := by
  intro z hz
  have mem : z.re < L ∧ (0 < z.re ∨ z.im ∉ forbidden marks) := hz
  constructor
  · rw [Metric.mem_ball, dist_zero_right, coordinate_norm, ← Real.exp_zero, Real.exp_lt_exp]
    linarith [mem.1]
  · intro hp
    have hn : ‖coordinate L z‖ ≤ Real.exp (-L) := small _ hp
    rw [coordinate_norm, Real.exp_le_exp] at hn
    have forbiddenAt : z.im ∈ forbidden marks := by
      refine ⟨coordinate L z, hp, coordinate_not_zero L z, ?_⟩
      rw [coordinate_norm, coordinate_radial L z]
      have nz : (Real.exp (z.re-L) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_ne_zero (z.re-L))
      field_simp
    rcases mem.2 with hpos | hout
    · linarith
    · exact hout forbiddenAt

def turn : ℂ := 2 * (Real.pi:ℂ) * Complex.I

@[simp] theorem turn_re : turn.re = 0 := by simp [turn, Complex.mul_re]
@[simp] theorem turn_im : turn.im = 2*Real.pi := by simp [turn, Complex.mul_im]

theorem direction_turn (θ : ℝ) : direction (θ+2*Real.pi) = direction θ := by
  unfold direction
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem turn_mem {L : ℝ} {marks : Finset ℂ} {z : ℂ} (hz : z ∈ star L marks) :
    z + turn ∈ star L marks := by
  change z.re < L ∧ (0 < z.re ∨ z.im ∉ forbidden marks) at hz
  change (z+turn).re < L ∧ (0 < (z+turn).re ∨ (z+turn).im ∉ forbidden marks)
  simp only [Complex.add_re, Complex.add_im, turn_re, turn_im, add_zero]
  refine ⟨hz.1, hz.2.imp_right ?_⟩
  intro no hit
  apply no
  simpa only [forbidden, mem_ofPred_eq, direction_turn] using hit

theorem coordinate_turn (L : ℝ) (z : ℂ) : coordinate L (z+turn) = coordinate L z := by
  unfold coordinate
  rw [show z+turn-(L:ℂ) = (z-(L:ℂ))+turn by ring,
    Complex.exp_add, turn, Complex.exp_two_pi_mul_I, mul_one]

end

end KiwiLean.R400.RadialStarDomain
