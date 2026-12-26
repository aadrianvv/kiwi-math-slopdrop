import KiwiLean.R404.DriveWatch

/-! A bounded, nonincreasing version of the angular drift.
The derivative bound is uniform even at the two clipping points
in the form of a global Lipschitz estimate. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Transform.Radial
variable {d : ℝ}

def confine (d x : ℝ) := max (min x (2*π-d)) d

def angular (d x : ℝ) := cot (confine d x/2)

theorem confine_bounds (ds : d ≤ π) (x : ℝ) :
    confine d x ∈ Icc d (2*π-d) :=
  ⟨le_max_right _ _,max_le (min_le_right _ _) (by linarith)⟩

theorem confine_lip (d x y : ℝ) : |confine d x - confine d y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  simp

theorem cot_decreasing : AntitoneOn (fun x : ℝ => cot (x/2)) (Ioo 0 (2*π)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · exact fun _ hx => (cot_deriv hx).continuousAt.continuousWithinAt
  · exact fun _ hx => (cot_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt
  intro x hx
  rw [(cot_deriv (interior_subset hx)).deriv,slopeCot]
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)

theorem inner_band (dp : 0 < d) {x : ℝ} (h : x ∈ Icc d (2*π-d)) :
    x ∈ Ioo (0:ℝ) (2*π) := ⟨dp.trans_le h.1,h.2.trans_lt (sub_lt_self _ dp)⟩

theorem angular_bound (dp : 0 < d) (ds : d ≤ π) (x : ℝ) :
    |angular d x| ≤ π/d := by
  have h := confine_bounds ds x
  have dist : d ≤ distEnd (confine d x) := le_min h.1 (le_sub_comm.mp h.2)
  exact (le_div_iff₀ dp).mpr ((mul_le_mul_of_nonneg_left dist (abs_nonneg _)).trans
    (cot_distEnd (inner_band dp h)).1)

theorem angular_lip (dp : 0 < d) (ds : d ≤ π) (x y : ℝ) :
    |angular d x - angular d y| ≤ (π^2/d^2)*|x-y| := by
  have slope (v : ℝ) (hv : v ∈ Icc d (2*π-d)) :
      ‖deriv (fun z : ℝ => cot (z/2)) v‖ ≤ π^2/d^2 := by
    have mem := inner_band dp hv
    rw [(cot_deriv mem).deriv,Real.norm_eq_abs,le_div_iff₀ (by positivity : 0 < d^2)]
    rcases le_total v π with a|b
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le hv.1 2)
        (abs_nonneg _)).trans (cot_left mem.1 a).2
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le (le_sub_comm.mp hv.2) 2)
      (abs_nonneg _)).trans (cot_right b mem.2).2
  have e := (convex_Icc d (2*π-d)).norm_image_sub_le_of_norm_deriv_le
    (fun _ hv => (cot_deriv (inner_band dp hv)).differentiableAt) slope
    (confine_bounds ds y) (confine_bounds ds x)
  simp only [Real.norm_eq_abs] at e
  exact e.trans (mul_le_mul_of_nonneg_left (confine_lip d x y) (by positivity))

#print axioms angular_lip

end
end KiwiLean.R404.Triangular.Drive
