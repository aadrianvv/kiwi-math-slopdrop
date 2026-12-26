import KiwiLean.R404.DriveArcAll

/-! A normalized conformal coordinate respects each half of a symmetry
axis separately. The divided difference of its inverse is real and
nonzero all along the radius, and positive at the origin. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead
open scoped ComplexConjugate

theorem fixed_ray {U : Set Site} (D : DiskMap U) {a z : ℂ} (ha : ‖a‖ = 1)
    (sym : MapsTo (mirror a) (tileRegion U) (tileRegion U))
    (hz : z ∈ tileRegion U) (fixed : mirror a z = z) :
    ∃ r : ℝ, 0 < r ∧ z = (r:ℂ) * D.project z := by
  let w := D.project z
  have hw : w ∈ ball (0:ℂ) 1 := D.onto hz
  have fw : mirror a w = w := by
    unfold w
    rw [← reflect_project D ha sym hz,fixed]
  let g := dslope D.map 0
  have zero : g 0 = (radius U:ℂ) := by rw [show g 0 = _ from dslope_same _ _,D.deriv_map]
  have reg : ContinuousOn g (ball 0 1) :=
    (continuousOn_dslope (ball_mem_nhds _ zero_lt_one)).mpr ⟨D.regular.1.continuousOn,D.differentiable⟩
  have eq {v : ℂ} (ne : v ≠ 0) : g v = v⁻¹ * D.map v := by
    rw [show g v = _ from dslope_of_ne _ ne,_root_.slope,vsub_eq_sub,smul_eq_mul,D.zero,sub_zero,sub_zero]
  let f := fun t : ℝ => (t:ℂ)*w
  have room : MapsTo f (Icc 0 1) (ball 0 1) := by
    intro t ht
    unfold f
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.mp hw)
  have real (t) (ht : t ∈ Icc 0 1) : g (f t) ≠ 0 ∧ (g (f t)).im = 0 := by
    let v := f t
    have mem : v ∈ ball (0:ℂ) 1 := room ht
    change g v ≠ 0 ∧ (g v).im = 0
    by_cases ne : v = 0
    · rw [ne,zero]
      exact ⟨Complex.ofReal_ne_zero.mpr D.pos.ne',Complex.ofReal_im _⟩
    have fv : mirror a v = v := by
      unfold v f
      rw [mirror,map_mul,Complex.conj_ofReal,mul_left_comm]
      exact congrArg ((t:ℂ)* ·) fw
    have back : mirror a (D.map v) = D.map v := by
      have m := D.into mem
      have s := reflect_project D ha sym m
      rw [D.left (ball_subset_closedBall mem),fv] at s
      exact (D.right (subset_closure (sym m))).symm.trans (congrArg D.map s)
    have nz : D.map v ≠ 0 := fun h =>
      ne ((D.left (ball_subset_closedBall mem)).symm.trans ((congrArg D.project h).trans D.back_zero))
    rw [eq ne]
    refine ⟨mul_ne_zero (inv_ne_zero ne) nz,?_⟩
    have aa : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
    have same : conj (v⁻¹ * D.map v) = v⁻¹ * D.map v := by
      rw [map_mul,map_inv₀,show conj v = a⁻¹*v from (inv_mul_cancel_left₀ aa _).symm.trans
        (congrArg (a⁻¹ * ·) fv),show conj (D.map v) = a⁻¹*D.map v from
        (inv_mul_cancel_left₀ aa _).symm.trans (congrArg (a⁻¹ * ·) back),
        mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left₀ aa]
    have im := congrArg Complex.im same
    rw [Complex.conj_im] at im
    exact neg_eq_self.mp im
  have one : f 1 = w := by simp [f]
  have start : 0 < (g (f 0)).re := by
    rw [show f 0 = 0 by simp [f],zero,Complex.ofReal_re];exact D.pos
  have pos : 0 < (g (f 1)).re := by
    by_contra! h
    have c := Complex.continuous_re.comp_continuousOn
      (reg.comp (show ContinuousOn f (Icc 0 1) by unfold f;fun_prop) room)
    obtain ⟨t,ht,val⟩ := intermediate_value_Icc' zero_le_one c ⟨h,start.le⟩
    exact (real t ht).1 (Complex.ext val (real t ht).2)
  have ir := (real 1 (right_mem_Icc.mpr zero_le_one)).2
  rw [one] at pos ir
  refine ⟨_,pos,?_⟩
  rw [show ((g w).re:ℂ) = g w by exact Complex.ext rfl ir.symm]
  change z = g w*w
  have same : D.map w = z := D.right (subset_closure hz)
  by_cases ne : w = 0
  · rw [ne,mul_zero]
    rw [ne,D.zero] at same
    exact same.symm
  rw [eq ne,mul_right_comm,inv_mul_cancel₀ ne,one_mul,same]

#print axioms fixed_ray

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
