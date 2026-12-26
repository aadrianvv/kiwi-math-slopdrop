import KiwiLean.R404.DriveArcRay

/-! At the true top end of the west side the angular lift in the east-cut
chart is near one quarter-turn. At its bottom end it is near half a
turn. This determines which physical endpoint starts each painted arc. -/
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

theorem vertex_relation (n : ℕ) :
    ((sqrt 3:ℝ):ℂ) * center (vertex n true true) = center (vertex n false true) * Complex.I := by
  apply Complex.ext
  · rw [Complex.mul_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    change sqrt 3*((↑(-(n:ℤ)) : ℝ)+((n:ℤ):ℝ)/2) - 0*_ =
      _*0 - (sqrt 3*((n:ℤ):ℝ)/2)*1
    push_cast
    ring
  rw [Complex.mul_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  change sqrt 3*(sqrt 3*((n:ℤ):ℝ)/2) + 0*_ = (((n:ℤ):ℝ)+((n:ℤ):ℝ)/2)*1 + _*0
  linarith only [congrArg (fun y : ℝ => y*((n:ℤ):ℝ)) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]

theorem quarter (n : ℕ) :
    dist (Square.image n true true) (Square.image n false true * Complex.I) ≤ meshAt n := by
  let r := Square.image n false true
  let l := Square.image n true true
  have east : mirror Square.flip (center (vertex n false true)) = center (vertex n false true) :=
    flip_center _
  have top : mirror (-Square.flip) (center (vertex n true true)) = center (vertex n true true) := by
    rw [show ∀ z, mirror (-Square.flip) z = -mirror Square.flip z by intro z;rw [mirror,neg_mul,mirror],
      flip_center]
    apply Complex.ext
    · change -(((n:ℤ):ℝ) + (↑(-(n:ℤ)) : ℝ)/2) = (↑(-(n:ℤ)) : ℝ) + ((n:ℤ):ℝ)/2
      push_cast;ring
    change -(sqrt 3*(↑(-(n:ℤ)) : ℝ)/2) = sqrt 3*((n:ℤ):ℝ)/2
    push_cast;ring
  obtain ⟨a,ap,e⟩ := fixed_ray (charts n) flip_unit (swap n) (Square.center_in (vertex_mem _ _ _)) east
  obtain ⟨b,bp,t⟩ := fixed_ray (charts n) (by rw [norm_neg,flip_unit])
    (Square.reverse n) (Square.center_in (vertex_mem _ _ _)) top
  let q := sqrt 3*b/a
  have qp : 0 < q := by unfold q;positivity
  have same : r * Complex.I = (q:ℂ)*l := by
    have j := vertex_relation n
    rw [t,e,mul_assoc (a:ℂ)] at j
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ap.ne')
    unfold r l q Square.image
    rw [← j]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ap.ne']
  have size : ‖r‖ = q*‖l‖ := by
    have norm := congrArg norm same
    rwa [norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos qp] at norm
  have lt (i) : ‖Square.image n i true‖ ≤ 1 :=
    (mem_ball_zero_iff.mp ((charts n).onto (Square.center_in (vertex_mem _ _ _)))).le
  change dist l (r*Complex.I) ≤ _
  rw [same,dist_comm,dist_eq_norm,← sub_one_mul,norm_mul,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← abs_of_nonneg (norm_nonneg l),← abs_mul,
    sub_mul,one_mul,← size,abs_le]
  unfold l r
  constructor <;> linarith only [image_lower n true true,image_lower n false true,lt true,lt false]

#print axioms quarter

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
