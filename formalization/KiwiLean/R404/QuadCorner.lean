import KiwiLean.R404.QuadColumn
import KiwiLean.R404.QuadSquareMirror

/-! The normalized images of the four corner centers form
two perpendicular antipodal pairs. No limiting boundary map is
used for this assertion. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
def vertex (n : ℕ) (w t : Bool) : Site := (innerX w n,innerX (!t) n)

def image (n : ℕ) (w t : Bool) := (charts n).project (center (vertex n w t))

theorem vertex_mem (n : ℕ) (w t : Bool) : vertex n w t ∈ sites n := by
  cases w <;> cases t <;> simp [member,vertex,innerX]

theorem center_in {V : Set Site} {x : Site} (m : x ∈ V) : center x ∈ tileRegion V := by
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2))
  exact fun _ h => mem_union.mpr ⟨x,m,tile_inner _ h⟩

theorem swap_image (n : ℕ) (w t : Bool) :
    mirror flip (image n w t) = image n (!t) (!w) := by
  have eq := reflect_project (charts n) flip_unit (swap n) (center_in (vertex_mem n w t))
  rw [flip_center] at eq
  simpa only [image,vertex,Bool.not_not] using eq.symm

theorem reverse_image (n : ℕ) (w t : Bool) :
    -mirror flip (image n w t) = image n t w := by
  have eq := reflect_project (charts n) (by rw [norm_neg,flip_unit])
    (reverse n) (center_in (vertex_mem n w t))
  have neg (x) : mirror (-flip) x = -mirror flip x := by rw [mirror,neg_mul,mirror]
  have send : -mirror flip (center (vertex n w t)) = center (vertex n t w) := by
    rw [flip_center]
    have negCenter (x : Site) : -center x = center (-x) := by
      apply Complex.ext
      · change -((x.1:ℝ)+x.2/2) = ((-x.1:ℤ):ℝ)+((-x.2:ℤ):ℝ)/2
        push_cast;ring
      change -(sqrt 3*x.2/2) = sqrt 3*((-x.2:ℤ):ℝ)/2
      push_cast;ring
    rw [negCenter]
    congr 1
    cases t <;> cases w <;> simp [vertex,innerX]
  rw [neg,send,neg] at eq
  exact eq.symm

theorem antipode (n : ℕ) (w t : Bool) : image n (!w) (!t) = -image n w t := by
  rw [← reverse_image,← swap_image n w t,mirror_twice flip_unit]

#print axioms antipode
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
