import KiwiLean.P5e.HeatKernel
import KiwiLean.P5e.HeatGap

/-! A bounded excessive gauge with a uniform logarithmic deficit
between the target disk and twice its radius. -/
namespace KiwiLean.P5e
open Real MeasureTheory Finset
noncomputable section

structure Mesh (a h : ℝ) (N : ℕ) : Prop where
  pos : 0 < h
  fine : h ≤ a
  size : a ≤ 1
  total : (N:ℝ)*h = 1

variable {a h : ℝ} {N : ℕ}

theorem Mesh.radius (H : Mesh a h N) : 0 < a := H.pos.trans_le H.fine

theorem heat_int (ht : 0 < a) (x : Plane) (h : ℝ) :
    Integrable (fun y ↦ heat a (radial (x+y))) (planar h) := by
  refine Integrable.of_bound (by unfold heat radial; fun_prop) (1/a) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (heat_pos ht _).le]
  exact heat_upper ht (radial_nonneg _)

theorem price_average (H : Mesh a h N) (x : Plane) :
    decay h * (∫ y, price N a h (radial (x+y)) ∂planar h) ≤ price N a h (radial x) := by
  have ht := time_pos H.radius H.pos
  have hi (i : ℕ) (_ : i ∈ range N) : Integrable
      (fun y ↦ decay h ^ i * heat (timeAt a h i) (radial (x+y))) (planar h) :=
    (heat_int (ht i) x h).const_mul _
  unfold price
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ hi).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_finsetSum _ hi]
  have hs (i : ℕ) : (∫ y, decay h ^ i * heat (timeAt a h i) (radial (x+y)) ∂planar h) =
      decay h ^ i * heat (timeAt a h i+h) (radial x) := by
    rw [integral_const_mul,heat_average H.pos (ht i)]
  simp_rw [hs]
  exact price_shift H.radius H.pos H.total (radial_nonneg _)

def gauge (N : ℕ) (a h : ℝ) (x : Plane) := price N a h (radial x) / price N a h a
def q (N : ℕ) (a h : ℝ) := price N a h (4*a) / price N a h a
def cap (N : ℕ) (a h : ℝ) := price N a h 0 / price N a h a

theorem gauge_measurable (N : ℕ) (a h : ℝ) : Measurable (gauge N a h) := by
  unfold gauge price heat radial
  fun_prop

namespace Mesh
variable (H : Mesh a h N)
include H

theorem gauge_bound (x : Plane) : 0 ≤ gauge N a h x ∧ gauge N a h x ≤ cap N a h :=
  ⟨div_nonneg (price_pos H.radius H.pos _ _).le (price_pos H.radius H.pos _ _).le,
    div_le_div_of_nonneg_right (price_mono H.radius H.pos _ (radial_nonneg _))
      (price_pos H.radius H.pos _ _).le⟩

theorem cap_ge : 1 ≤ cap N a h :=
  (one_le_div (price_pos H.radius H.pos _ _)).mpr (price_mono H.radius H.pos _ H.radius.le)

theorem gauge_inside {x : Plane} (hx : radial x ≤ a) : 1 ≤ gauge N a h x :=
  (one_le_div (price_pos H.radius H.pos _ _)).mpr (price_mono H.radius H.pos _ hx)

theorem gauge_outside {x : Plane} (hx : 4*a ≤ radial x) : gauge N a h x ≤ q N a h :=
  div_le_div_of_nonneg_right (price_mono H.radius H.pos _ hx) (price_pos H.radius H.pos _ _).le

theorem gauge_average (x : Plane) :
    decay h * (∫ y, gauge N a h (x+y) ∂planar h) ≤ gauge N a h x := by
  unfold gauge
  rw [integral_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (price_average H x) (price_pos H.radius H.pos _ _).le

theorem q_pos : 0 < q N a h :=
  div_pos (price_pos H.radius H.pos _ _) (price_pos H.radius H.pos _ _)

theorem q_le : q N a h ≤ 1 :=
  (div_le_one (price_pos H.radius H.pos _ _)).mpr
    (price_mono H.radius H.pos _ (by linarith [H.radius]))

theorem q_loss : q N a h ≤ 1 - drop / budget a := by
  have hp := price_pos H.radius H.pos N a
  have hq := price_cap H.pos H.fine H.total a H.radius.le
  have he := price_gap H.radius H.size H.pos H.total
  refine le_trans ?_ (sub_le_sub_left (div_le_div_of_nonneg_left drop_pos.le hp hq) 1)
  unfold q
  rw [← div_self hp.ne',← sub_div,div_le_div_iff_of_pos_right hp]
  linarith only [he]

end Mesh
#print axioms Mesh.gauge_average
#print axioms Mesh.q_loss
end
end KiwiLean.P5e