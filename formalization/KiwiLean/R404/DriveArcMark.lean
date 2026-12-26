import KiwiLean.R404.DriveArcCore
import KiwiLean.R404.DrivePointed

/-! Transport a second white arc with the same tip along a true
physical tile reveal. It never overtakes the full white arc, and
its restricted terminal region is preserved for either color. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

open Boundary

structure Mark {V : Set Site} (D : Pointed V) where
  white : Set Site
  width : ℝ
  paint : Painting D white width

namespace Mark
variable {V : Set Site} {D : Pointed V} (M : Mark D)
def angle := 2*π-M.width
def body (ω : Config) := region V M.white ω

theorem range : M.angle ∈ Icc 0 (2*π) :=
  ⟨sub_nonneg.mpr M.paint.range.2,sub_le_self _ M.paint.range.1.le⟩

variable {p : Site} {G : Gap D p} (S : Splice G)

theorem width_mono {l r : ℝ} (wide : S.u < l) (le : l ≤ r) (c : Bool) :
    S.width c l ≤ S.width c r := by
  unfold Splice.width
  refine sub_le_sub ?_ le_rfl
  by_cases small : r < S.v
  · have first : l ∈ Ioo S.u S.v := ⟨wide,le.trans_lt small⟩
    have last : r ∈ Ioo S.u S.v := ⟨wide.trans_le le,small⟩
    simp only [Splice.last,first.2,last.2,ite_true]
    exact S.increasing.monotoneOn first last le
  rw [show S.last r = G.b from ite_eq_right small]
  exact (S.last_mem wide).2

def next (wide : S.u < M.width) (c : Bool) : Mark (G.next c) :=
  ⟨advance M.white p c,S.width c M.width,M.paint.update S wide c⟩

theorem preserves (wide : S.u < M.width) {y : Site}
    (exp : Exposed V p y) (tip : D.offset (middle p y) < M.width)
    (ω : Config) : (M.next S wide (ω p)).body ω = M.body ω := by
  have ok : available V M.white p :=
    ⟨exp.inside,y,(M.paint.sides _ _ exp).mpr tip,adjacent_symm exp.adj⟩
  exact region_step M.paint.separate ok

theorem order (wide : S.u < M.width) (c : Bool) {d : ℝ} (sep : 1/2 ≤ distEnd d)
    (low : 2*π-M.width ≤ 1 → d < M.width) :
    MarkOrder D (G.next c) p M.angle (M.next S wide c).angle (S.carry c d) :=
  S.mark_order c wide sep low

end Mark

#print axioms Mark.preserves
#print axioms Mark.width_mono

end Shadow

end
end KiwiLean.R404.Triangular.Drive
