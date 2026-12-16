import KiwiLean.R412.StarCharts

/-!
# R412 §3, TREE-HOST (2)–(3): coarse projection without a global tree metric

These are local inequalities in the metric of a lifted chart. A
connector passing through one endpoint enforces the side condition;
two oppositely ordered passages enforce coarse order. Access to the
same edge geodesic gives the one-edge cost for (4).
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Coarse

variable {X : Type*} (d : PseudoMetricSpace X)

def rho (u v x : X) := (pdist d u x + pdist d u v - pdist d v x)/2

theorem rho_nonneg (u v x : X) : 0 ≤ rho d u v x := by
  unfold rho
  linarith [pdist_tri d v u x,pdist_sym d u v]

theorem rho_reverse (u v x : X) : rho d v u x = pdist d u v - rho d u v x := by
  unfold rho
  linarith [pdist_sym d u v]

theorem rho_le (u v x : X) : rho d u v x ≤ pdist d u v := by
  linarith [rho_nonneg d v u x,rho_reverse d u v x]

theorem rho_lipschitz (u v x y : X) : |rho d u v x - rho d u v y| ≤ pdist d x y := by
  unfold rho
  have hh := pdist_sym d x y
  exact abs_le.mpr ⟨by linarith [pdist_tri d u x y,pdist_tri d v y x],
    by linarith [pdist_tri d u y x,pdist_tri d v x y]⟩

variable {u v x y z : X} {D : ℝ}

/-- Passage past z along a shortest connector from x to y. -/
def passes (D : ℝ) (x y z : X) : Prop :=
  ∃ w, pdist d x w + pdist d w y ≤ pdist d x y ∧ pdist d w z ≤ 5*D

theorem detour (h : passes d D x y z) :
    pdist d x z + pdist d z y ≤ pdist d x y + 10*D := by
  obtain ⟨w,hw,hw'⟩ := h
  linarith [pdist_tri d x w z,pdist_sym d w z,pdist_tri d z w y]

theorem near_endpoint (h : passes d D x v u) : rho d u v x ≤ 5*D := by
  unfold rho
  linarith [detour d h,pdist_sym d u x,pdist_sym d x v]

theorem reverse_order (hx : passes d D u x y) (hy : passes d D v y x) :
    rho d u v y ≤ rho d u v x + 10*D := by
  unfold rho
  linarith [detour d hx,detour d hy,pdist_nn d x y,pdist_nn d y x]

/-- Points w,z occur in this order on the same u-v geodesic. -/
theorem on_segment {w : X}
    (h : pdist d u w + pdist d w z + pdist d z v ≤ pdist d u v) :
    pdist d w z = rho d u v z - rho d u v w := by
  unfold rho
  linarith [pdist_tri d u z v,pdist_tri d u w v,pdist_tri d v z w,
    pdist_tri d u w z,pdist_sym d v z,pdist_sym d v w,pdist_sym d w z]

theorem one_edge {w : X} (hx : pdist d x w ≤ 5*D) (hy : pdist d y z ≤ 5*D)
    (h : pdist d u w + pdist d w z + pdist d z v ≤ pdist d u v) :
    pdist d x y ≤ 20*D + |rho d u v x - rho d u v y| := by
  linarith [pdist_tri d x w y,pdist_tri d w z y,pdist_sym d z y,on_segment d h,
    (abs_le.mp (rho_lipschitz d u v x w)).2,(abs_le.mp (rho_lipschitz d u v y z)).1,
    neg_le_abs (rho d u v x - rho d u v y)]

theorem charged_edge {w a b : X} (hx : pdist d x w ≤ 5*D) (hy : pdist d y z ≤ 5*D)
    (h : pdist d u w + pdist d w z + pdist d z v ≤ pdist d u v)
    (ha : |rho d u v x - rho d u v a| ≤ 5*D)
    (hb : |rho d u v y - rho d u v b| ≤ 5*D) :
    pdist d x y ≤ 30*D + |rho d u v a - rho d u v b| := by
  have hxy := one_edge d hx hy h
  have ht := abs_sub_le (rho d u v x) (rho d u v a) (rho d u v y)
  have ht' := abs_sub_le (rho d u v a) (rho d u v b) (rho d u v y)
  rw [abs_sub_comm (rho d u v b)] at ht'
  linarith

end KiwiLean.R412.Coarse
