import KiwiLean.P9a.AxisTangency
import KiwiLean.P9a.BodyScale

/-! Visible balls live in a thin annulus of a parallel body. -/
namespace KiwiLean.P9a.Geometry
open Set MeasureTheory Metric AffineMap
open scoped Pointwise
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} {s R t : ℝ} {v n o : E}

def outer (P : Set E) (R s : ℝ) := P + closedBall 0 (R+s)

theorem outer_compact [FiniteDimensional ℝ E] (hk : IsCompact P) (R s : ℝ) :
    IsCompact (outer P R s) := hk.add (isCompact_closedBall _ _)

theorem visible_outer (hv : Supports P v n) (hR : 0 < R) (s : ℝ) :
    capBall v n R s ⊆ outer P R s := by
  intro y hy
  refine Set.mem_add.mpr ⟨v, hv.1, y-v, ?_, by abel⟩
  rw [mem_closedBall, dist_zero_right]
  have hh : ‖y-(v+R • n)‖ ≤ s := (norm_sub_rev _ _).le.trans (mem_capBall.mp hy)
  rw [show y-v = R • n + (y-(v+R • n)) by abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ hh)
  rw [norm_smul, hv.2.1, mul_one, Real.norm_eq_abs, abs_of_pos hR]

private theorem inner_mem (hc : Convex ℝ P) (ho : o ∈ P)
    (ht : 0 ≤ t) (ht' : t ≤ 1) {y : E} (hy : y ∈ rescale o t (outer P R s)) :
    ∃ p ∈ P, ‖y-p‖ ≤ t*(R+s) := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨p, hp, c, hb, rfl⟩ := Set.mem_add.mp hz
  refine ⟨t • p + (1-t) • o, hc hp ho ht (sub_nonneg.mpr ht') (by ring), ?_⟩
  change ‖t • (p+c-o) + o - (t • p + (1-t) • o)‖ ≤ _
  rw [show t • (p+c-o) + o - (t • p + (1-t) • o) = t • c by module,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  rw [mem_closedBall, dist_zero_right] at hb
  exact mul_le_mul_of_nonneg_left hb ht

theorem inner_sub (hc : Convex ℝ P) (ho : o ∈ P)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (h : 0 ≤ R+s) :
    rescale o t (outer P R s) ⊆ outer P R s := by
  intro y hy
  obtain ⟨p, hp, hh⟩ := inner_mem hc ho ht ht' hy
  refine Set.mem_add.mpr ⟨p, hp, y-p, ?_, by abel⟩
  rw [mem_closedBall, dist_zero_right]
  exact hh.trans (mul_le_of_le_one_left h ht')

theorem visible_shell (hc : Convex ℝ P) (ho : o ∈ P)
    (hv : Supports P v n) (hR : 0 < R) (hs : 0 < s) (h : 3*s/R ≤ 1) :
    capBall v n R s ⊆ outer P R s \ rescale o (1-3*s/R) (outer P R s) := by
  intro y hy
  refine ⟨visible_outer hv hR s hy, ?_⟩
  intro hz
  obtain ⟨p, hp, hh⟩ := inner_mem hc ho (sub_nonneg.mpr h)
    (sub_le_self _ (by positivity)) hz
  have ht := support_dist (R := R) hv hp
  have hi : R ≤ s + (1-3*s/R)*(R+s) := by
    refine ht.trans ?_
    rw [show v+R • n-p = (v+R • n-y) + (y-p) by abel]
    exact (norm_add_le _ _).trans (add_le_add (mem_capBall.mp hy) hh)
  field_simp at hi
  nlinarith [mul_pos hs hR]

#print axioms visible_shell
end
end KiwiLean.P9a.Geometry
