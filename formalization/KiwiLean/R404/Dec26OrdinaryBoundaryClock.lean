import KiwiLean.R404.Dec26OrdinaryPolygonClock
import Mathlib.Topology.Path

/-! Synchronised concatenation in the actual loop parameter, not only
control on the images of two paths. This permits an oriented four-sided
digital circuit to compete for either a parametrized or trace distance. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryPolygon
open unitInterval
open scoped unitInterval

theorem draw_zero (a : ℕ → ℝ) (m : ℕ) : draw a m 0 = a 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : min 1 (0-(m:ℝ)) ≤ 0 := (min_le_right _ _).trans (sub_nonpos.mpr (Nat.cast_nonneg _))
    rw [draw,ih,max_eq_left h,zero_mul,add_zero]

theorem polygon_start (a : ℕ → XY) (m : ℕ) : polygon a m 0 = a 0 := by
  ext <;> simp [polygon,draw_zero]
theorem polygon_end (a : ℕ → XY) (m : ℕ) : polygon a m 1 = a m := by
  ext <;> simp [polygon,draw_after]

theorem trans_close {X : Type*} [PseudoMetricSpace X]
    {a b c d e f : X} (A : Path a b) (B : Path b c) (D : Path d e) (E : Path e f)
    {r : ℝ} (one : ∀ t, dist (A t) (D t) ≤ r) (two : ∀ t, dist (B t) (E t) ≤ r) :
    ∀ t, dist ((A.trans B) t) ((D.trans E) t) ≤ r := by
  intro t
  rw [Path.trans_apply,Path.trans_apply]
  split <;> first | exact one _ | exact two _

def four_walls {X : Type*} [TopologicalSpace X] {a b c d : X}
    (A : Path a b) (B : Path b c) (C : Path c d) (D : Path d a) : Path a a :=
  (A.trans B).trans (C.trans D)

theorem four_walls_close {X : Type*} [PseudoMetricSpace X]
    {a b c d a' b' c' d' : X} (A : Path a b) (B : Path b c) (C : Path c d) (D : Path d a)
    (A' : Path a' b') (B' : Path b' c') (C' : Path c' d') (D' : Path d' a')
    {r : ℝ} (ha : ∀ t, dist (A t) (A' t) ≤ r) (hb : ∀ t, dist (B t) (B' t) ≤ r)
    (hc : ∀ t, dist (C t) (C' t) ≤ r) (hd : ∀ t, dist (D t) (D' t) ≤ r) :
    ∀ t, dist (four_walls A B C D t) (four_walls A' B' C' D' t) ≤ r :=
  trans_close _ _ _ _ (trans_close _ _ _ _ ha hb) (trans_close _ _ _ _ hc hd)

#print axioms polygon_start
#print axioms four_walls_close
end KiwiLean.R404.OrdinaryPolygon
end

