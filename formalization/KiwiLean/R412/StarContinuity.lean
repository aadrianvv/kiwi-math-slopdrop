import KiwiLean.R412.RawGap

/-!
# R412 §§6 and 8: stability on a common star

The optimal values are close by comparison with the other feasible
distance vector. The leaf envelope gives uniform control on the two
vectors themselves. For points on distinct edges one of the two exit
paths realizes this bound; no sum over lifted global charts is needed.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412

variable {V E J : Type*}

namespace Balanced

variable {D : PseudoMetricSpace V} {leaf : J → V} {r r' : J → ℝ}
  {a b c d : J} {s s' M : ℝ} {p q : V → ℝ}

theorem close_le (h : Balanced D leaf r a b s p) (h' : Balanced D leaf r' c d s' q)
    (hr : ∀ i, |r i - r' i| ≤ M) (x : V) : p x - q x ≤ 2*M := by
  have hh : s' ≤ s + M := h'.optimal h.vector
    (fun i => by linarith [h.bounded i,(abs_le.mp (hr i)).2])
  obtain ⟨i,hi⟩ := h.envelope_eq x
  linarith [h'.envelope_le x i,(abs_le.mp (hr i)).1]

theorem close (h : Balanced D leaf r a b s p) (h' : Balanced D leaf r' c d s' q)
    (hr : ∀ i, |r i - r' i| ≤ M) (x : V) : |p x - q x| ≤ 2*M :=
  abs_sub_le_iff.mpr ⟨h.close_le h' hr x,h'.close_le h (fun i => by rw [abs_sub_comm]; exact hr i) x⟩

end Balanced

namespace SplitTree

variable (T : SplitTree V E) [Fintype E] {o : V} {leaf : J → V} {x y : E → ℝ}
  {p q : V → ℝ} {e f : E} {t w M : ℝ}

theorem rootScore_close (x y : E → ℝ) (u : V) :
    |T.rootScore x u - T.rootScore y u| ≤ ∑ e, |x e - y e| := by
  unfold rootScore
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro e _
  split
  · exact le_rfl
  · simp

theorem point_close (hx : T.point o leaf x p) (hy : T.point o leaf y q) (u : V) :
    |p u - q u| ≤ 4 * ∑ e, |x e - y e| := by
  obtain ⟨_,_,_,hx⟩ := hx
  obtain ⟨_,_,_,hy⟩ := hy
  have hh (i : J) : |T.radii o leaf x i - T.radii o leaf y i| ≤ 2 * ∑ e, |x e - y e| := by
    unfold radii
    rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),
      abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (T.rootScore_close _ _ _) (by norm_num)
  linarith [hx.close hy hh u]

theorem shift_other_edge (hne : f ≠ e) (w : ℝ) :
    T.onEdge f w (T.v e) = T.onEdge f w (T.u e) +
      (if T.side e (T.u f) then -T.cost e else T.cost e) := by
  unfold onEdge
  rw [T.other e f hne]
  split
  · rw [pdist_sym _ (T.v f) (T.v e),T.across e,pdist_sym _ (T.u e),T.other f e (Ne.symm hne)]
    ring
  · rw [pdist_sym _ (T.u f) (T.v e),T.across e,pdist_sym _ (T.u e)]
    ring

/-- Travel directly within an edge, or take the shorter of the two
routes through its endpoints. -/
def travel (e f : E) (t w : ℝ) :=
  if e = f then |t-w|
  else min (t + T.onEdge f w (T.u e)) (T.cost e - t + T.onEdge f w (T.v e))

theorem travel_le (h : ∀ z, |T.onEdge e t z - T.onEdge f w z| ≤ M) :
    T.travel e f t w ≤ M := by
  have hu := h (T.u e)
  have hv := h (T.v e)
  have hau : T.onEdge e t (T.u e) = t := by simp [onEdge,T.start]
  have hav : T.onEdge e t (T.v e) = T.cost e - t := by simp [onEdge,T.finish]
  rw [hau] at hu
  rw [hav] at hv
  unfold travel
  split
  · next he =>
    subst f
    simpa [onEdge,T.start] using hu
  · next he =>
    have hs := T.shift_other_edge (Ne.symm he) w
    split at hs
    · exact min_le_of_right_le (by linarith [(abs_le.mp hu).1])
    · exact min_le_of_left_le (by linarith [(abs_le.mp hv).1])

/-- An actual route between points in the same finite star. -/
theorem star_jump (hx : T.point o leaf x (T.onEdge e t))
    (hy : T.point o leaf y (T.onEdge f w)) (h : ∀ g, |x g - y g| ≤ M) :
    T.travel e f t w ≤ 4 * (Fintype.card E:ℝ) * M := by
  have hh : ∑ g, |x g - y g| ≤ ∑ _g : E, M := sum_le_sum fun g _ => h g
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  exact (T.travel_le (T.point_close hx hy)).trans (by linarith)

end SplitTree
end KiwiLean.R412
