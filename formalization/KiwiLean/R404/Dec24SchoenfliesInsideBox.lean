import Schoenflies.JordanClosed

/-! Any bounded complementary component of a planar curve lies between
its coordinate extrema. This uses actual connected half-planes, not a
smooth-curve or orientation assumption. -/
noncomputable section
namespace KiwiLean.R404.GPSArc
open Set Function Metric Bornology Schoenflies

private theorem halfPlaneBelow_not_bounded (i : Fin 2) (c : ℝ) :
    ¬ IsBounded {p : Plane | p i < c} := by
  intro h
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall (0:Plane)).1 h
  fin_cases i
  · let p := Plane.mk (c-1) (|R|+1)
    have hp : p ∈ {p : Plane | p 0 < c} := by change c-1<c; linarith
    have hb : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall,dist_zero_right] using hR hp
    have hd : |p 1| ≤ ‖p‖ := (le_max_right _ _).trans (Plane.supNorm_le_norm p)
    simp [p,abs_of_nonneg (by positivity : 0 ≤ |R|+1)] at hd
    linarith [le_abs_self R]
  · let p := Plane.mk (|R|+1) (c-1)
    have hp : p ∈ {p : Plane | p 1 < c} := by change c-1<c; linarith
    have hb : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall,dist_zero_right] using hR hp
    have hd : |p 0| ≤ ‖p‖ := (le_max_left _ _).trans (Plane.supNorm_le_norm p)
    simp [p,abs_of_nonneg (by positivity : 0 ≤ |R|+1)] at hd
    linarith [le_abs_self R]

private theorem halfPlaneAbove_not_bounded (i : Fin 2) (c : ℝ) :
    ¬ IsBounded {p : Plane | c < p i} := by
  intro h
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall (0:Plane)).1 h
  fin_cases i
  · let p := Plane.mk (c+1) (|R|+1)
    have hp : p ∈ {p : Plane | c < p 0} := by change c<c+1; linarith
    have hb : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall,dist_zero_right] using hR hp
    have hd : |p 1| ≤ ‖p‖ := (le_max_right _ _).trans (Plane.supNorm_le_norm p)
    simp [p,abs_of_nonneg (by positivity : 0 ≤ |R|+1)] at hd
    linarith [le_abs_self R]
  · let p := Plane.mk (|R|+1) (c+1)
    have hp : p ∈ {p : Plane | c < p 1} := by change c<c+1; linarith
    have hb : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall,dist_zero_right] using hR hp
    have hd : |p 0| ≤ ‖p‖ := (le_max_left _ _).trans (Plane.supNorm_le_norm p)
    simp [p,abs_of_nonneg (by positivity : 0 ≤ |R|+1)] at hd
    linarith [le_abs_self R]

theorem inside_coord_bounds {C : Set Plane} (i : Fin 2) {l u : ℝ}
    (hc : ∀ p ∈ C, l ≤ p i ∧ p i ≤ u) {x : Plane} (hx : x ∈ inside C) :
    l ≤ x i ∧ x i ≤ u := by
  constructor
  · by_contra! h
    let H : Set Plane := {p | p i < l}
    have hH : Convex ℝ H := by
      intro p hp q hq a b ha hb hab
      change p i < l at hp; change q i < l at hq
      change (a • p + b • q) i < l
      rw [Plane.smul_add_apply]
      rcases eq_or_lt_of_le ha with rfl|ha
      · have hb1 : b=1 := by linarith
        simpa [hb1] using hq
      · have E : a*l+b*l=l := by rw [←add_mul,hab,one_mul]
        nlinarith [mul_pos ha (sub_pos.mpr hp),mul_nonneg hb (sub_nonneg.mpr hq.le)]
    have hsub : H ⊆ Cᶜ := fun _ hz hC => (not_lt_of_ge (hc _ hC).1) hz
    have hcomp := (hH.isConnected ⟨x,h⟩).isPreconnected.subset_connectedComponentIn (show x ∈ H from h) hsub
    exact halfPlaneBelow_not_bounded i l (hx.2.subset hcomp)
  · by_contra! h
    let H : Set Plane := {p | u < p i}
    have hH : Convex ℝ H := by
      intro p hp q hq a b ha hb hab
      change u < p i at hp; change u < q i at hq
      change u < (a • p + b • q) i
      rw [Plane.smul_add_apply]
      rcases eq_or_lt_of_le ha with rfl|ha
      · have hb1 : b=1 := by linarith
        simpa [hb1] using hq
      · have E : a*u+b*u=u := by rw [←add_mul,hab,one_mul]
        nlinarith [mul_pos ha (sub_pos.mpr hp),mul_nonneg hb (sub_nonneg.mpr hq.le)]
    have hsub : H ⊆ Cᶜ := fun _ hz hC => (not_lt_of_ge (hc _ hC).2) hz
    have hcomp := (hH.isConnected ⟨x,h⟩).isPreconnected.subset_connectedComponentIn (show x ∈ H from h) hsub
    exact halfPlaneAbove_not_bounded i u (hx.2.subset hcomp)

#print axioms inside_coord_bounds
end KiwiLean.R404.GPSArc
end
