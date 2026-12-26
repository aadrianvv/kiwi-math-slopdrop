import KiwiLean.S0003.SpatialMesh

/-! On a fringe, join the new site to a nearest retained centre.
Every other group stays separated at half the outer scale, even
when several centres tie for the minimum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Spatial

variable {α M : Type*} [LinearOrder α] [PseudoMetricSpace M]
    {s retained t : Finset α} {z : α → M} {D r : ℝ} {y : α} {k : ℕ}

theorem nearest (sub : retained ⊆ s) (ht : t ∈ (mesh retained z D).layer k)
    (hy : y ∈ (mesh retained z D).fringe t)
    (apart : (mesh s z r).Apart (insert y t)) :
    y ∈ retained ∧ y ∉ t ∧ ∃ i ∈ t, r < dist (z i) (z y) ∧ dist (z i) (z y) ≤ D ∧
      ∀ j ∈ t, j ≠ i → D/2 < dist (z j) (z y) := by
  obtain ⟨inc,_,far⟩ := (layer _ _ _).mp ht
  obtain ⟨h,ny⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨hit,mem⟩ := Finset.mem_inter.mp h
  obtain ⟨x,hx,bx⟩ := Finset.mem_biUnion.mp hit
  have B := ((ball_mem retained z D x y).mp bx).resolve_left (by rintro rfl; contradiction)
  obtain ⟨i,hi,least⟩ := Finset.exists_min_image t (fun j => dist (z j) (z y)) ⟨x,hx⟩
  refine ⟨mem,ny,i,hi,?_,(least x hx).trans B.2.2,?_⟩
  · have ne : i ≠ y := by rintro rfl;contradiction
    apply lt_of_not_ge
    intro b
    exact apart i (Finset.mem_insert_of_mem hi) y (Finset.mem_insert_self _ _) ne
      ((ball_mem _ _ _ _ _).mpr (Or.inr ⟨sub (inc hi),sub mem,b⟩))
  intro j hj ne
  have H := (far j hj i hi ne).trans_le (dist_triangle (z j) (z y) (z i))
  rw [dist_comm (z y)] at H
  have L : dist (z i) (z y) ≤ dist (z j) (z y) := least j hj
  linarith

end KiwiLean.S0003.Spatial
