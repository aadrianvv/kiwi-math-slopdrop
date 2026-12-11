import KiwiLean.Wave5_7.Wheel

namespace KiwiLean.Wave5_7

open SimpleGraph

def opposite {d : ℕ} (i : Fin (8*d)) : Fin (8*d) :=
  ⟨if i.val < 4*d then i.val+4*d else i.val-4*d, by split <;> have H := i.isLt <;> omega⟩

theorem opposite_offset {d : ℕ} (i : Fin (8*d)) :
    rimOffset (8*d) i.val (opposite i).val = 4*d := by
  have H := i.isLt
  simp only [opposite,rimOffset]
  split <;> split <;> omega

theorem opposite_ne {d : ℕ} (i : Fin (8*d)) : opposite i ≠ i := by
  intro h
  have H := opposite_offset i
  rw [h] at H
  simp [rimOffset] at H
  have hp := i.isLt
  omega

theorem spread_opposite {d : ℕ} (i : Fin (8*d)) :
    spread i (opposite i) = (2*d : ℤ) := by
  have H := (rimDist_opposite i.isLt (opposite i).isLt).mpr (opposite_offset i)
  unfold spread
  omega

def rimVertex {d : ℕ} (hd : 0 < d) (i : Fin (8*d)) : WheelV d :=
  spoke i ⟨d-1,by omega⟩

theorem rim_pair_forces_spokeEdge {d : ℕ} (hd : 0 < d) (i : Fin (8*d))
    (q : Fin d) {H : SimpleGraph (WheelV d)} [Fintype H.edgeSet] (hle : H ≤ wheel d)
    (hC : H.Reachable (rimVertex hd i) (rimVertex hd (opposite i)))
    (hsize : H.edgeFinset.card ≤ 2*d) : spokeEdge i q ∈ H.edgeSet := by
  have hai : spokeCut i q (rimVertex hd i) = false := by
    have H := q.isLt
    simp [spokeCut,rimVertex,spoke,show q.val ≤ d-1 by omega]
  have hb : spokeCut i q (rimVertex hd (opposite i)) = true := by
    simp [spokeCut,rimVertex,spoke,(opposite_ne i).symm]
  have hP : wheelPotential i (rimVertex hd (opposite i)) - wheelPotential i (rimVertex hd i) =
      (2*d : ℤ) * (2*d : ℕ) := by
    have H : ((d-1 : ℕ) : ℤ) + 1 = d := by omega
    simp [wheelPotential,rimVertex,spoke,H,spread_opposite,spread_self]
    ring
  exact small_connected_subgraph_forces_edge _ (2*d : ℤ) (wheel_adj_potential i) hle _ _
    (spokeEdge_tight_cut i q) hai hb _ hC hsize hP (by positivity)

#print axioms rim_pair_forces_spokeEdge
end KiwiLean.Wave5_7
