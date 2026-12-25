import KiwiLean.R404.TriangularPivotalScales
import KiwiLean.R404.TriangularReservoirResampling

/-! # Trim a finite arm at the outermost crossing of an inner axial shell -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set

theorem trim_axial_shoulder {S : Set Site} {a b : Site} (t : ℕ) (path : Walk S a b)
    (start : latticeDist 0 a ≤ t+1) (away : t+1 < latticeDist 0 b) :
    ∃ x, latticeDist 0 x = t+1 ∧ Walk (S \ boxAround 0 t) x b := by
  let X := {z | t+1 < latticeDist 0 z}
  rcases path.symm.stay_or_first_exit (show b ∈ X from away)
    with full|⟨z,x,leg,edge,reg,inX⟩
  · exact False.elim (start.not_gt full.target_mem.2)
  have low : t+1 < latticeDist 0 z := leg.target_mem.2
  have high : latticeDist 0 x ≤ t+1 := le_of_not_gt inX
  have step := (latticeDist_triangle 0 x z).trans
    (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one (adjacent_symm edge)))
  have sub : S ∩ X ⊆ S \ boxAround 0 t :=
    fun _ h => ⟨h.1,fun hz => (show t+1 < latticeDist 0 _ from h.2).not_ge (Nat.le_succ_of_le hz)⟩
  exact ⟨x,by omega,((leg.mono sub).tail edge ⟨reg,not_le.mpr (show t < latticeDist 0 x by omega)⟩).symm⟩

theorem trim_axial_disk_shoulder {S : Set Site} {a b e : Site} (t : ℕ) (R : ℝ)
    (path : Walk S a b) (start : latticeDist 0 a ≤ t+1) (exitStep : adjacent b e)
    (far : R ≤ euclideanRadius e) (room : 2*((t:ℝ)+2) < R) :
    ∃ x, latticeDist 0 x = t+1 ∧ Walk (S \ boxAround 0 t) x b := by
  apply trim_axial_shoulder t path start
  by_contra! h
  have d := (latticeDist_triangle 0 b e).trans
    (Nat.add_le_add h (adjacent_latticeDist_le_one exitStep))
  have dn : latticeDist 0 e ≤ t+2 := by omega
  have d' : (latticeDist 0 e : ℝ) ≤ t+2 := by exact_mod_cast dn
  linarith only [euclideanRadius_le_two_latticeDist_zero e,d',far,room]

#print axioms trim_axial_shoulder
#print axioms trim_axial_disk_shoulder
end KiwiLean.R404.Triangular
