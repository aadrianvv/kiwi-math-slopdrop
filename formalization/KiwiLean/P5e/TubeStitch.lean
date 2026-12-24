import KiwiLean.P5e.TubeBlocks
import KiwiLean.P5d.MeshRecovery

/-! On an m²-grid every endpoint mistake costs at most e/m².
The supremum cost within each grid interval is at most e. -/
namespace KiwiLean.P5e.Tube
open MeasureTheory ProbabilityTheory Real KiwiLean.P5d Pieces
noncomputable section

def Curve (L : ℝ) (a : ↥unitInterval → Plane) :=
  a 0 = 0 ∧ ∀ t u, ‖a t-a u‖ ≤ L*dist t u

def target (m : ℕ) (a : ↥unitInterval → Plane) (i : Fin (m^2)) : Plane :=
  (m:ℝ) • (a (boundary (m^2) (i.val+1)) - a (boundary (m^2) i.val))

variable {a : ↥unitInterval → Plane} {L e : ℝ} {m : ℕ} {w : WalkPath 2}

theorem cell_error (ha : Curve L a) (hL : 0 ≤ L) (hn : 0 < m^2)
    (i : Fin (m^2)) (t : ↥unitInterval) :
    ‖a (blockTime hn i t)-a (boundary (m^2) i.val)‖ ≤ L/(m:ℝ)^2 := by
  have hh := same_cell_dist hn (blockTime_cell hn i t) (blockTime_cell hn i 0)
  rw [blockTime_zero,Nat.cast_pow] at hh
  exact (ha.2 _ _).trans ((mul_le_mul_of_nonneg_left hh hL).trans_eq (by ring))

theorem target_norm (ha : Curve L a) (hL : 0 ≤ L) (hm : 0 < m) (i : Fin (m^2)) :
    ‖target m a i‖ ≤ L := by
  have hh := cell_error ha hL (by positivity) i 1
  rw [blockTime_one] at hh
  rw [target,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m)).trans ?_
  rw [show (m:ℝ)*(L/(m:ℝ)^2) = L/m by field_simp]
  exact div_le_self hL (by exact_mod_cast (show 1 ≤ m from hm))

theorem segment_step (hn : 0 < m^2) (i : Fin (m^2)) (t : ↥unitInterval) :
    axes (segment hn i w t) =
      (m:ℝ) • (axes (w (blockTime hn i t)) - axes (w (boundary (m^2) i.val))) := by
  change axes (Real.sqrt ((m^2:ℕ):ℝ) • (w (blockTime hn i t)-w (blockTime hn i 0))) = _
  rw [map_smul,map_sub,Nat.cast_pow,sqrt_sq (Nat.cast_nonneg _),blockTime_zero]

theorem boundary_error (ha : Curve L a) (hw : w 0 = 0) (hm : 0 < m)
    (hn : 0 < m^2) (hr : w ∈ route hn (target m a) (e/m) (e*m))
    (j : ℕ) (hj : j ≤ m^2) :
    ‖axes (w (boundary (m^2) j)) - a (boundary (m^2) j)‖ ≤ j*(e/(m:ℝ)^2) := by
  induction j with
  | zero => simp [ha.1,hw]
  | succ j ih =>
    let i : Fin (m^2) := ⟨j,hj⟩
    let Δ := fun k ↦ axes (w (boundary (m^2) k)) - a (boundary (m^2) k)
    have hh := (hr i).1
    rw [segment_step,blockTime_one,target,← smul_sub,norm_smul,
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hh
    have hu : ‖Δ (j+1)-Δ j‖ ≤ e/(m:ℝ)^2 := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
      rw [show (m:ℝ)*(e/(m:ℝ)^2) = e/m by field_simp]
      have he : Δ (j+1) - Δ j =
          axes (w (boundary (m^2) (j+1))) - axes (w (boundary (m^2) j)) -
            (a (boundary (m^2) (j+1))-a (boundary (m^2) j)) := by
        unfold Δ
        abel
      rw [he]
      exact hh
    have hv : ‖Δ (j+1)‖ ≤ ‖Δ (j+1)-Δ j‖ + ‖Δ j‖ := by
      simpa using norm_add_le (Δ (j+1)-Δ j) (Δ j)
    exact hv.trans ((add_le_add hu (ih (by omega))).trans_eq (by rw [Nat.cast_succ]; ring))

#print axioms boundary_error
end
end KiwiLean.P5e.Tube