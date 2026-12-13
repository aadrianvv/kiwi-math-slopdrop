import KiwiLean.P5e.TubeDRoute
import KiwiLean.P5d.MeshRecovery

namespace KiwiLean.P5e.TubeD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD Real
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

def Curve (L : ℝ) (a : ↥unitInterval → VectorD d) :=
  a 0 = 0 ∧ ∀ t u, ‖a t-a u‖ ≤ L*dist t u

def stepGoal (m : ℕ) (a : ↥unitInterval → VectorD d) (i : Fin (m^2)) : VectorD d :=
  (m:ℝ) • (a (boundary (m^2) (i.val+1)) - a (boundary (m^2) i.val))

variable {a : ↥unitInterval → VectorD d} {L e : ℝ} {m : ℕ} {w : Piece d}

theorem cell_error (ha : Curve L a) (hL : 0 ≤ L) (hn : 0 < m^2)
    (i : Fin (m^2)) (t : ↥unitInterval) :
    ‖a (blockTime hn i t)-a (boundary (m^2) i.val)‖ ≤ L/(m:ℝ)^2 := by
  have hh := same_cell_dist hn (blockTime_cell hn i t) (blockTime_cell hn i 0)
  rw [blockTime_zero,Nat.cast_pow] at hh
  exact (ha.2 _ _).trans ((mul_le_mul_of_nonneg_left hh hL).trans_eq (by ring))

theorem stepGoal_norm (ha : Curve L a) (hL : 0 ≤ L) (hm : 0 < m) (i : Fin (m^2)) :
    ‖stepGoal m a i‖ ≤ L := by
  have hh := cell_error ha hL (by positivity) i 1
  rw [blockTime_one] at hh
  rw [stepGoal,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m)).trans ?_
  rw [show (m:ℝ)*(L/(m:ℝ)^2) = L/m by field_simp]
  exact div_le_self hL (by exact_mod_cast (show 1 ≤ m from hm))

theorem segment_step (hn : 0 < m^2) (i : Fin (m^2)) (t : ↥unitInterval) :
    (segment hn i w t) =
      (m:ℝ) • ((w (blockTime hn i t)) - (w (boundary (m^2) i.val))) := by
  change (Real.sqrt ((m^2:ℕ):ℝ) • (w (blockTime hn i t)-w (blockTime hn i 0))) = _
  rw [Nat.cast_pow,sqrt_sq (Nat.cast_nonneg _),blockTime_zero]

theorem boundary_error (ha : Curve L a) (hw : w 0 = 0) (hm : 0 < m)
    (hn : 0 < m^2) (hr : w ∈ route hn (stepGoal m a) (e/m) (e*m))
    (j : ℕ) (hj : j ≤ m^2) :
    ‖(w (boundary (m^2) j)) - a (boundary (m^2) j)‖ ≤ j*(e/(m:ℝ)^2) := by
  induction j with
  | zero => simp [ha.1,hw]
  | succ j ih =>
    let i : Fin (m^2) := ⟨j,hj⟩
    let Δ := fun k ↦ (w (boundary (m^2) k)) - a (boundary (m^2) k)
    have hh := (hr i).1
    rw [segment_step,blockTime_one,stepGoal,← smul_sub,norm_smul,
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hh
    have hu : ‖Δ (j+1)-Δ j‖ ≤ e/(m:ℝ)^2 := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
      rw [show (m:ℝ)*(e/(m:ℝ)^2) = e/m by field_simp]
      have he : Δ (j+1) - Δ j =
          (w (boundary (m^2) (j+1))) - (w (boundary (m^2) j)) -
            (a (boundary (m^2) (j+1))-a (boundary (m^2) j)) := by
        unfold Δ
        abel
      rw [he]
      exact hh
    have hv : ‖Δ (j+1)‖ ≤ ‖Δ (j+1)-Δ j‖ + ‖Δ j‖ := by
      simpa using norm_add_le (Δ (j+1)-Δ j) (Δ j)
    exact hv.trans ((add_le_add hu (ih (by omega))).trans_eq (by rw [Nat.cast_succ]; ring))

def follows (a : ↥unitInterval → VectorD d) (ε : ℝ) :=
  {w : Piece d | ∀ t, ‖(w t)-a t‖ ≤ ε}

theorem follows_meas (a : ↥unitInterval → VectorD d) (ε : ℝ) : MeasurableSet (follows a ε) := by
  unfold follows
  rw [Set.ofPred_forall]
  refine (isClosed_iInter fun t ↦ isClosed_le ?_ continuous_const).measurableSet
  exact ((continuous_eval_const t).sub continuous_const).norm

theorem stitch_bound {a : ↥unitInterval → VectorD d} {L e : ℝ} {m : ℕ} {w : Piece d}
    (ha : Curve L a) (hw : w 0 = 0) (hm : 0 < m)
    (hn : 0 < m^2) (hr : w ∈ route hn (stepGoal m a) (e/m) (e*m))
    (hL : 0 ≤ L) (hl : L ≤ e*m) (he : 0 < e) : w ∈ follows a (3*e) := by
  intro t
  obtain ⟨j,hj,hjt⟩ := point_cell hn t
  let i : Fin (m^2) := ⟨j,hj⟩
  obtain ⟨u,rfl⟩ := blockTime_onto hn i hjt
  let v := boundary (m^2) j
  have hb : ‖(w v)-a v‖ ≤ e := by
    refine (boundary_error ha hw hm hn hr j hj.le).trans ?_
    have hj' : (j:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hj.le
    exact (mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ e/(m:ℝ)^2)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hs : ‖(w (blockTime hn i u))-(w v)‖ ≤ e := by
    have hh := (hr i).2 u
    rw [segment_step,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),mul_comm e] at hh
    exact le_of_mul_le_mul_left hh (by positivity : 0 < (m:ℝ))
  have ht : ‖a v-a (blockTime hn i u)‖ ≤ e := by
    rw [norm_sub_rev]
    refine (cell_error ha hL hn i u).trans ((div_le_iff₀ (by positivity)).mpr
      (hl.trans (mul_le_mul_of_nonneg_left ?_ he.le)))
    have hh : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
    nlinarith
  refine (norm_sub_le_norm_sub_add_norm_sub _ (w v) _).trans ?_
  refine (add_le_add hs ((norm_sub_le_norm_sub_add_norm_sub _ (a v) _).trans
    (add_le_add hb ht))).trans_eq ?_
  ring

theorem support (d : ℕ) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ c > (0:ℝ), ∀ a : ↥unitInterval → VectorD d, Curve L a →
      c ≤ (standard d : Measure (Piece d)).real (follows a ε) := by
  let e := ε/3
  have he : 0 < e := by unfold e; positivity
  obtain ⟨m,hm,hl,hu,hc,hp⟩ := good_mesh d (L := L) he
  have hn : 0 < m^2 := by positivity
  refine ⟨mass d L e m ^ (m^2),by positivity,?_⟩
  intro a ha
  have hb := route_bound he hm hu hc hp hn
    (stepGoal m a) (stepGoal_norm ha hL hm)
  refine hb.trans (ENNReal.toReal_mono (measure_ne_top (standard d :
    Measure (Piece d)) _) (measure_mono_ae ?_))
  filter_upwards [(wiener_spec (High.identityMatrix d)).start] with w hw
  intro hr
  have hh := stitch_bound ha hw hm hn hr hL hl he
  rwa [show 3*e = ε by unfold e; ring] at hh

#print axioms support

end
end KiwiLean.P5e.TubeD
