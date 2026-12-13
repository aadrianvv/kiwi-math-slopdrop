import KiwiLean.P5e.TubeStitch
import KiwiLean.P5e.StandardEndpoint

/-! Uniform steering along any family of polygonal (or more generally
Lipschitz) planar routes with a fixed speed bound. -/
namespace KiwiLean.P5e.Tube
open MeasureTheory ProbabilityTheory Real KiwiLean.P5d Pieces
noncomputable section

def follows (a : ↥unitInterval → Plane) (ε : ℝ) :=
  {w : WalkPath 2 | ∀ t, ‖axes (w t)-a t‖ ≤ ε}

theorem follows_meas (a : ↥unitInterval → Plane) (ε : ℝ) : MeasurableSet (follows a ε) := by
  unfold follows
  rw [Set.ofPred_forall]
  refine (isClosed_iInter fun t ↦ isClosed_le ?_ continuous_const).measurableSet
  exact ((axes.continuous.comp (continuous_eval_const t)).sub continuous_const).norm

theorem stitch {a : ↥unitInterval → Plane} {L e : ℝ} {m : ℕ} {w : WalkPath 2}
    (ha : Curve L a) (hw : w 0 = 0) (hm : 0 < m)
    (hn : 0 < m^2) (hr : w ∈ route hn (target m a) (e/m) (e*m))
    (hL : 0 ≤ L) (hl : L ≤ e*m) (he : 0 < e) : w ∈ follows a (3*e) := by
  intro t
  obtain ⟨j,hj,hjt⟩ := point_cell hn t
  let i : Fin (m^2) := ⟨j,hj⟩
  obtain ⟨u,rfl⟩ := blockTime_onto hn i hjt
  let v := boundary (m^2) j
  have hb : ‖axes (w v)-a v‖ ≤ e := by
    refine (boundary_error ha hw hm hn hr j hj.le).trans ?_
    have hj' : (j:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hj.le
    exact (mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ e/(m:ℝ)^2)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hs : ‖axes (w (blockTime hn i u))-axes (w v)‖ ≤ e := by
    have hh := (hr i).2 u
    rw [segment_step,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),mul_comm e] at hh
    exact le_of_mul_le_mul_left hh (by positivity : 0 < (m:ℝ))
  have ht : ‖a v-a (blockTime hn i u)‖ ≤ e := by
    rw [norm_sub_rev]
    refine (cell_error ha hL hn i u).trans ((div_le_iff₀ (by positivity)).mpr
      (hl.trans (mul_le_mul_of_nonneg_left ?_ he.le)))
    have hh : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
    nlinarith
  refine (norm_sub_le_norm_sub_add_norm_sub _ (axes (w v)) _).trans ?_
  refine (add_le_add hs ((norm_sub_le_norm_sub_add_norm_sub _ (a v) _).trans
    (add_le_add hb ht))).trans_eq ?_
  ring

theorem support {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ c > (0:ℝ), ∀ a : ↥unitInterval → Plane, Curve L a →
      c ≤ (wiener unitCov : Measure (WalkPath 2)).real (follows a ε) := by
  let e := ε/3
  have he : 0 < e := by unfold e; positivity
  obtain ⟨m,hm,hl,hu,hp⟩ := good_mesh (L := L) he
  have hn : 0 < m^2 := by positivity
  refine ⟨mass L e m ^ (m^2),by positivity,?_⟩
  intro a ha
  have hb := route_bound (wiener_spec unitCov) standard_endpoint he hm hu hp hn
    (target m a) (target_norm ha hL hm)
  refine hb.trans (ENNReal.toReal_mono (measure_ne_top (wiener unitCov :
    Measure (WalkPath 2)) _) (measure_mono_ae ?_))
  filter_upwards [(wiener_spec unitCov).start] with w hw
  intro hr
  have hh := stitch ha hw hm hn hr hL hl he
  rwa [show 3*e = ε by unfold e; ring] at hh

#print axioms support
end
end KiwiLean.P5e.Tube