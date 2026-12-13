import KiwiLean.P6b.ReciprocalGraph
import KiwiLean.P6b.RecordVolume

/-! Localized record comparisons at a reciprocal density. The logarithm
uses the tangent on the left and the exact profile on the right. -/
namespace KiwiLean.P6b.Reciprocal
open KiwiLean.P6a KiwiLean.P6b.Deletion Filter Real
open scoped Topology
noncomputable section

def score (t : ℕ) (H : ℝ → ℝ) (g : GraphPoint) := Real.log (g.vol / graphModel t H g.graph)

theorem drop_bound (g : GraphPoint) (u : g.V) (hn : 1 < g.n)
    {F : GraphPoint → ℝ} {e : ℝ}
    (h : DeletionBound GraphPoint.n GraphPoint.p F g 4 e) :
    F (g.drop u hn) ≤ F g + e := by
  apply h
  · rw [GraphPoint.drop_n]; omega
  · rw [GraphPoint.drop_n]; omega
  · have hn' : 0 < (g.n:ℝ) := by positivity
    have H := mul_le_mul_of_nonneg_left (g.drop_density_close u hn)
      (Nat.cast_nonneg (α:=ℝ) (g.drop u hn).n)
    have hle : ((g.drop u hn).n : ℝ) ≤ g.n := by
      exact_mod_cast (show (g.drop u hn).n ≤ g.n by rw [GraphPoint.drop_n]; omega)
    exact H.trans ((mul_le_mul_of_nonneg_right hle (by positivity)).trans (by field_simp; norm_num))

theorem drop_bound_two (g : GraphPoint) (u : g.V) (hn : 1 < g.n)
    (w : (g.drop u hn).V) (hw : 1 < (g.drop u hn).n)
    {F : GraphPoint → ℝ} {e : ℝ}
    (h : DeletionBound GraphPoint.n GraphPoint.p F g 4 e) :
    F ((g.drop u hn).drop w hw) ≤ F g + e := by
  apply h
  · rw [GraphPoint.drop_n,GraphPoint.drop_n]; omega
  · rw [GraphPoint.drop_n,GraphPoint.drop_n]; omega
  · have hn' : 0 < (g.n:ℝ) := by positivity
    have H := mul_le_mul_of_nonneg_left (g.drop_two_density_close u hn w hw)
      (Nat.cast_nonneg (α:=ℝ) ((g.drop u hn).drop w hw).n)
    have hle : (((g.drop u hn).drop w hw).n : ℝ) ≤ g.n := by
      exact_mod_cast (show ((g.drop u hn).drop w hw).n ≤ g.n by
        rw [GraphPoint.drop_n,GraphPoint.drop_n]; omega)
    exact H.trans ((mul_le_mul_of_nonneg_right hle (by positivity)).trans (by field_simp; norm_num))

variable {t : ℕ} {H : ℝ → ℝ} {z z' : ℝ}

theorem score_to_ratio {g g' : GraphPoint} {e : ℝ}
    (hs : score t H g' ≤ score t H g + e) :
    g'.vol/graphModel t H g'.graph ≤ Real.exp e * (g.vol/graphModel t H g.graph) := by
  have hh := Real.exp_le_exp.mpr hs
  unfold score at hh
  rw [Real.exp_add,Real.exp_log (div_pos g'.vol_pos (graphModel_pos t H g'.graph)),
    Real.exp_log (div_pos g.vol_pos (graphModel_pos t H g.graph)),mul_comm] at hh
  exact hh

theorem point_drop_comparison (g g' : ℕ → GraphPoint) (ε : ℕ → ℝ)
    (he : Tendsto ε atTop (𝓝 0))
    (hrec : ∀ j, score t H (g' j) ≤ score t H (g j) + ε j) :
    RecordComparison (fun j ↦ (g j).vol) (fun j ↦ (g' j).vol)
      (fun j ↦ graphModel t H (g j).graph) (fun j ↦ graphModel t H (g' j).graph) := by
  have hExp := (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp he
  rw [Real.exp_zero] at hExp
  apply record_of_factor hExp
  · exact Eventually.of_forall fun j ↦
      (div_pos (g j).vol_pos (graphModel_pos t H (g j).graph)).le
  · exact Eventually.of_forall fun j ↦ score_to_ratio (hrec j)

theorem record_volume (g d : ℕ → GraphPoint) (ε : ℕ → ℝ) {D : ℝ}
    (he : Tendsto ε atTop (𝓝 0))
    (hr : ∀ j, score t H (d j) ≤ score t H (g j) + ε j)
    (hD : Tendsto (fun j ↦ graphModel t H (g j).graph / graphModel t H (d j).graph)
      atTop (𝓝 D)) (hproj : ∀ j, (g j).vol ≤ (d j).vol) :
    D ≤ liminf (fun j ↦ (g j).vol / (d j).vol) atTop := by
  exact volume_liminf hD
    (Eventually.of_forall fun j ↦ ⟨graphModel_pos t H (g j).graph,
      graphModel_pos t H (d j).graph,(d j).vol_pos⟩)
    (point_drop_comparison g d ε he hr) (Eventually.of_forall hproj)

theorem point_record_volume_one (g : ℕ → GraphPoint) (u : ∀ j, (g j).V)
    (large : ∀ j, 1 < (g j).n) (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hr : ∀ j, DeletionBound GraphPoint.n GraphPoint.p (score t H) (g j) 4 (ε j))
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hn : Tendsto (fun j ↦ ((g j).n : ℝ)) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 (pivot t)))
    (hz : Tendsto (fun j ↦ (closedNondegree (g j).graph (u j):ℝ)/(g j).n) atTop (𝓝 z)) :
    multiplier t z ≤
      liminf (fun j ↦ (g j).vol / ((g j).drop (u j) (large j)).vol) atTop := by
  let d (j : ℕ) := (g j).drop (u j) (large j)
  exact record_volume g d ε he
    (fun j ↦ drop_bound (g j) (u j) (large j) (hr j))
    (graph_ratio_one (fun j ↦ (g j).graph) u h ht hn hp hz)
    (fun j ↦ (g j).drop_volume (u j) (large j))

theorem point_record_volume_two (g : ℕ → GraphPoint) (u : ∀ j, (g j).V)
    (large : ∀ j, 1 < (g j).n) (w : ∀ j, Remaining (u j))
    (large' : ∀ j, 1 < ((g j).drop (u j) (large j)).n)
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hr : ∀ j, DeletionBound GraphPoint.n GraphPoint.p (score t H) (g j) 4 (ε j))
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hn : Tendsto (fun j ↦ ((g j).n : ℝ)) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 (pivot t)))
    (hz : Tendsto (fun j ↦ (closedNondegree (g j).graph (u j):ℝ)/(g j).n) atTop (𝓝 z))
    (hz' : Tendsto (fun j ↦ (closedNondegree (g j).graph (w j).val:ℝ)/(g j).n) atTop (𝓝 z')) :
    multiplier t z *
      multiplier t z' ≤
      liminf (fun j ↦ (g j).vol / (((g j).drop (u j) (large j)).drop (w j) (large' j)).vol) atTop := by
  let d (j : ℕ) := (g j).drop (u j) (large j)
  let d₂ (j : ℕ) := (d j).drop (w j) (large' j)
  exact record_volume g d₂ ε he
    (fun j ↦ drop_bound_two (g j) (u j) (large j) (w j) (large' j) (hr j))
    (graph_ratio_two (fun j ↦ (g j).graph) u w h ht hn hp hz hz')
    (fun j ↦ ((g j).drop_volume (u j) (large j)).trans
      ((d j).drop_volume (w j) (large' j)))

#print axioms point_record_volume_one
#print axioms point_record_volume_two
end
end KiwiLean.P6b.Reciprocal
