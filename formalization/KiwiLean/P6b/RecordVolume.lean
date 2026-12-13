import KiwiLean.P6b.GraphRecords

/-! Evaluate the record inequalities along sequences of actual deleted graphs. -/
namespace KiwiLean.P6b
open KiwiLean.P6a KiwiLean.P6b.Deletion Filter Real
open scoped Topology
noncomputable section

variable {t : ℕ} {H : ℝ → ℝ} {p z z' : ℝ}

theorem point_drop_comparison (g g' : ℕ → GraphPoint) (ε : ℕ → ℝ)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 p))
    (hp' : Tendsto (fun j ↦ (g' j).p) atTop (𝓝 p))
    (he : Tendsto ε atTop (𝓝 0)) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hrec : ∀ᶠ j in atTop, (g' j).score t H ≤ (g j).score t H + ε j) :
    RecordComparison (fun j ↦ (g j).vol) (fun j ↦ (g' j).vol)
      (fun j ↦ (g j).C t H) (fun j ↦ (g' j).C t H) := by
  have hExp := (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp he
  rw [Real.exp_zero] at hExp
  have hC : ∀ᶠ j in atTop, 0 < (g j).C t H ∧ 0 < (g' j).C t H := by
    filter_upwards [hp.eventually_const_lt hl,hp.eventually_lt_const hu,
      hp'.eventually_const_lt hl,hp'.eventually_lt_const hu] with j h₁ h₂ h₃ h₄
    exact ⟨(g j).C_pos ht h₁ h₂,(g' j).C_pos ht h₃ h₄⟩
  apply record_of_factor hExp
  · filter_upwards [hC] with j hj
    exact div_nonneg (g j).vol_pos.le hj.1.le
  · filter_upwards [hC,hrec] with j hj hr
    exact GraphPoint.score_to_ratio hj.1 hj.2 hr

theorem point_record_volume_one (g : ℕ → GraphPoint) (u : ∀ j, (g j).V)
    (large : ∀ j, 1 < (g j).n) (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hr : ∀ j, DeletionBound GraphPoint.n GraphPoint.p (GraphPoint.score t H) (g j) 4 (ε j))
    (h : Scalar.Profile H) (ht : 1 ≤ t) (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hn : Tendsto (fun j ↦ ((g j).n : ℝ)) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 p))
    (hz : Tendsto (fun j ↦ (closedNondegree (g j).graph (u j):ℝ)/(g j).n) atTop (𝓝 z)) :
    deletionMultiplier (largeMass t p) (smallMass t p) z ≤
      liminf (fun j ↦ (g j).vol / ((g j).drop (u j) (large j)).vol) atTop := by
  let d (j : ℕ) := (g j).drop (u j) (large j)
  have hp' : Tendsto (fun j ↦ (d j).p) atTop (𝓝 p) :=
    limit_of_shift hn hp (Eventually.of_forall fun j ↦ (g j).drop_density_close (u j) (large j))
  have hr' := point_drop_comparison g d ε hp hp' he ht hl hu
    (Eventually.of_forall fun j ↦ (g j).record_drop (u j) (large j) (hr j))
  exact profile_volume_one (fun j ↦ (g j).graph) u h ht hl hu hn hp hz
    (Eventually.of_forall fun j ↦ (d j).vol_pos)
    (Eventually.of_forall fun j ↦ (g j).drop_volume (u j) (large j)) hr'

theorem point_record_volume_two (g : ℕ → GraphPoint) (u : ∀ j, (g j).V)
    (large : ∀ j, 1 < (g j).n) (w : ∀ j, Remaining (u j))
    (large' : ∀ j, 1 < ((g j).drop (u j) (large j)).n)
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hr : ∀ j, DeletionBound GraphPoint.n GraphPoint.p (GraphPoint.score t H) (g j) 4 (ε j))
    (h : Scalar.Profile H) (ht : 1 ≤ t) (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hn : Tendsto (fun j ↦ ((g j).n : ℝ)) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 p))
    (hz : Tendsto (fun j ↦ (closedNondegree (g j).graph (u j):ℝ)/(g j).n) atTop (𝓝 z))
    (hz' : Tendsto (fun j ↦ (closedNondegree (g j).graph (w j).val:ℝ)/(g j).n) atTop (𝓝 z')) :
    deletionMultiplier (largeMass t p) (smallMass t p) z *
      deletionMultiplier (largeMass t p) (smallMass t p) z' ≤
      liminf (fun j ↦ (g j).vol / (((g j).drop (u j) (large j)).drop (w j) (large' j)).vol) atTop := by
  let d (j : ℕ) := (g j).drop (u j) (large j)
  let d₂ (j : ℕ) := (d j).drop (w j) (large' j)
  have hp' : Tendsto (fun j ↦ (d₂ j).p) atTop (𝓝 p) :=
    limit_of_shift hn hp (Eventually.of_forall fun j ↦ (g j).drop_two_density_close
      (u j) (large j) (w j) (large' j))
  have hr' := point_drop_comparison g d₂ ε hp hp' he ht hl hu
    (Eventually.of_forall fun j ↦ (g j).record_drop_two (u j) (large j) (w j) (large' j) (hr j))
  exact profile_volume_two (fun j ↦ (g j).graph) u w h ht hl hu hn hp hz hz'
    (Eventually.of_forall fun j ↦ (d₂ j).vol_pos)
    (Eventually.of_forall fun j ↦ ((g j).drop_volume (u j) (large j)).trans
      ((d j).drop_volume (w j) (large' j))) hr'

#print axioms point_record_volume_one
#print axioms point_record_volume_two
end
end KiwiLean.P6b
