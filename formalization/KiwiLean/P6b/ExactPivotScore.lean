import KiwiLean.P6b.ExactContender
import KiwiLean.P6b.ReciprocalLimits

/-! A contender at reciprocal density saturates the graph bound
at its own density. It therefore satisfies the same uniform deletion
tests as a selected record, even when its log score is negative. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.Reciprocal Filter
open scoped Topology Classical
noncomputable section

variable {H : ℝ → ℝ} {t : ℕ}

theorem pivot_lower (ht : 1 ≤ t) (g : ℕ → GraphPoint)
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hg : ∀ j, Eligible (pivot t) (g j)) {r : ℝ} (hr : r < 1) :
    ∀ᶠ j in atTop, r < (g j).vol/leading t (g j).n := by
  obtain ⟨_,hplus,hminus⟩ := reciprocal_limits ht
  exact contender_lower (B := leading t) hn hg
    ((eventually_gt_atTop 0).mono (fun _ hj ↦ leading_pos t hj)) hplus hminus hr

theorem pivot_ratio (h : Scalar.Profile H) (ht : 1 ≤ t) (g : ℕ → GraphPoint)
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hg : ∀ j, Eligible (pivot t) (g j)) :
    Tendsto (fun j ↦ (g j).vol/graphModel t H (g j).graph) atTop (𝓝 1) := by
  have hp := eligible_density hn hg
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro r hr
    obtain ⟨a,ha,ha'⟩ := exists_between hr
    have hh := ((shifted_ratio h ht).comp hn).const_mul r
    rw [mul_one] at hh
    filter_upwards [pivot_lower ht g hn hg ha',hh.eventually_lt_const ha,
      hp.eventually_const_lt (pivot_pos t)] with j hj hk hpos
    have hmodel := graphModel_pos t H (g j).graph
    by_cases hr' : r ≤ 0
    · exact hr'.trans_lt (div_pos (g j).vol_pos hmodel)
    have hcap := (hg j).1
    have hu := cap_le_one (pivot_le_one t) (Fintype.card_pos (α := (g j).V))
    have hm : graphModel t H (g j).graph ≤ modelB t H (g j).n (shifted t (g j).n) :=
      modelB_mono h t (g j).n ⟨hpos,hcap.trans hu⟩ ⟨hpos.trans_le hcap,hu⟩ hcap
    apply (lt_div_iff₀ hmodel).mpr
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (le_of_not_ge hr'))
    have hl := hk.trans hj
    change r*(modelB t H (g j).n (shifted t (g j).n)/leading t (g j).n) <
      (g j).vol/leading t (g j).n at hl
    rw [← mul_div_assoc] at hl
    exact (div_lt_div_iff_of_pos_right (leading_pos t (Fintype.card_pos (α := (g j).V)))).mp hl
  · intro b hb
    obtain ⟨a,ha,ha'⟩ := exists_between hb
    exact (Reciprocal.sharp_graph_volume h ht g hn hp a ha).mono fun _ hj ↦ hj.trans_lt ha'

/-- In fact the estimate holds for every graph of the smaller size
whose density is within 4 divided by its order of the original density.
The finite deletion identities verify these tests for the actual drops. -/
theorem pivot_deletion_bound (h : Scalar.Profile H) (ht : 1 ≤ t)
    (g : ℕ → GraphPoint)
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 (pivot t)))
    (hratio : Tendsto (fun j ↦ (g j).vol/graphModel t H (g j).graph) atTop (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      DeletionBound GraphPoint.n GraphPoint.p (Reciprocal.score t H) (g j) 4 ε := by
  intro ε he
  by_contra! hbad
  obtain ⟨φ,hφ,hbad'⟩ := exists_seq_forall_of_frequently hbad
  have hfail (j : ℕ) : ∃ y : GraphPoint,
      y.n < (g (φ j)).n ∧ (g (φ j)).n ≤ y.n+2 ∧
      (y.n : ℝ)*|y.p-(g (φ j)).p| ≤ 4 ∧
      Reciprocal.score t H (g (φ j)) + ε < Reciprocal.score t H y := by
    by_contra! hno
    exact hbad' j (fun y h₁ h₂ h₃ ↦ hno y h₁ h₂ h₃)
  choose y hy using hfail
  have hny : Tendsto (fun j ↦ (y j).n) atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    filter_upwards [(hn.comp hφ).eventually (eventually_ge_atTop (M+2))] with j hj
    exact Nat.le_of_add_le_add_right ((show M+2 ≤ (g (φ j)).n from hj).trans (hy j).2.1)
  have hpy : Tendsto (fun j ↦ (y j).p) atTop (𝓝 (pivot t)) := by
    apply limit_of_shift (L := 4) (tendsto_natCast_atTop_atTop.comp hny) (hp.comp hφ)
    filter_upwards with j
    have hn' : 0 < ((y j).n : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos (α:=(y j).V))
    apply (le_div_iff₀ hn').mpr
    rw [mul_comm]
    exact (hy j).2.2.1
  have hscore : Tendsto (fun j ↦ Reciprocal.score t H (g j)) atTop (𝓝 0) := by
    have hh := (Real.continuousAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.comp hratio
    rw [Real.log_one] at hh
    exact hh
  have hlo : ∀ᶠ j in atTop, -(ε/2) < Reciprocal.score t H (g (φ j)) :=
    (hscore.comp hφ).eventually_const_lt (neg_lt_zero.mpr (half_pos he))
  have hhi : ∀ᶠ j in atTop, Reciprocal.score t H (y j) ≤ ε/2 := by
    filter_upwards [Reciprocal.sharp_graph_volume h ht y hny hpy (1+ε/2)
      (lt_add_of_pos_right _ (half_pos he))] with j hj
    exact (Real.log_le_sub_one_of_pos
      (div_pos (y j).vol_pos (graphModel_pos t H (y j).graph))).trans (by linarith only [hj])
  obtain ⟨j,hj,hk⟩ := (hlo.and hhi).exists
  linarith only [hj,hk,(hy j).2.2.2]

#print axioms pivot_ratio
#print axioms pivot_deletion_bound
end
end KiwiLean.P6b.Exact
